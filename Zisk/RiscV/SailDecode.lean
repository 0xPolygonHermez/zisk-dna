import Zisk.RiscV.Extensions
import Zisk.RiscV.Decode

/-!
# The Model's Decoder

What sail-riscv's decoder (`encdec_backwards`) returns on the words of the instructions ZisK
translates: the instruction, with the state as it was.

The decoder is a chain of some 400 clauses, one per encoding, tried in order: a guard on the word's
bits and, if it holds, the instruction, or nothing where its extension is off. So a proof walks the
chain from its head, a clause at a time. A clause before the instruction's own decodes nothing
(`skip_ite`, `skip_none`): mostly since its guard fails, which `bv_decide` shows from the word's
fields. The instruction's own clause decodes it (`take_ite`), and the rest of the chain is never
looked at.

The word is any with the instruction's opcode and function fields; its registers are free.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## A Clause at a Time -/

/-- A clause that decodes nothing, the chain goes on to the next: its guard `c` fails, or its body
returns nothing. -/
lemma skip_ite {α β : Type} (c : Bool) (A : SailM (Option α)) (k : Option α → SailM β)
    (s : RvState) (h : c = true → interpret fi pick A s = .ok none s) :
    interpret fi pick ((if c = true then A else pure none) >>= k) s =
      interpret fi pick (k none) s := by
  cases c
  · rfl
  · exact interpret_bind_of_ok _ _ _ _ (by simpa using h rfl)

/-- A clause of any shape that decodes nothing: the chain goes on to the next. -/
lemma skip_none {α β : Type} (m : SailM (Option α)) (k : Option α → SailM β) (s : RvState)
    (h : interpret fi pick m s = .ok none s) :
    interpret fi pick (m >>= k) s = interpret fi pick (k none) s :=
  interpret_bind_of_ok _ _ _ _ h

/-- A clause whose guard `c` holds and whose body returns `r`: the chain ends, on what its
continuation `k` makes of `r`. -/
lemma take_ite {α β : Type} (c : Bool) (A : SailM (Option α)) (k : Option α → SailM β)
    (s : RvState) (r : α) (v : β) (hc : c = true) (h : interpret fi pick A s = .ok (some r) s)
    (hk : interpret fi pick (k (some r)) s = .ok v s) :
    interpret fi pick ((if c = true then A else pure none) >>= k) s = .ok v s := by
  subst hc
  rw [← hk]
  exact interpret_bind_of_ok _ _ _ _ (by simpa using h)

/-- A conditional whose condition `c` fails is its `else` branch. -/
lemma interpret_ite_neg {α : Type} (c : Bool) (A B : SailM α) (s : RvState)
    (v : EStateM.Result (Sail.Error exception) RvState α) (hc : c = true → False)
    (h : interpret fi pick B s = v) : interpret fi pick (if c = true then A else B) s = v := by
  cases c
  · exact h
  · exact (hc rfl).elim

/-- Refutes a guard on the word's bits, from the hypotheses on its fields. -/
macro "guard_false" : tactic => `(tactic| (
  intro h
  simp only [Sail.BitVec.extractLsb, Bool.and_eq_true, beq_iff_eq] at h
  first
  | bv_decide
  | (simp_all (config := { decide := true }) [encdec_uop_backwards_matches]; done)))

/-- Skips the clause at the head of the chain, its guard refuted. -/
macro "skip_guard" : tactic => `(tactic|
  (refine (skip_ite _ _ _ _ ?h).trans ?_
   case h => intro hc; exfalso; revert hc; guard_false))

/-- Skips the clause at the head of the chain, a cascade of conditionals with every guard refuted,
some after asking for an extension that is off. -/
macro "skip_cascade" : tactic => `(tactic|
  (refine (skip_none _ _ _ ?h).trans ?_
   case h =>
     repeat (first
       | rfl
       | (refine interpret_ite_neg _ _ _ _ _ ?hc ?_
          case hc => guard_false)
       | (refine (interpret_bind_of_ok _ _ _ false ?e).trans ?_
          case e =>
            first
            | (rw [currentlyEnabled_zihintpause]; rfl)
            | (rw [currentlyEnabled_zicfilp]; rfl)))
     done))

/-- The hint of a non-temporal access (Zihintntl) is off: its clause decodes nothing. -/
lemma interpret_ntl {α : Type} (m : BitVec 5) (f : ntl_type → α) (s : RvState)
    (h : encdec_ntl_backwards_matches m = true) :
    interpret fi pick (do
      let op ← encdec_ntl_backwards m
      if ((← currentlyEnabled .Ext_Zihintntl) : Bool) then pure (some (f op)) else pure none) s =
      .ok none s := by
  rw [currentlyEnabled_zihintntl]
  unfold encdec_ntl_backwards_matches at h
  unfold encdec_ntl_backwards
  split at h <;> first | rfl | exact absurd h (by simp)

/-- Skips the clause of the hints of a non-temporal access, which are off. -/
macro "skip_ntl" : tactic => `(tactic|
  (refine (skip_ite _ _ _ _ ?h).trans ?_
   case h =>
     intro hc
     simp only [Bool.and_eq_true] at hc
     exact interpret_ntl _ _ _ hc.1))

/-! ## The Fields -/

/-- The 5 bits of a register field are the field. -/
lemma extractLsb_reg (x : BitVec 5) : BitVec.extractLsb 4 0 x = x := by bv_decide

/-- A register field decodes to its register, the state as it was: the model has all 32. -/
lemma interpret_encdec_reg (x : BitVec 5) (s : RvState) :
    interpret fi pick (encdec_reg_backwards x) s = .ok (regidx.Regidx x) s := by
  simp [encdec_reg_backwards, Functions.base_E_enabled, LeanRV64D.not, Sail.BitVec.extractLsb,
    Functions.regidx_bit_width, extractLsb_reg]
  rfl

/-- The model has all 32 registers: every register field is one. -/
lemma encdec_reg_backwards_matches_eq (x : BitVec 5) : encdec_reg_backwards_matches x = true := by
  simp [encdec_reg_backwards_matches, Functions.base_E_enabled, LeanRV64D.not]

/-! ## The Register Operations -/

/-- `funct3` of each register operation of the base instructions. -/
def rtypeFunct3 : rop → BitVec 3
  | .ADD => 0 | .SUB => 0 | .SLL => 1 | .SLT => 2 | .SLTU => 3
  | .XOR => 4 | .SRL => 5 | .SRA => 5 | .OR => 6 | .AND => 7

/-- `funct7` of each register operation of the base instructions. -/
def rtypeFunct7 : rop → BitVec 7
  | .SUB => 0x20 | .SRA => 0x20 | _ => 0

set_option maxRecDepth 1000000 in
/-- A word with opcode `OP` and the function fields of the register operation `op` decodes to it,
on the word's registers. -/
lemma sail_decode_rtype (s : RvState) (w : BitVec 32) (op : rop)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = rtypeFunct3 op)
    (hf7 : w.extractLsb 31 25 = rtypeFunct7 op) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_R (.RTYPE (.Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7), op))) s := by
  cases op <;> simp only [rtypeFunct3, rtypeFunct7] at hf3 hf7 <;>
  · delta encdec_backwards
    -- the clauses before the operation's
    repeat (first | skip_guard | skip_cascade | skip_ntl)
    -- its own: the guard holds, and the registers are the word's
    refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
    rotate_left
    · simp [Sail.BitVec.extractLsb, encdec_reg_backwards_matches_eq, hop, hf3, hf7]
    · repeat refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      rfl
    · rfl

/-! ## Our Decoder and the Model's -/

/-- Our name for each of the model's base register operations. -/
def ofRop : rop → ROp
  | .ADD => .add | .SUB => .sub | .SLL => .sll | .SLT => .slt | .SLTU => .sltu
  | .XOR => .xor | .SRL => .srl | .SRA => .sra | .OR => .or | .AND => .and

/-- Our decoder reads `add` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_add {a b : ℕ} (h : decodeOp a b = some (ofRop .ADD)) :
    a = (rtypeFunct3 .ADD).toNat ∧ b = (rtypeFunct7 .ADD).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sub` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sub {a b : ℕ} (h : decodeOp a b = some (ofRop .SUB)) :
    a = (rtypeFunct3 .SUB).toNat ∧ b = (rtypeFunct7 .SUB).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sll` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sll {a b : ℕ} (h : decodeOp a b = some (ofRop .SLL)) :
    a = (rtypeFunct3 .SLL).toNat ∧ b = (rtypeFunct7 .SLL).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `slt` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_slt {a b : ℕ} (h : decodeOp a b = some (ofRop .SLT)) :
    a = (rtypeFunct3 .SLT).toNat ∧ b = (rtypeFunct7 .SLT).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sltu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sltu {a b : ℕ} (h : decodeOp a b = some (ofRop .SLTU)) :
    a = (rtypeFunct3 .SLTU).toNat ∧ b = (rtypeFunct7 .SLTU).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `xor` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_xor {a b : ℕ} (h : decodeOp a b = some (ofRop .XOR)) :
    a = (rtypeFunct3 .XOR).toNat ∧ b = (rtypeFunct7 .XOR).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `srl` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_srl {a b : ℕ} (h : decodeOp a b = some (ofRop .SRL)) :
    a = (rtypeFunct3 .SRL).toNat ∧ b = (rtypeFunct7 .SRL).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sra` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sra {a b : ℕ} (h : decodeOp a b = some (ofRop .SRA)) :
    a = (rtypeFunct3 .SRA).toNat ∧ b = (rtypeFunct7 .SRA).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `or` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_or {a b : ℕ} (h : decodeOp a b = some (ofRop .OR)) :
    a = (rtypeFunct3 .OR).toNat ∧ b = (rtypeFunct7 .OR).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `and` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_and {a b : ℕ} (h : decodeOp a b = some (ofRop .AND)) :
    a = (rtypeFunct3 .AND).toNat ∧ b = (rtypeFunct7 .AND).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder's base register operations have the model's `funct3` and `funct7`. -/
lemma decodeOp_eq_ofRop (r : rop) {a b : ℕ} (h : decodeOp a b = some (ofRop r)) :
    a = (rtypeFunct3 r).toNat ∧ b = (rtypeFunct7 r).toNat := by
  cases r
  exacts [decodeOp_eq_add h, decodeOp_eq_sub h, decodeOp_eq_sll h, decodeOp_eq_slt h,
    decodeOp_eq_sltu h, decodeOp_eq_xor h, decodeOp_eq_srl h, decodeOp_eq_sra h, decodeOp_eq_or h,
    decodeOp_eq_and h]

/-- No 32-bit register operation is a base one. -/
lemma decodeOp32_ne_ofRop (r : rop) (a b : ℕ) : decodeOp32 a b ≠ some (ofRop r) := by
  cases r <;> unfold decodeOp32 <;> split <;> simp [ofRop]

/-- A word our decoder reads as a base register operation has the opcode `OP` and the model's
`funct3` and `funct7` for it. -/
lemma decode_eq_rtype (r : rop) {w : ℕ} (h : decode w = some (.r (ofRop r))) :
    opcode w = 51 ∧ funct3 w = (rtypeFunct3 r).toNat ∧ funct7 w = (rtypeFunct7 r).toNat := by
  unfold decode at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    simp_all [decodeOp32_ne_ofRop]
  exact decodeOp_eq_ofRop r h

/-- A field of a word, as a number: its bits. -/
lemma extractLsb_toNat (w : BitVec 32) (hi lo : ℕ) :
    (w.extractLsb hi lo).toNat = bits w.toNat lo (hi - lo + 1) := by
  simp [BitVec.extractLsb, BitVec.extractLsb', bits, Nat.shiftRight_eq_div_pow]

/-- A field of a word whose bits are `n`. -/
lemma field_eq {w : BitVec 32} {hi lo : ℕ} {n : ℕ} (h : bits w.toNat lo (hi - lo + 1) = n) :
    w.extractLsb hi lo = BitVec.ofNat _ n := by
  apply BitVec.eq_of_toNat_eq
  rw [extractLsb_toNat, h]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt]
  rw [← h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A word our decoder reads as a base register operation is one the model decodes to it, on the
word's registers. -/
lemma sail_decode_rop (r : rop) (w : BitVec 32) (h : decode w.toNat = some (.r (ofRop r)))
    (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_R (.RTYPE (.Regidx (w.extractLsb 24 20), .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7), r))) s := by
  obtain ⟨h1, h2, h3⟩ := decode_eq_rtype r h
  exact sail_decode_rtype s w r (field_eq h1) (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)
    (by rw [field_eq (hi := 31) (lo := 25) h3]; simp)

end Zisk.RiscV
