import Zisk.RiscV.Sail.Extensions
import Zisk.RiscV.Decode

/-!
# The Model's Decoder

How to prove what Sail's RISC-V decoder (`encdec_backwards`) returns on a word: the lemmas and
tactics the proofs for each kind of instruction share (`DecodeReg.lean`, the register operations).

The decoder is a chain of some 400 clauses, one per encoding, tried in order: a guard on the word's
bits and, if it holds, the instruction, or nothing where its extension is off. So a proof walks the
chain from its head, a clause at a time. A clause before the instruction's own decodes nothing
(`skip_ite`, `skip_none`): its guard fails (`skip_guard`, `skip_cascade`) or its extension is off
(`skip_ntl`, `skip_rv32`); `sail_walk` skips them all. The instruction's own clause decodes it
(`take_ite`): its guard holds (`take_guard`) and its body reads the word's fields (`body_prep`,
`body_run`); `sail_decode` does it all. The rest of the chain is never looked at.
-/
namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## One Clause at a Time -/

/-- A clause that decodes nothing, the chain goes on to the next. -/
lemma skip_ite {α β : Type} (c : Bool) (A : SailM (Option α)) (k : Option α → SailM β)
    (s : RvState) (h : c = true → interpret fi pick A s = .ok none s) :
    interpret fi pick ((if c = true then A else pure none) >>= k) s =
      interpret fi pick (k none) s := by
  cases c
  · rfl
  · exact interpret_bind_of_ok _ _ _ _ (by simpa using h rfl)

/-- A clause of any shape that decodes nothing, the chain goes on to the next. -/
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

/-- A conditional whose condition `c` holds is its `then` branch. -/
lemma interpret_ite_pos {α : Type} (c : Bool) (A B : SailM α) (s : RvState)
    (v : EStateM.Result (Sail.Error exception) RvState α) (hc : c = true)
    (h : interpret fi pick A s = v) : interpret fi pick (if c = true then A else B) s = v := by
  subst hc
  exact h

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
            | (rw [currentlyEnabled_zicfilp]; rfl)
            | (rw [currentlyEnabled_svinval]; rfl)))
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

/-- A register field decodes to its register, the state as it was. -/
lemma interpret_encdec_reg (x : BitVec 5) (s : RvState) :
    interpret fi pick (encdec_reg_backwards x) s = .ok (regidx.Regidx x) s := by
  simp [encdec_reg_backwards, Functions.base_E_enabled, LeanRV64D.not, Sail.BitVec.extractLsb,
    Functions.regidx_bit_width, extractLsb_reg]
  rfl

/-- The model has all 32 registers. -/
lemma encdec_reg_backwards_matches_eq (x : BitVec 5) : encdec_reg_backwards_matches x = true := by
  simp [encdec_reg_backwards_matches, Functions.base_E_enabled, LeanRV64D.not]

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

/-- The prefetches (Zicbop) are off: their clause decodes nothing, though its guard holds on some
words of `ori` to `x0`. -/
lemma interpret_zicbop {α : Type} (m r : BitVec 5) (f : cbop_zicbop → regidx → α) (s : RvState)
    (h : encdec_cbop_zicbop_backwards_matches m = true) :
    interpret fi pick (do
      let c ← encdec_cbop_zicbop_backwards m
      let rs ← encdec_reg_backwards r
      if ((← currentlyEnabled .Ext_Zicbop) : Bool) then pure (some (f c rs)) else pure none) s =
      .ok none s := by
  rw [currentlyEnabled_zicbop]
  have hm : m = 0#5 ∨ m = 1#5 ∨ m = 3#5 := by revert m; decide
  rcases hm with rfl | rfl | rfl <;>
  · refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl

/-- Skips the clause of the prefetches, which are off. -/
macro "skip_zicbop" : tactic => `(tactic|
  (refine (skip_ite _ _ _ _ ?h).trans ?_
   case h =>
     intro hc
     simp only [Bool.and_eq_true] at hc
     exact interpret_zicbop _ _ _ _ hc.1.1))

/-! ## Walking to the Clause -/

/-- Skips the clause of `zext.h` on RV32, which the word of `pack` from `x0` also matches: on RV64
its body decodes nothing. -/
macro "skip_rv32" : tactic => `(tactic|
  (refine (skip_ite _ _ _ _ ?hz).trans ?_
   case hz =>
     intro _
     refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
     refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
     refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ (by assumption))).trans ?_
     rfl))

/-- Walks the decoder's chain to the clause of the word's instruction. -/
macro "sail_walk" : tactic => `(tactic|
  repeat (first | skip_guard | skip_zicbop | skip_cascade | skip_ntl | skip_rv32))

/-! ## Taking the Clause -/

/-- Proves the guard of the instruction's own clause from the word's fields. -/
macro "take_guard" : tactic => `(tactic| (
  simp only [Sail.BitVec.extractLsb, encdec_reg_backwards_matches_eq, bool_bit_backwards_matches,
    *] at *
  first | rfl | decide | (simp only [Bool.and_eq_true, beq_iff_eq]; bv_decide)))

/-- Prepares the body of the instruction's own clause: its fields, and its binds flattened. -/
macro "body_prep" : tactic => `(tactic| (
  simp only [Sail.BitVec.extractLsb, orM, andM, freeM_bind_assoc, *] at *))

/-- Runs the body of the instruction's own clause, prepared by `body_prep`: it reads the word's
registers, asks for extensions that are on (Zba, Zbb and Zbs with B, from a hypothesis on
`misa`; Zbkb, Zifencei) and returns the instruction. -/
macro "body_run" : tactic => `(tactic| (
  repeat (first
    | refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ (by assumption))).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ (ce_Zba _ (by assumption))).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ (ce_Zbs _ (by assumption))).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ (ce_Zbkb _)).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ (ce_Zifencei _)).trans ?_
    | refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_)
  rfl))

/-- Decodes a word to the instruction of its clause: walks the chain to it, proves its guard and
runs its body. -/
macro "sail_decode" : tactic => `(tactic| (
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    body_run
  · rfl))

end Zisk.RiscV
