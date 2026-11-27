import Mathlib.Data.List.Find
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Iterate
import Zisk.Correct

/-!
# Running a Program

Tools to prove what a concrete program outputs. The machine's program counter is a field element,
so its run does not compute for a generic `p`. Over the naturals it does: `stepNat` is the same
step on an `NState`, whose memory is the list of the words written to it, at their byte addresses,
latest first; and while
the program counters stay below `2³²` the run is the natural one, cast into the field (`run_eq`).
So what a program does can be checked by `decide`, and `outputs_of_run` turns that into what every
accepted proof of it shows: its public outputs.

The natural run starts from an empty memory, and an accepted proof shows the run on some input. A
run that never reads a byte of the input data's region (`ReadsNoInput`, checked by `decide` too) is
the same on every input (`run_eqFrom`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-- The instruction programs fall back to where there is none: `FLAG` with no jump, which stays
put. -/
instance : Inhabited Instr :=
  ⟨⟨0, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0, 8⟩⟩

/-- A program from its instructions at their addresses. -/
def Program.ofList (l : List (ℕ × Instr)) : Program where
  size := l.length
  addr r := (l.getD r (0, default)).1
  instr r := (l.getD r (0, default)).2

/-- The instruction at the address `pc`, a natural number. -/
def Program.atNat (prog : Program) (pc : ℕ) : Instr :=
  match (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) with
  | some r => prog.instr r
  | none => ⟨0, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0,
    8⟩

/-- With addresses below `p`, the instruction at `pc` is the one at the natural number `pc`. -/
lemma Program.at_natCast (prog : Program) (haddr : ∀ r < prog.size, prog.addr r < p)
    {pc : ℕ} (hpc : pc < p) : prog.at (pc : ZMod p) = prog.atNat pc := by
  have h : (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) =
      (List.range prog.size).find? (fun r => decide (prog.addr r = pc)) := by
    apply List.find?_congr
    intro r hr
    have := haddr r (List.mem_range.1 hr)
    simp only [decide_eq_decide]
    exact ⟨natCast_inj this hpc, congrArg _⟩
  unfold Program.at Program.atNat
  rw [h]
  rfl

/-! ## The Run over the Naturals -/

/-- A state of the machine over the naturals: the program counter, the last result, and the
memory, as the values written to it at their byte addresses, with their widths, latest first. -/
structure NState where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ℕ
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The writes to memory, latest first: each its byte address, its value and its width in bytes.
  -/
  mem : List (ℕ × ℕ × ℕ)
deriving DecidableEq

/-- The byte at address `a`: that of the latest value written over it, little-endian, or 0. -/
def memGet : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (b, v, w) :: l, a => if b ≤ a ∧ a < b + w then v / 256 ^ (a - b) % 256 else memGet l a

/-- The memory after the instruction stores its result `c`, if it does: its 8 bytes at its
address, or its low `indWidth` bytes from `a + storeIndOffset`. -/
def Instr.storeNat (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  if ins.storeMem then (ins.storeOffset, c, 8) :: l
  else if ins.storeInd then (indAddr a ins.storeIndOffset, c, ins.indWidth) :: l else l

/-- Storing over the naturals is storing. -/
lemma Instr.memGet_storeNat (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ)) (c : ℕ) :
    memGet (ins.storeNat a l c) = ins.store a (memGet l) c := by
  funext x
  unfold Instr.storeNat Instr.store
  split_ifs <;> rfl

/-- The next program counter, as an integer, from `pc`, the result `c` and the flag. -/
def Instr.nextPcInt (ins : Instr) (pc c flag : ℕ) : ℤ :=
  (ins.setPc.toNat : ℤ) * (((c % 2 ^ 32 : ℕ) : ℤ) + ins.jmp1) +
    (1 - (ins.setPc.toNat : ℤ)) * ((pc : ℤ) + ins.jmp2) + (flag : ℤ) * (ins.jmp1 - ins.jmp2)

/-- The program counter after `s`, as an integer. -/
def stepPcInt (prog : Program) (s : NState) : ℤ :=
  let ins := prog.atNat s.pc
  let a := ins.srcA s.c (memGet s.mem)
  let b := ins.srcB a s.c (memGet s.mem)
  ins.nextPcInt s.pc (ins.result a b) (ins.flag a b)

/-- One step of the machine over the naturals. -/
def stepNat (prog : Program) (s : NState) : NState :=
  let ins := prog.atNat s.pc
  let a := ins.srcA s.c (memGet s.mem)
  let c := ins.result a (ins.srcB a s.c (memGet s.mem))
  ⟨(stepPcInt prog s).toNat, c, ins.storeNat a s.mem c⟩

/-- Where the natural run starts: `BOOT_ADDR`, with `c = 0` and no writes. -/
def boot : NState := ⟨BOOT_ADDR, 0, []⟩

/-- The run over the naturals stays in range for its first `n` steps: its program counters are
below `2³²`, and the next one is never negative. -/
def InRange (prog : Program) (n : ℕ) : Prop :=
  ∀ k ≤ n, ((stepNat prog)^[k] boot).pc < 2 ^ 32 ∧ 0 ≤ stepPcInt prog ((stepNat prog)^[k] boot)

/-! ## Runs that Read No Input -/

/-- The byte at address `a` from the writes `l`, latest first, over the memory `base`: that of the
latest value written over it, or `base`'s. -/
def memGetFrom (base : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], a => base a
  | (b, v, w) :: l, a => if b ≤ a ∧ a < b + w then v / 256 ^ (a - b) % 256 else memGetFrom base l a

/-- Storing over the naturals, over a memory, is storing. -/
lemma Instr.memGetFrom_storeNat (base : ℕ → ℕ) (ins : Instr) (a : ℕ) (l : List (ℕ × ℕ × ℕ))
    (c : ℕ) : memGetFrom base (ins.storeNat a l c) = ins.store a (memGetFrom base l) c := by
  funext x
  unfold Instr.storeNat Instr.store
  split_ifs <;> rfl

/-- Whether the byte address `a` is in the input data's region. -/
def InInput (a : ℕ) : Prop := INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + MAX_INPUT_SIZE

/-- Whether a byte address is in the input data's region is decidable. -/
instance (a : ℕ) : Decidable (InInput a) := by unfold InInput; infer_instance

/-- Outside the input data's region, the memory a run on any input starts with is empty. -/
lemma memGetFrom_inputMem (input : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) {a : ℕ} (ha : ¬ InInput a) :
    memGetFrom (inputMem input) l a = memGet l a := by
  induction l with
  | nil =>
    have ha' : ¬ (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + MAX_INPUT_SIZE) := ha
    simp [memGetFrom, memGet, inputMem, ha']
  | cons x l ih =>
    obtain ⟨b, v, w⟩ := x
    simp only [memGetFrom, memGet, ih]

/-- Whether one of the `w` bytes from `x` is in the input data's region. -/
def hitsInput (x w : ℕ) : Bool := (List.range w).any fun k => decide (InInput (x + k))

/-- The `w` bytes from `x`, none in the input data's region, read the same on every input. -/
lemma loadN_inputMem (input : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) {x w : ℕ}
    (h : hitsInput x w = false) :
    loadN (memGetFrom (inputMem input) l) x w = loadN (memGet l) x w := by
  unfold loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have : ¬ InInput (x + k) := by
    have := List.any_eq_false.1 h k (List.mem_range.2 (Finset.mem_range.1 hk))
    simpa using this
  rw [memGetFrom_inputMem input l this]

/-- Whether the step from `s` reads a byte of the input data's region: an operand loaded from
memory, directly or indirectly. -/
def readsInput (prog : Program) (s : NState) : Bool :=
  let ins := prog.atNat s.pc
  (!ins.aSrcImm && ins.aSrcMem && hitsInput (ins.aImm % 2 ^ 32) 8) ||
  (!ins.bSrcImm && ins.bSrcMem && hitsInput (ins.bImm % 2 ^ 32) 8) ||
  (!ins.bSrcImm && !ins.bSrcMem && ins.bSrcInd &&
    hitsInput (indAddr (ins.srcA s.c (memGet s.mem)) ins.bIndOffset) ins.indWidth)

/-- A step that reads no input takes the same operands on every input. -/
lemma operands_inputMem (input : ℕ → ℕ) {prog : Program} {s : NState}
    (hr : readsInput prog s = false) :
    (prog.atNat s.pc).srcA s.c (memGetFrom (inputMem input) s.mem) =
        (prog.atNat s.pc).srcA s.c (memGet s.mem) ∧
      (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem)) s.c
          (memGetFrom (inputMem input) s.mem) =
        (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem)) s.c (memGet s.mem) := by
  simp only [readsInput, Bool.or_eq_false_iff] at hr
  obtain ⟨⟨ha, hb⟩, hi⟩ := hr
  constructor
  · unfold Instr.srcA load8
    split_ifs with h1 h2
    · rfl
    · rw [loadN_inputMem input s.mem (by simpa [h1, h2] using ha)]
    · rfl
  · unfold Instr.srcB load8
    split_ifs with h1 h2 h3
    · rfl
    · rw [loadN_inputMem input s.mem (by simpa [h1, h2] using hb)]
    · rw [loadN_inputMem input s.mem (by simpa [h1, h2, h3] using hi)]
    · rfl

/-- A state over the naturals as a state of the machine on the input `input`: its writes over the
memory the run on `input` starts with. -/
def toStateFrom (input : ℕ → ℕ) (s : NState) : State p :=
  ⟨(s.pc : ZMod p), s.c, memGetFrom (inputMem input) s.mem⟩

/-- A step that reads no input, from a program counter below `p` to a non-negative one, is the
natural step, on every input. -/
lemma step_toStateFrom (input : ℕ → ℕ) {prog : Program} (haddr : ∀ r < prog.size, prog.addr r < p)
    {s : NState} (hpc : s.pc < p) (hnext : 0 ≤ stepPcInt prog s) (hr : readsInput prog s = false) :
    State.step prog (toStateFrom (p := p) input s) = toStateFrom input (stepNat prog s) := by
  obtain ⟨ha, hb⟩ := operands_inputMem input hr
  simp only [toStateFrom, State.step, prog.at_natCast haddr hpc, ha, hb, stepNat]
  ext
  · simp only
    have e : (((stepPcInt prog s).toNat : ℕ) : ZMod p) = ((stepPcInt prog s : ℤ) : ZMod p) := by
      have := congrArg (Int.cast : ℤ → ZMod p) (Int.toNat_of_nonneg hnext)
      simpa only [Int.cast_natCast] using this
    rw [e]
    simp only [stepPcInt, Instr.nextPcInt, nextPc, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_one]
  · rfl
  · simp only [Instr.memGetFrom_storeNat]

/-- The run over the naturals reads no input in its first `n + 1` steps. -/
def ReadsNoInput (prog : Program) (n : ℕ) : Prop :=
  ∀ k ≤ n, readsInput prog ((stepNat prog)^[k] boot) = false

/-- **A run that reads no input is the same on every input.** A run that stays in range and reads
no input for `n` steps and then stops is, on every input, the natural run up to step `n`, and that
state after it. -/
lemma run_eqFrom (input : ℕ → ℕ) {prog : Program} (hp : 2 ^ 32 < p)
    (haddr : ∀ r < prog.size, prog.addr r < 2 ^ 32) {n : ℕ} (hrange : InRange prog n)
    (hno : ReadsNoInput prog n)
    (hfix : stepNat prog ((stepNat prog)^[n] boot) = (stepNat prog)^[n] boot) (k : ℕ) :
    (State.step prog)^[k] (State.boot input : State p) =
      toStateFrom input ((stepNat prog)^[min k n] boot) := by
  have haddr' : ∀ r < prog.size, prog.addr r < p := fun r hr => by have := haddr r hr; omega
  have run : ∀ k ≤ n, (State.step prog)^[k] (State.boot input : State p) =
      toStateFrom input ((stepNat prog)^[k] boot) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      obtain ⟨hpc, hnext⟩ := hrange k (by omega)
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply',
        step_toStateFrom input haddr' (by omega) hnext (hno k (by omega))]
  rcases le_total k n with hk | hk
  · rw [min_eq_left hk, run k hk]
  · rw [min_eq_right hk, show k = (k - n) + n by omega, Function.iterate_add_apply, run n le_rfl]
    obtain ⟨hpc, hnext⟩ := hrange n le_rfl
    apply Function.iterate_fixed
    rw [step_toStateFrom input haddr' (by omega) hnext (hno n le_rfl), hfix]

/-! ## What a Program Outputs -/

/-- The step from `s` writes `out i` to every index `i` it writes: if it runs a `PUBOUT`, its
value is `out` of its index. -/
def PuboutOk (prog : Program) (out : ℕ → ℕ) (s : NState) : Prop :=
  (prog.atNat s.pc).external = true → (prog.atNat s.pc).op = OP_PUBOUT →
    (prog.atNat s.pc).srcB ((prog.atNat s.pc).srcA s.c (memGet s.mem)) s.c (memGet s.mem) =
      out ((prog.atNat s.pc).srcA s.c (memGet s.mem))

variable [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- What every accepted proof of a program shows: if its run over the naturals stays in range and
reads no input for `n` steps and then stops, and every `PUBOUT` on the way writes `out i` to index
`i`, then the public output `i` is `out i`, whatever the input. -/
theorem outputs_of_run {prog : Program} (hprog : prog.Valid p)
    (haddr : ∀ r < prog.size, prog.addr r < 2 ^ 32) {n : ℕ} (out : ℕ → ℕ)
    (hrange : InRange prog n) (hno : ReadsNoInput prog n)
    (hfix : stepNat prog ((stepNat prog)^[n] boot) = (stepNat prog)^[n] boot)
    (hout : ∀ k ≤ n, PuboutOk prog out ((stepNat prog)^[k] boot))
    (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (hM : 0 < M)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = out i := by
  intro i hi
  have hp : 2 ^ 40 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpM
  -- some step of the run writes the public output `i` to index `i`
  obtain ⟨input, -, _, -, -, -, -, hwrite⟩ :=
    ziskSystem_run N M hN hM hN_max hpM prog hprog publics w accepts
  obtain ⟨k, -, s, hs, he, hop, hA, hB⟩ := hwrite i hi
  -- that step is a step of the natural run, which reads no input
  rw [run_eqFrom input (by omega) haddr hrange hno hfix k] at hs
  subst hs
  have hm := hout (min k n) (min_le_right _ _)
  have hpc := (hrange (min k n) (min_le_right _ _)).1
  obtain ⟨ea, eb⟩ := operands_inputMem input (hno (min k n) (min_le_right _ _))
  simp only [toStateFrom, prog.at_natCast (fun r hr => by have := haddr r hr; omega)
    (show ((stepNat prog)^[min k n] boot).pc < p by omega), ea, eb] at he hop hA hB
  rw [← hB, hm he hop, hA]

/-! ## Checking a Program -/

/-- Whether an instruction is valid, as a boolean. -/
def Instr.validB (ins : Instr) : Bool :=
  (!ins.external || decide (ins.op ∈ instructionOps)) &&
    (ins.external || decide (ins.op = OP_FLAG ∨ ins.op = OP_COPYB)) &&
    decide (ins.aImm < 2 ^ 64) && decide (ins.bImm < 2 ^ 64) &&
    decide (ins.storeOffset < 2 ^ 32) && (!ins.aSrcImm || !ins.aSrcMem) &&
    (!ins.bSrcImm || !ins.bSrcMem) && (!ins.bSrcInd || (!ins.bSrcImm && !ins.bSrcMem)) &&
    (!ins.storeInd || !ins.storeMem) &&
    decide (ins.indWidth = 1 ∨ ins.indWidth = 2 ∨ ins.indWidth = 4 ∨ ins.indWidth = 8) &&
    decide (ins.bIndOffset.natAbs < 2 ^ 32) && decide (ins.storeIndOffset.natAbs < 2 ^ 32)

/-- An instruction whose check passes is valid. -/
lemma Instr.valid_of_validB {ins : Instr} (h : ins.validB = true) : ins.Valid := by
  simp only [validB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  refine ⟨fun he => ?_, fun he => ?_, h3, h4, h5, fun ha => ?_, fun hb => ?_, fun hi => ?_,
    fun hs => ?_, h10, h11, h12⟩
  · rcases h1 with h | h
    · simp [he] at h
    · exact h
  · rcases h2 with h | h
    · simp [he] at h
    · exact h
  · rcases h6 with h | h
    · simp [ha] at h
    · exact h
  · rcases h7 with h | h
    · simp [hb] at h
    · exact h
  · rcases h8 with h | h
    · simp [hi] at h
    · exact h
  · rcases h9 with h | h
    · simp [hs] at h
    · exact h

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A program is valid if its addresses are distinct and below `p`, its instructions are valid,
and it has one. -/
lemma Program.valid_of_check {prog : Program} (hp : 2 ^ 32 < p)
    (haddr : ∀ r < prog.size, prog.addr r < 2 ^ 32)
    (hnodup : ((List.range prog.size).map prog.addr).Nodup)
    (hins : ∀ r < prog.size, (prog.instr r).validB = true) (hsize : 0 < prog.size) :
    prog.Valid p where
  addr r hr s hs h :=
    List.inj_on_of_nodup_map hnodup (List.mem_range.2 hr) (List.mem_range.2 hs)
      (natCast_inj (by have := haddr r hr; omega) (by have := haddr s hs; omega) h)
  instr r hr := Instr.valid_of_validB (hins r hr)
  size := hsize

end Zisk
