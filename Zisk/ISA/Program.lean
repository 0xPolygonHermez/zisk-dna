import Mathlib.Data.List.Find
import Zisk.ISA.Operations

/-!
# Programs

A program is a sequence of instructions, each at an address. An instruction runs an operation on
two operands, `a` and `b`, which gives a result `c` and a flag. Each operand is an immediate, a word
of memory or the previous result, and `b` may also be loaded from an address relative to `a`. The
instruction may store `c` to memory, at a fixed address or one relative to `a`, and then jumps by
one of two offsets, the first if the flag is set, or, for a computed jump, to `c` plus the first.
A valid program is one the machine can run (`Program.Valid`).
-/

namespace Zisk

/-- An instruction of the program. -/
structure Instr where
  /-- The operation. -/
  op : ℕ
  /-- Whether the operation is external. -/
  external : Bool
  /-- Whether operand `a` is immediate. -/
  aSrcImm : Bool
  /-- Whether operand `a` is read from memory. -/
  aSrcMem : Bool
  /-- The immediate value of operand `a`, or the byte address it is read from if `aSrcMem` is
  true. -/
  aImm : ℕ
  /-- Whether operand `b` is immediate. -/
  bSrcImm : Bool
  /-- Whether operand `b` is read from memory. -/
  bSrcMem : Bool
  /-- The immediate value of operand `b`, or the byte address it is read from if `bSrcMem` is
  true. -/
  bImm : ℕ
  /-- Whether the result is stored to memory. -/
  storeMem : Bool
  /-- The byte address the result is stored to. -/
  storeOffset : ℕ
  /-- The first jump offset. -/
  jmp1 : ℤ
  /-- The second jump offset. -/
  jmp2 : ℤ
  /-- Whether the next `pc` is computed from the result `c`. -/
  setPc : Bool
  /-- Whether operand `b` is loaded indirectly: from the byte address `a + bIndOffset`. -/
  bSrcInd : Bool
  /-- The signed offset of an indirect load of `b` from `a`. -/
  bIndOffset : ℤ
  /-- Whether the result is stored indirectly: to the byte address `a + storeIndOffset`. -/
  storeInd : Bool
  /-- The signed offset of an indirect store from `a`. -/
  storeIndOffset : ℤ
  /-- The bytes an indirect load or store reads or writes. -/
  indWidth : ℕ

/-- A valid instruction: one the machine can run. -/
structure Instr.Valid (ins : Instr) : Prop where
  /-- An external operation is one of the operations an instruction may run. -/
  external : ins.external → ins.op ∈ instructionOps
  /-- If the operation is not external, then it should be an internal one. -/
  internal : ins.external = false → ins.op = OP_FLAG ∨ ins.op = OP_COPYB
  /-- The immediate of `a` is a 64-bit value. -/
  aImm : ins.aImm < 2 ^ 64
  /-- The immediate of `b` is a 64-bit value. -/
  bImm : ins.bImm < 2 ^ 64
  /-- The address a direct store writes to is below `2³²`. -/
  storeOffset : ins.storeOffset < 2 ^ 32
  /-- `a` comes from an immediate or from memory, not both. -/
  aSrc : ins.aSrcImm = true → ins.aSrcMem = false
  /-- `b` comes from an immediate or from memory, not both. -/
  bSrc : ins.bSrcImm = true → ins.bSrcMem = false
  /-- An indirect load of `b` is its only source. -/
  bInd : ins.bSrcInd = true → ins.bSrcImm = false ∧ ins.bSrcMem = false
  /-- A store is direct or indirect, not both. -/
  storeKind : ins.storeInd = true → ins.storeMem = false
  /-- An indirect access reads or writes 1, 2, 4 or 8 bytes. -/
  indWidth : ins.indWidth = 1 ∨ ins.indWidth = 2 ∨ ins.indWidth = 4 ∨ ins.indWidth = 8
  /-- The offsets of indirect accesses are below `2³²` in size. -/
  bIndOffset : ins.bIndOffset.natAbs < 2 ^ 32
  /-- The offset of an indirect store is below `2³²` in size. -/
  storeIndOffset : ins.storeIndOffset.natAbs < 2 ^ 32

/-- What a program is: a sequence of instructions, each at a specific address. -/
structure Program where
  /-- The number of instructions. -/
  size : ℕ
  /-- The address of each instruction. -/
  addr : ℕ → ℕ
  /-- Each instruction. -/
  instr : ℕ → Instr

/-- A valid program: one the machine can run. -/
structure Program.Valid (prog : Program) (p : ℕ) : Prop where
  /-- The program has at least one instruction. -/
  size : 0 < prog.size
  /-- No two instructions share an address, even in the field. -/
  addr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s
  /-- Every instruction of the program is valid. -/
  instr : ∀ r < prog.size, (prog.instr r).Valid

variable {p : ℕ}

/-- The instruction at `pc`. -/
def Program.at (prog : Program) (pc : ZMod p) : Instr :=
  match (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | some r => prog.instr r
  | none => ⟨0, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0,
    8⟩

/-- When no two instructions share an address, the instruction at the address of instruction `r`
is instruction `r`. -/
lemma Program.at_eq (prog : Program)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    {r : ℕ} (hr : r < prog.size) {pc : ZMod p} (h : (prog.addr r : ZMod p) = pc) :
    prog.at pc = prog.instr r := by
  unfold Program.at
  cases hfind : (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true h) (hfind r (List.mem_range.2 hr))
  | some s =>
    have hs := List.find?_some hfind
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hs
    simp only
    rw [haddr s hmem r hr (hs.trans h.symm)]

end Zisk
