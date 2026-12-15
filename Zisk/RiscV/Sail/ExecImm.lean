import Zisk.RiscV.Sail.Exec

/-!
# The Model's Execution of the Other Simple Instructions

What the model's `execute` does with the instructions that, like the register operations
(`Exec.lean`), write `rd` and go on to the next instruction: the operations with an immediate
(`addi`, …, `addiw`), the shifts by an immediate and the bit operations that take the same 6-bit
immediate, the operations on one register (`clz`, …, `zext.h`), `lui` and `auipc`; and the fences,
which change nothing.

Each kind has the model's instruction for a word (`sailIInst`, `sailShInst`, `sailUInst`,
`sailFenceInst`) and, but for the fences, RISC-V's value of it (`sailIFun`, `sailShFun`,
`sailUFun`, riscv-lean's `utype`): the model writes that value to `rd` (`interpret_execute_sailI`,
…). riscv-lean proves the model's execution of each instruction is its value written to `rd`
(`itype_addi_eq`, …); here the writing is run on a state.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-- RISC-V's shape of an operation on one register, `f` on the value of `rs1`, written to `rd`:
it retires. -/
lemma interpret_skeleton_unary (rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64) (s : RvState) :
    interpret fi pick (skeleton_unary (.Regidx rs1) (.Regidx rd) f) s =
      .ok (.Retire_Success ()) (s.setX rd.toNat (f (s.x rs1.toNat))) := by
  unfold skeleton_unary
  sail_step interpret_rX_bits rs1 s
  sail_step interpret_wX_bits rd _ s
  rfl

/-! ## The Operations with an Immediate -/

/-- The model's instruction for an operation with an immediate, on the word `w`'s immediate and
registers. -/
def sailIInst (op : IOp) (w : BitVec 32) : instruction :=
  let imm := w.extractLsb 31 20
  let rs1 := regidx.Regidx (w.extractLsb 19 15)
  let rd := regidx.Regidx (w.extractLsb 11 7)
  match op with
  | .addi => .Make_instruction_I (.ITYPE (imm, rs1, rd, .ADDI))
  | .slti => .Make_instruction_I (.ITYPE (imm, rs1, rd, .SLTI))
  | .sltiu => .Make_instruction_I (.ITYPE (imm, rs1, rd, .SLTIU))
  | .xori => .Make_instruction_I (.ITYPE (imm, rs1, rd, .XORI))
  | .ori => .Make_instruction_I (.ITYPE (imm, rs1, rd, .ORI))
  | .andi => .Make_instruction_I (.ITYPE (imm, rs1, rd, .ANDI))
  | .addiw => .Make_instruction_A (.ADDIW (imm, rs1, rd))

/-- RISC-V's value of an operation with the immediate `imm`, on the value of `rs1`. -/
def sailIFun (op : IOp) (imm : BitVec 12) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .addi => SailRV64.itype imm x .ADDI
  | .slti => SailRV64.itype imm x .SLTI
  | .sltiu => SailRV64.itype imm x .SLTIU
  | .xori => SailRV64.itype imm x .XORI
  | .ori => SailRV64.itype imm x .ORI
  | .andi => SailRV64.itype imm x .ANDI
  | .addiw => SailRV64.addiw imm x

/-- An operation with an immediate: RISC-V's value of it on `x rs1`, written to `x rd`. -/
lemma interpret_execute_sailI (op : IOp) (w : BitVec 32) (s : RvState) :
    interpret fi pick (execute (sailIInst op w)) s =
      .ok (.Retire_Success ())
        (s.setX (w.extractLsb 11 7).toNat
          (sailIFun op (w.extractLsb 31 20) (s.x (w.extractLsb 19 15).toNat))) := by
  cases op <;> simp only [sailIInst, execute] <;>
    first
    | rw [itype_addi_eq] | rw [itype_slti_eq] | rw [itype_sltiu_eq] | rw [itype_xori_eq]
    | rw [itype_ori_eq] | rw [itype_andi_eq] | rw [addiw_eq]
  all_goals exact interpret_skeleton_unary _ _ _ s

/-! ## The Shifts by an Immediate -/

/-- The model's instruction for a shift by an immediate, or a bit operation that takes the same
immediate, on the word `w`'s shift amount and registers: 6 bits of it, or 5 for the 32-bit
shifts. -/
def sailShInst (op : ShOp) (w : BitVec 32) : instruction :=
  let sh := w.extractLsb 25 20
  let sh5 := w.extractLsb 24 20
  let rs1 := regidx.Regidx (w.extractLsb 19 15)
  let rd := regidx.Regidx (w.extractLsb 11 7)
  match op with
  | .slli => .Make_instruction_S (.SHIFTIOP (sh, rs1, rd, .SLLI))
  | .srli => .Make_instruction_S (.SHIFTIOP (sh, rs1, rd, .SRLI))
  | .srai => .Make_instruction_S (.SHIFTIOP (sh, rs1, rd, .SRAI))
  | .slliw => .Make_instruction_S (.SHIFTIWOP (sh5, rs1, rd, .SLLIW))
  | .srliw => .Make_instruction_S (.SHIFTIWOP (sh5, rs1, rd, .SRLIW))
  | .sraiw => .Make_instruction_S (.SHIFTIWOP (sh5, rs1, rd, .SRAIW))
  | .rori => .Make_instruction_R (.RORI (sh, rs1, rd))
  | .roriw => .Make_instruction_R (.RORIW (sh5, rs1, rd))
  | .bclri => .Make_instruction_Z (.ZBS_IOP (sh, rs1, rd, .BCLRI))
  | .bexti => .Make_instruction_Z (.ZBS_IOP (sh, rs1, rd, .BEXTI))
  | .binvi => .Make_instruction_Z (.ZBS_IOP (sh, rs1, rd, .BINVI))
  | .bseti => .Make_instruction_Z (.ZBS_IOP (sh, rs1, rd, .BSETI))
  | .slliUw => .Make_instruction_S (.SLLIUW (sh, rs1, rd))

/-- RISC-V's value of a shift by an immediate, or a bit operation that takes the same immediate,
from the word `w`, on the value of `rs1`. -/
def sailShFun (op : ShOp) (w : BitVec 32) (x : BitVec 64) : BitVec 64 :=
  let sh := w.extractLsb 25 20
  let sh5 := w.extractLsb 24 20
  match op with
  | .slli => SailRV64.shiftiop sh .SLLI x
  | .srli => SailRV64.shiftiop sh .SRLI x
  | .srai => SailRV64.shiftiop sh .SRAI x
  | .slliw => SailRV64.shiftiwop sh5 .SLLIW x
  | .srliw => SailRV64.shiftiwop sh5 .SRLIW x
  | .sraiw => SailRV64.shiftiwop sh5 .SRAIW x
  | .rori => SailRV64.zbb_rori sh x
  | .roriw => SailRV64.zbb_roriw sh5 x
  | .bclri => SailRV64.zbs_iop sh x .BCLRI
  | .bexti => SailRV64.zbs_iop sh x .BEXTI
  | .binvi => SailRV64.zbs_iop sh x .BINVI
  | .bseti => SailRV64.zbs_iop sh x .BSETI
  | .slliUw => SailRV64.zba_slliuw sh x

/-- A shift by an immediate, or a bit operation that takes the same immediate: RISC-V's value of
it on `x rs1`, written to `x rd`. -/
lemma interpret_execute_sailSh (op : ShOp) (w : BitVec 32) (s : RvState) :
    interpret fi pick (execute (sailShInst op w)) s =
      .ok (.Retire_Success ())
        (s.setX (w.extractLsb 11 7).toNat (sailShFun op w (s.x (w.extractLsb 19 15).toNat))) := by
  cases op <;> simp only [sailShInst, execute] <;>
    first
    | rw [shiftiop_slli_eq] | rw [shiftiop_srli_eq] | rw [shiftiop_srai_eq]
    | rw [shiftiwop_slliw_eq] | rw [shiftiwop_srliw_eq] | rw [shiftiwop_sraiw_eq]
    | rw [zbb_rori_eq] | rw [zbb_roriw_eq] | rw [zbs_iop_eq] | rw [zba_slliuw_eq]
  all_goals exact interpret_skeleton_unary _ _ _ s

/-! ## The Operations on One Register -/

/-- The model's instruction for an operation on one register, on `rs1` and `rd`. -/
def sailUInst (op : UOp) (rs1 rd : regidx) : instruction :=
  match op with
  | .clz => .Make_instruction_C (.CLZ (rs1, rd))
  | .clzw => .Make_instruction_C (.CLZW (rs1, rd))
  | .ctz => .Make_instruction_C (.CTZ (rs1, rd))
  | .ctzw => .Make_instruction_C (.CTZW (rs1, rd))
  | .cpop => .Make_instruction_C (.CPOP (rs1, rd))
  | .cpopw => .Make_instruction_C (.CPOPW (rs1, rd))
  | .orcB => .Make_instruction_O (.ORCB (rs1, rd))
  | .rev8 => .Make_instruction_R (.REV8 (rs1, rd))
  | .brev8 => .Make_instruction_B (.BREV8 (rs1, rd))
  | .sextB => .Make_instruction_Z (.ZBB_EXTOP (rs1, rd, .SEXTB))
  | .sextH => .Make_instruction_Z (.ZBB_EXTOP (rs1, rd, .SEXTH))
  | .zextH => .Make_instruction_Z (.ZBB_EXTOP (rs1, rd, .ZEXTH))

/-- RISC-V's value of an operation on one register, on the value of `rs1`. -/
def sailUFun (op : UOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .clz => SailRV64.zbb_clz x
  | .clzw => SailRV64.zbb_clzw x
  | .ctz => SailRV64.zbb_ctz x
  | .ctzw => SailRV64.zbb_ctzw x
  | .cpop => SailRV64.zbb_cpop x
  | .cpopw => SailRV64.zbb_cpopw x
  | .orcB => SailRV64.zbb_orcb x
  | .rev8 => SailRV64.zbb_rev8 x
  | .brev8 => SailRV64.zbkb_brev8 x
  | .sextB => SailRV64.zbb_extop x .SEXTB
  | .sextH => SailRV64.zbb_extop x .SEXTH
  | .zextH => SailRV64.zbb_extop x .ZEXTH

/-- An operation on one register: RISC-V's value of it on `x rs1`, written to `x rd`. -/
lemma interpret_execute_sailU (op : UOp) (rs1 rd : BitVec 5) (s : RvState) :
    interpret fi pick (execute (sailUInst op (.Regidx rs1) (.Regidx rd))) s =
      .ok (.Retire_Success ()) (s.setX rd.toNat (sailUFun op (s.x rs1.toNat))) := by
  cases op <;> simp only [sailUInst, execute] <;>
    first
    | rw [zbb_clz_eq] | rw [zbb_clzw_eq] | rw [zbb_ctz_eq] | rw [zbb_ctzw_eq]
    | rw [zbb_cpop_eq] | rw [zbb_cpopw_eq] | rw [zbb_orcb_eq] | rw [zbb_rev8_eq]
    | rw [zbkb_brev8_eq] | rw [zbb_extop_eq]
  all_goals exact interpret_skeleton_unary _ _ _ s

/-! ## `lui` and `auipc` -/

/-- Reading the pc returns it. -/
lemma interpret_get_arch_pc (s : RvState) :
    interpret fi pick (get_arch_pc ()) s = .ok (s.regs .PC) s := rfl

/-- `lui` and `auipc`: RISC-V's value of them, from the immediate and the pc, written to
`x rd`. -/
lemma interpret_execute_utype (imm : BitVec 20) (rd : BitVec 5) (op : uop) (s : RvState) :
    interpret fi pick (execute (.Make_instruction_U (.UTYPE (imm, .Regidx rd, op)))) s =
      .ok (.Retire_Success ()) (s.setX rd.toNat (SailRV64.utype imm (s.regs .PC) op)) := by
  show interpret fi pick (execute_Make_instruction_U (.UTYPE (imm, .Regidx rd, op))) s = _
  cases op
  · rw [utype_lui_eq]
    unfold skeleton_utype_lui
    sail_step interpret_wX_bits rd _ s
    rfl
  · rw [utype_auipc_eq]
    unfold skeleton_utype_auipc
    sail_step interpret_get_arch_pc s
    sail_step interpret_wX_bits rd _ s
    rfl

/-! ## The Fences -/

/-- The model's instruction for a fence, on the word `w`: `fence.i` with `funct3` 1, `fence.tso`
on its one word, and `fence` on the fields of the others. -/
def sailFenceInst (w : BitVec 32) : instruction :=
  if w.extractLsb 14 12 = 1#3 then
    .Make_instruction_F (.FENCEI (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
      .Regidx (w.extractLsb 11 7)))
  else if w = 0x8330000F#32 then .Make_instruction_F (.FENCE_TSO ())
  else .Make_instruction_F (.FENCE (w.extractLsb 31 28, w.extractLsb 27 24, w.extractLsb 23 20,
    .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7)))

/-- In machine mode, fences do not order device accesses as memory ones (FIOM is off). -/
lemma interpret_is_fiom_active (s : RvState) (hpriv : s.regs .cur_privilege = .Machine) :
    interpret fi pick (is_fiom_active ()) s = .ok false s := by
  unfold is_fiom_active
  sail_rfl
  rw [hpriv]
  rfl

/-- A fence, in machine mode, changes nothing: ZisK runs one hart, which sees its own accesses in
order. -/
lemma interpret_execute_fence (w : BitVec 32) (s : RvState)
    (hpriv : s.regs .cur_privilege = .Machine) :
    interpret fi pick (execute (sailFenceInst w)) s = .ok (.Retire_Success ()) s := by
  unfold sailFenceInst
  split_ifs
  · rfl
  · rfl
  · simp only [execute]
    unfold execute_Make_instruction_F generate_event event_callback
    sail_step interpret_is_fiom_active s hpriv
    -- the barriers, which the machine ignores
    refine (interpret_bind_of_ok _ _ _ () (by split <;> rfl)).trans ?_
    rfl

end Zisk.RiscV
