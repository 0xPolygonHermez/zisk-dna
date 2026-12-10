import Zisk.RiscV.Sail.Step
import Zisk.RiscV.Decode
import RISCV.SailToRV64
import Mathlib.Tactic.IntervalCases

/-!
# The Model's Instructions

What Sail's RISC-V `execute` does on the machine, instruction by instruction, through riscv-lean
(`RISCV`), which states each of them as a short program: a register operation reads its two
source registers and writes its destination (`skeleton_binary`), with riscv-lean's value of the
operation (`SailRV64.rtype`).

The general registers are `x1` to `x31` of the model; `x0` reads as 0 and ignores writes
(`RvState.x`, `RvState.setX`).
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The General Registers -/

/-- The general register `x i` of the machine, for `i` from 1 to 31; 0 otherwise. -/
def RvState.x (s : RvState) : ℕ → BitVec 64
  | 1 => s.regs .x1 | 2 => s.regs .x2 | 3 => s.regs .x3 | 4 => s.regs .x4 | 5 => s.regs .x5
  | 6 => s.regs .x6 | 7 => s.regs .x7 | 8 => s.regs .x8 | 9 => s.regs .x9 | 10 => s.regs .x10
  | 11 => s.regs .x11 | 12 => s.regs .x12 | 13 => s.regs .x13 | 14 => s.regs .x14
  | 15 => s.regs .x15 | 16 => s.regs .x16 | 17 => s.regs .x17 | 18 => s.regs .x18
  | 19 => s.regs .x19 | 20 => s.regs .x20 | 21 => s.regs .x21 | 22 => s.regs .x22
  | 23 => s.regs .x23 | 24 => s.regs .x24 | 25 => s.regs .x25 | 26 => s.regs .x26
  | 27 => s.regs .x27 | 28 => s.regs .x28 | 29 => s.regs .x29 | 30 => s.regs .x30
  | 31 => s.regs .x31 | _ => 0

/-- `s` with the general register `x i` set to `v`, for `i` from 1 to 31; `s` otherwise. -/
def RvState.setX (s : RvState) : ℕ → BitVec 64 → RvState
  | 1, v => s.set .x1 v | 2, v => s.set .x2 v | 3, v => s.set .x3 v | 4, v => s.set .x4 v
  | 5, v => s.set .x5 v | 6, v => s.set .x6 v | 7, v => s.set .x7 v | 8, v => s.set .x8 v
  | 9, v => s.set .x9 v | 10, v => s.set .x10 v | 11, v => s.set .x11 v | 12, v => s.set .x12 v
  | 13, v => s.set .x13 v | 14, v => s.set .x14 v | 15, v => s.set .x15 v
  | 16, v => s.set .x16 v | 17, v => s.set .x17 v | 18, v => s.set .x18 v
  | 19, v => s.set .x19 v | 20, v => s.set .x20 v | 21, v => s.set .x21 v
  | 22, v => s.set .x22 v | 23, v => s.set .x23 v | 24, v => s.set .x24 v
  | 25, v => s.set .x25 v | 26, v => s.set .x26 v | 27, v => s.set .x27 v
  | 28, v => s.set .x28 v | 29, v => s.set .x29 v | 30, v => s.set .x30 v
  | 31, v => s.set .x31 v | _, _ => s

/-- Whether `r` is one of the general registers `x1` to `x31`. -/
def IsXReg (r : Register) : Prop :=
  r ∈ [Register.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
    .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

instance (r : Register) : Decidable (IsXReg r) := by unfold IsXReg; infer_instance

/-- Setting a register other than a general one leaves the general ones as they were. -/
lemma RvState.x_set (s : RvState) (r : Register) (v : RegisterType r) (hr : ¬ IsXReg r) (j : ℕ) :
    (s.set r v).x j = s.x j := by
  unfold RvState.x
  split <;> first | rfl | exact s.set_regs_ne _ _ _ (by rintro rfl; exact hr (by decide))

/-- Setting a general register leaves the other registers as they were. -/
lemma RvState.setX_regs (s : RvState) (i : ℕ) (v : BitVec 64) (r : Register) (hr : ¬ IsXReg r) :
    (s.setX i v).regs r = s.regs r := by
  unfold RvState.setX
  split <;> first | rfl | exact s.set_regs_ne _ _ _ (by rintro rfl; exact hr (by decide))

/-- Setting a general register leaves memory as it was. -/
lemma RvState.setX_mem (s : RvState) (i : ℕ) (v : BitVec 64) : (s.setX i v).mem = s.mem := by
  unfold RvState.setX
  split <;> rfl

/-- Setting the general register `x i` sets it, and leaves the others as they were. -/
lemma RvState.x_setX (s : RvState) (i j : ℕ) (v : BitVec 64) (hi : 1 ≤ i ∧ i < 32)
    (hj : 1 ≤ j ∧ j < 32) : (s.setX i v).x j = if j = i then v else s.x j := by
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases i <;> interval_cases j <;> rfl

/-- Setting `x0` changes nothing. -/
lemma RvState.setX_zero (s : RvState) (v : BitVec 64) : s.setX 0 v = s := rfl

/-- Setting a general register keeps a state ready. -/
lemma RvState.Ready.setX {s : RvState} (h : s.Ready) (i : ℕ) (v : BitVec 64) :
    (s.setX i v).Ready := by
  constructor <;> rw [RvState.setX_regs _ _ _ _ (by decide)]
  exacts [h.priv, h.active, h.mip, h.mie, h.regions, h.htif, h.elp, h.triggers, h.misaM,
    h.misaB]

/-- Reading the register of a register field returns its value. -/
lemma interpret_rX_bits (i : BitVec 5) (s : RvState) :
    interpret fi pick (rX_bits (.Regidx i)) s = .ok (s.x i.toNat) s := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ BitVec.ofNat 5 n = i := ⟨i.toNat, i.isLt, by simp⟩
  interval_cases n <;> rfl

/-- Writing the register of a register field sets it. -/
lemma interpret_wX_bits (i : BitVec 5) (v : BitVec 64) (s : RvState) :
    interpret fi pick (wX_bits (.Regidx i) v) s = .ok () (s.setX i.toNat v) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ BitVec.ofNat 5 n = i := ⟨i.toNat, i.isLt, by simp⟩
  interval_cases n <;> rfl

/-! ## Register Operations -/

/-- riscv-lean's shape of a register operation, `f` on the values of `rs1` and `rs2`, written to
`rd`: it retires. -/
lemma interpret_skeleton_binary (rs2 rs1 rd : BitVec 5) (f : BitVec 64 → BitVec 64 → BitVec 64)
    (s : RvState) :
    interpret fi pick (skeleton_binary (.Regidx rs2) (.Regidx rs1) (.Regidx rd) f) s =
      .ok (.Retire_Success ()) (s.setX rd.toNat (f (s.x rs1.toNat) (s.x rs2.toNat))) := by
  unfold skeleton_binary
  sail_step interpret_rX_bits rs1 s
  sail_step interpret_rX_bits rs2 s
  sail_step interpret_wX_bits rd _ s
  rfl

/-- A base register operation `r` (`add`, `sub`, …): riscv-lean's value of it (`SailRV64.rtype`) on
`x rs1` and `x rs2`, written to `x rd`. -/
lemma interpret_execute_rtype (r : rop) (rs2 rs1 rd : BitVec 5) (s : RvState) :
    interpret fi pick
        (execute (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, r)))) s =
      .ok (.Retire_Success ())
        (s.setX rd.toNat (SailRV64.rtype r (s.x rs2.toNat) (s.x rs1.toNat))) := by
  show interpret fi pick
    (execute_Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, r))) s = _
  cases r <;>
  first
  | rw [rtype_add_eq] | rw [rtype_sub_eq] | rw [rtype_sll_eq] | rw [rtype_slt_eq]
  | rw [rtype_sltu_eq] | rw [rtype_xor_eq] | rw [rtype_srl_eq] | rw [rtype_sra_eq]
  | rw [rtype_or_eq] | rw [rtype_and_eq]
  all_goals exact interpret_skeleton_binary rs2 rs1 rd _ s

/-! ## The Register Operations of `OP` and `OP-32` -/

/-- The register operations of the opcode `OP` that the transpiler makes one ZisK step of: the base
ones, M's, and the 64-bit ones of Zba, Zbb, Zbs and Zbkb. -/
def opRegOps : List ROp :=
  [.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and,
    .mul, .mulh, .mulhsu, .mulhu, .div, .divu, .rem, .remu,
    .andn, .orn, .xnor, .min, .minu, .max, .maxu, .rol, .ror,
    .bclr, .bext, .binv, .bset, .sh1add, .sh2add, .sh3add, .pack, .packh]

/-- The register operations of the opcode `OP-32` that the transpiler makes one ZisK step of: the
32-bit ones of the base, M, Zbb and Zbkb. -/
def opRegWOps : List ROp :=
  [.addw, .subw, .sllw, .srlw, .sraw, .mulw, .divw, .divuw, .remw, .remuw, .rolw, .rorw, .packw]

/-- The register operations the transpiler makes one ZisK step of: those of `OP` and `OP-32`. -/
def regOps : List ROp := opRegOps ++ opRegWOps

/-- Our name for each of the model's base register operations. -/
def ofRop : rop → ROp
  | .ADD => .add | .SUB => .sub | .SLL => .sll | .SLT => .slt | .SLTU => .sltu
  | .XOR => .xor | .SRL => .srl | .SRA => .sra | .OR => .or | .AND => .and

/-- The model's instruction for a register operation of `OP` or `OP-32`, on `rs2`, `rs1` and
`rd`. -/
def sailRInst (op : ROp) (rs2 rs1 rd : regidx) : instruction :=
  match op with
  | .add => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .ADD))
  | .sub => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SUB))
  | .sll => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SLL))
  | .slt => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SLT))
  | .sltu => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SLTU))
  | .xor => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .XOR))
  | .srl => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SRL))
  | .sra => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .SRA))
  | .or => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .OR))
  | .and => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .AND))
  | .mul => .Make_instruction_M (.MUL (rs2, rs1, rd, ⟨.Low, .Signed, .Signed⟩))
  | .mulh => .Make_instruction_M (.MUL (rs2, rs1, rd, ⟨.High, .Signed, .Signed⟩))
  | .mulhsu => .Make_instruction_M (.MUL (rs2, rs1, rd, ⟨.High, .Signed, .Unsigned⟩))
  | .mulhu => .Make_instruction_M (.MUL (rs2, rs1, rd, ⟨.High, .Unsigned, .Unsigned⟩))
  | .div => .Make_instruction_D (.DIV (rs2, rs1, rd, false))
  | .divu => .Make_instruction_D (.DIV (rs2, rs1, rd, true))
  | .rem => .Make_instruction_R (.REM (rs2, rs1, rd, false))
  | .remu => .Make_instruction_R (.REM (rs2, rs1, rd, true))
  | .andn => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .ANDN))
  | .orn => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .ORN))
  | .xnor => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .XNOR))
  | .min => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .MIN))
  | .minu => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .MINU))
  | .max => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .MAX))
  | .maxu => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .MAXU))
  | .rol => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .ROL))
  | .ror => .Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, .ROR))
  | .bclr => .Make_instruction_Z (.ZBS_RTYPE (rs2, rs1, rd, .BCLR))
  | .bext => .Make_instruction_Z (.ZBS_RTYPE (rs2, rs1, rd, .BEXT))
  | .binv => .Make_instruction_Z (.ZBS_RTYPE (rs2, rs1, rd, .BINV))
  | .bset => .Make_instruction_Z (.ZBS_RTYPE (rs2, rs1, rd, .BSET))
  | .sh1add => .Make_instruction_Z (.ZBA_RTYPE (rs2, rs1, rd, 1#2))
  | .sh2add => .Make_instruction_Z (.ZBA_RTYPE (rs2, rs1, rd, 2#2))
  | .sh3add => .Make_instruction_Z (.ZBA_RTYPE (rs2, rs1, rd, 3#2))
  | .pack => .Make_instruction_Z (.ZBKB_RTYPE (rs2, rs1, rd, .PACK))
  | .packh => .Make_instruction_Z (.ZBKB_RTYPE (rs2, rs1, rd, .PACKH))
  | .addw => .Make_instruction_R (.RTYPEW (rs2, rs1, rd, .ADDW))
  | .subw => .Make_instruction_R (.RTYPEW (rs2, rs1, rd, .SUBW))
  | .sllw => .Make_instruction_R (.RTYPEW (rs2, rs1, rd, .SLLW))
  | .srlw => .Make_instruction_R (.RTYPEW (rs2, rs1, rd, .SRLW))
  | .sraw => .Make_instruction_R (.RTYPEW (rs2, rs1, rd, .SRAW))
  | .mulw => .Make_instruction_M (.MULW (rs2, rs1, rd))
  | .divw => .Make_instruction_D (.DIVW (rs2, rs1, rd, false))
  | .divuw => .Make_instruction_D (.DIVW (rs2, rs1, rd, true))
  | .remw => .Make_instruction_R (.REMW (rs2, rs1, rd, false))
  | .remuw => .Make_instruction_R (.REMW (rs2, rs1, rd, true))
  | .rolw => .Make_instruction_Z (.ZBB_RTYPEW (rs2, rs1, rd, .ROLW))
  | .rorw => .Make_instruction_Z (.ZBB_RTYPEW (rs2, rs1, rd, .RORW))
  | .packw => .Make_instruction_Z (.ZBKB_PACKW (rs2, rs1, rd))
  | _ => .Make_instruction_R (.RTYPE (rs2, rs1, rd, .ADD))

/-- riscv-lean's value of a register operation of `OP` or `OP-32`, on the values of `rs1` and
`rs2`. -/
def sailRFun (op : ROp) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .add => SailRV64.rtype .ADD y x | .sub => SailRV64.rtype .SUB y x
  | .sll => SailRV64.rtype .SLL y x | .slt => SailRV64.rtype .SLT y x
  | .sltu => SailRV64.rtype .SLTU y x | .xor => SailRV64.rtype .XOR y x
  | .srl => SailRV64.rtype .SRL y x | .sra => SailRV64.rtype .SRA y x
  | .or => SailRV64.rtype .OR y x | .and => SailRV64.rtype .AND y x
  | .mul => SailRV64.mul y x ⟨.Low, .Signed, .Signed⟩
  | .mulh => SailRV64.mul y x ⟨.High, .Signed, .Signed⟩
  | .mulhsu => SailRV64.mul y x ⟨.High, .Signed, .Unsigned⟩
  | .mulhu => SailRV64.mul y x ⟨.High, .Unsigned, .Unsigned⟩
  | .div => SailRV64.div y x false | .divu => SailRV64.div y x true
  | .rem => SailRV64.rem false y x | .remu => SailRV64.rem true y x
  | .andn => SailRV64.zbb_rtype y x .ANDN | .orn => SailRV64.zbb_rtype y x .ORN
  | .xnor => SailRV64.zbb_rtype y x .XNOR | .min => SailRV64.zbb_rtype y x .MIN
  | .minu => SailRV64.zbb_rtype y x .MINU | .max => SailRV64.zbb_rtype y x .MAX
  | .maxu => SailRV64.zbb_rtype y x .MAXU | .rol => SailRV64.zbb_rtype y x .ROL
  | .ror => SailRV64.zbb_rtype y x .ROR
  | .bclr => SailRV64.zbs_rtype y x .BCLR | .bext => SailRV64.zbs_rtype y x .BEXT
  | .binv => SailRV64.zbs_rtype y x .BINV | .bset => SailRV64.zbs_rtype y x .BSET
  | .sh1add => SailRV64.zba_rtype y x 1 | .sh2add => SailRV64.zba_rtype y x 2
  | .sh3add => SailRV64.zba_rtype y x 3
  | .pack => SailRV64.zbkb_rtype y x .PACK | .packh => SailRV64.zbkb_rtype y x .PACKH
  | .addw => SailRV64.rtypew .ADDW y x | .subw => SailRV64.rtypew .SUBW y x
  | .sllw => SailRV64.rtypew .SLLW y x | .srlw => SailRV64.rtypew .SRLW y x
  | .sraw => SailRV64.rtypew .SRAW y x | .mulw => SailRV64.mulw y x
  | .divw => SailRV64.divw y x false | .divuw => SailRV64.divw y x true
  | .remw => SailRV64.remw false y x | .remuw => SailRV64.remw true y x
  | .rolw => SailRV64.zbb_rtypew y x .ROLW | .rorw => SailRV64.zbb_rtypew y x .RORW
  | .packw => SailRV64.zbkb_packw y x
  | _ => 0

/-- A register operation of `OP` or `OP-32`: riscv-lean's value of it on `x rs1` and `x rs2`,
written to `x rd`. -/
lemma interpret_execute_sailR (op : ROp) (hop : op ∈ regOps) (rs2 rs1 rd : BitVec 5)
    (s : RvState) :
    interpret fi pick (execute (sailRInst op (.Regidx rs2) (.Regidx rs1) (.Regidx rd))) s =
      .ok (.Retire_Success ())
        (s.setX rd.toNat (sailRFun op (s.x rs1.toNat) (s.x rs2.toNat))) := by
  cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;>
    first
    | exact interpret_execute_rtype _ rs2 rs1 rd s
    | (simp only [sailRInst, execute]
       first
        | rw [mul_eq] | rw [div_eq] | rw [rem_signed_eq] | rw [rem_unsigned_eq]
        | rw [zbb_rtype_eq] | rw [zbs_rtype_eq] | rw [zba_rtype_eq] | rw [zbkb_rtype_eq]
        | rw [rtypew_add_eq] | rw [rtypew_sub_eq] | rw [rtypew_sllw_eq] | rw [rtypew_srlw_eq]
        | rw [rtypew_sraw_eq] | rw [mulw_eq] | rw [divw_eq] | rw [remw_signed_eq]
        | rw [remw_unsigned_eq] | rw [zbb_rtypew_eq] | rw [zbkb_packw_eq]
       exact interpret_skeleton_binary rs2 rs1 rd _ s)

end Zisk.RiscV
