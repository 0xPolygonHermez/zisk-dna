import Zisk.Correct
import Zisk.Programs.Run
import Zisk.RiscV.Correct

/-!
# The Trust Base

ZisK's final theorem, and what it gives for a concrete program, depend only on Lean's standard
axioms. Each check below fails the build if a theorem starts to depend on anything else: a `sorry`
shows up as `sorryAx`, and a new axiom by its name.

`ziskSystem_run` uses every theorem of the proof that leads to it, so its check covers them too.

The end-to-end theorem for RISC-V, `riscv_run`, depends on two more kinds of axioms, which
`#trust_base` reports

* **The functions sail-riscv's model leaves undefined**: the floating-point operations, the
  reservations of `lr`/`sc`, the platform's terminal and random bits, declared as axioms in
  `LeanRV64D/RiscvExtras.lean`. Each is a function, none a proposition: the theorem holds whatever
  they compute, and they cannot make the logic inconsistent.
* **`bv_decide`'s native computations**: `bv_decide` checks its certificate by running compiled code,
  which Lean trusts as an axiom per call. They are many, and named after the proof they are in, so
  they are reported together.

Any other axiom, `sorryAx` included, is still reported by its name.
-/

open Lean Elab Command Meta in
/-- `#trust_base n` reports the axioms `n` depends on, as `#print axioms` does, but for the
functions sail-riscv's model leaves undefined, which it counts, and `bv_decide`'s native
computations, which it reports as one. -/
elab "#trust_base " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms n
  let env ← getEnv
  let mut others : Array Name := #[]
  let mut model : Nat := 0
  let mut native := false
  for a in axs do
    let inExtras := (env.getModuleIdxFor? a).map (fun i => env.header.moduleNames[i.toNat]!) ==
      some `LeanRV64D.RiscvExtras
    let isPropAx ← liftTermElabM do
      match env.find? a with
      | some ci => isProp ci.type
      | none => pure true
    if (a.toString.splitOn "._native.bv_decide.").length > 1 then native := true
    else if inExtras && !isPropAx then model := model + 1
    else others := others.push a
  let nativeMsg := if native then "and on bv_decide's native computations"
    else "and on no native computation"
  logInfo s!"'{n}' depends on axioms: {others.toList}; on {model} functions sail-riscv's model \
    leaves undefined; {nativeMsg}"

/-- info: 'Zisk.ziskSystem_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.ziskSystem_run

/-- info: 'Zisk.outputs_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.outputs_of_run

/-- info: 'Zisk.ziskSystem_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.ziskSystem_system

/--
info: 'Zisk.RiscV.riscv_run' depends on axioms: [propext, Classical.choice, Quot.sound]; on 73 functions sail-riscv's model leaves undefined; and on bv_decide's native computations
-/
#guard_msgs in #trust_base Zisk.RiscV.riscv_run

/-- info: 'Zisk.RiscV.exists_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.RiscV.exists_translation
