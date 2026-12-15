import Zisk.RiscV.Machine

/-!
# Running the Model

How `interpret` runs a program of the model: a `pure` returns its value, a bind runs its parts in
order, and a register is read and written in the state.

A proof about a program of the model steps through it from its head: `sail_rfl` runs the next part
when it computes, and `sail_step h` when `h` says what it returns. `sailE_rfl` and `sailE_step` do
the same in a program with early returns.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-- A `pure` returns its value. -/
lemma interpret_pure {α : Type} (a : α) : interpret fi pick (pure a : SailM α) = pure a := rfl

/-- A bind runs its first part, then the second on its result. -/
lemma interpret_bind {α β : Type} (x : SailM α) (f : α → SailM β) :
    interpret fi pick (x >>= f) = interpret fi pick x >>= fun a => interpret fi pick (f a) := by
  induction x with
  | pure a => simp [interpret, FreeM.liftM]; rfl
  | impure eff cont ih =>
    show FreeM.liftM _ (FreeM.bind (FreeM.impure eff cont) f) = _
    simp only [FreeM.bind, interpret, FreeM.liftM] at ih ⊢
    simp only [bind_assoc]
    congr 1
    funext r
    exact ih r

/-- Binds of the model's programs are associative. -/
lemma freeM_bind_assoc {Eff : Type} [Effect Eff] {α β γ : Type} (x : FreeM Eff α)
    (g : α → FreeM Eff β) (f : β → FreeM Eff γ) : (x >>= g) >>= f = x >>= fun a => g a >>= f := by
  induction x with
  | pure a => rfl
  | impure e c ih =>
    show FreeM.impure e _ = FreeM.impure e _
    congr 1
    funext v
    exact ih v

/-- A bind whose first part returns `a` in the state `s'` is its second part on `a`, from `s'`. -/
lemma interpret_bind_ok {α β : Type} (x : SailM α) (f : α → SailM β) (s s' : RvState) (a : α)
    (h : interpret fi pick x s = .ok a s') :
    interpret fi pick (x >>= f) s = interpret fi pick (f a) s' := by
  rw [interpret_bind]
  show EStateM.bind _ _ s = _
  simp only [EStateM.bind, h]

/-- A bind whose first part returns `a` and leaves the state as it was is its second part on `a`. -/
lemma interpret_bind_of_ok {α β : Type} (x : SailM α) (f : α → SailM β) (s : RvState) (a : α)
    (h : interpret fi pick x s = .ok a s) :
    interpret fi pick (x >>= f) s = interpret fi pick (f a) s :=
  interpret_bind_ok x f s s a h

/-! ## Registers -/

/-- `s` with the register `r` set to `v`. -/
def RvState.set (s : RvState) (r : Register) (v : RegisterType r) : RvState :=
  { s with regs := Function.update s.regs r v }

/-- Setting a register leaves the others as they were. -/
lemma RvState.set_regs_ne (s : RvState) (r r' : Register) (v : RegisterType r) (h : r' ≠ r) :
    (s.set r v).regs r' = s.regs r' := Function.update_of_ne h _ _

/-- Setting a register twice is setting it to the second value. -/
lemma RvState.set_set (s : RvState) (r : Register) (v w : RegisterType r) :
    (s.set r v).set r w = s.set r w := by
  simp [RvState.set, Function.update_idem]

/-- Setting a register to the value it holds changes nothing. -/
lemma RvState.set_self (s : RvState) (r : Register) (v : RegisterType r) (h : s.regs r = v) :
    s.set r v = s := by
  subst h
  simp [RvState.set, Function.update_eq_self]

/-- Reading a register returns its value. -/
lemma interpret_readReg (r : Register) (s : RvState) :
    interpret fi pick (readReg r) s = .ok (s.regs r) s := rfl

/-- Writing a register sets it. -/
lemma interpret_writeReg (r : Register) (v : RegisterType r) (s : RvState) :
    interpret fi pick (writeReg r v) s = .ok () (s.set r v) := rfl

/-! ## Programs with an Early Return

Much of the model is written with early returns (`SailME`): a program that may end at once with
its result (`SailME.throw`), run with `SailME.run`. Its parts are the model's programs, lifted. -/

/-- Running a program with early returns whose first part is the lifted `x` runs `x`, then the
rest. -/
lemma run_lift_bind {α ε : Type} (x : SailM α) (f : α → SailME ε ε) :
    SailME.run ((monadLift x : SailME ε α) >>= f) = x >>= fun a => SailME.run (f a) := by
  induction x with
  | pure a => rfl
  | impure eff cont ih =>
    show FreeM.impure eff (fun v => SailME.run ((monadLift (cont v) : SailME ε α) >>= f)) =
      FreeM.impure eff _
    congr 1
    funext v
    exact ih v

/-- Running a program with early returns that is the lifted `x`, and no more, runs `x`. -/
lemma run_lift {ε : Type} (x : SailM ε) : SailME.run (monadLift x : SailME ε ε) = x := by
  induction x with
  | pure a => rfl
  | impure eff cont ih =>
    show FreeM.impure eff (fun v => SailME.run (monadLift (cont v) : SailME ε ε)) = _
    congr 1
    funext v
    exact ih v

/-- A program with early returns whose first part `x` returns `a` in the state `s'` is the rest on
`a`, from `s'`. -/
lemma interpret_run_bind_ok {α ε : Type} (x : SailM α) (f : α → SailME ε ε) (s s' : RvState)
    (a : α) (h : interpret fi pick x s = .ok a s') :
    interpret fi pick (SailME.run ((monadLift x : SailME ε α) >>= f)) s =
      interpret fi pick (SailME.run (f a)) s' := by
  rw [run_lift_bind]; exact interpret_bind_ok _ _ _ _ _ h

/-- The same, with the first part nested in a bind of its own. -/
lemma interpret_run_bind_bind_ok {α β ε : Type} (x : SailM α) (g : α → SailME ε β)
    (f : β → SailME ε ε) (s s' : RvState) (a : α) (h : interpret fi pick x s = .ok a s') :
    interpret fi pick (SailME.run (((monadLift x : SailME ε α) >>= g) >>= f)) s =
      interpret fi pick (SailME.run (g a >>= f)) s' := by
  rw [freeM_bind_assoc]; exact interpret_run_bind_ok _ _ _ _ _ h

/-- A `pure` first part hands its value to the rest. -/
lemma sailE_pure_bind {α β ε : Type} (a : α) (f : α → SailME ε β) :
    (pure a : SailME ε α) >>= f = f a := rfl

/-! ## Programs that Contain the Decoder or an Instruction

The kernel, checking a proof, may compare two forms of the same program by running them; if the
program contains the decoder or `execute`, that never ends. The lemmas below state a bind in the
`do` notation the model is written in, so that a proof built from them matches the model's term as
it is, and the kernel has nothing to run. Use them, not `simp`, on such a program. -/

/-- `interpret_run_bind_ok`, in the model's `do` notation. -/
lemma interpret_run_do_ok {α ε : Type} (x : SailM α) (f : α → SailME ε ε) (s s' : RvState)
    (a : α) (h : interpret fi pick x s = .ok a s') :
    interpret fi pick (SailME.run (do let b ← x; f b)) s =
      interpret fi pick (SailME.run (f a)) s' :=
  interpret_run_bind_ok x f s s' a h

/-- A first part of a program with early returns that is `pure a` hands `a` to the rest. -/
lemma interpret_runE_do_eq {α ε : Type} (m : SailME ε α) (f : α → SailME ε ε) (s : RvState)
    (a : α) (h : m = pure a) :
    interpret fi pick (SailME.run (do let b ← m; f b)) s =
      interpret fi pick (SailME.run (f a)) s := by
  subst h; rfl

/-- A conditional whose condition fails is its `else` branch. -/
lemma interpret_runE_ite_neg {ε : Type} {c : Prop} [Decidable c] (A B : SailME ε ε)
    (s : RvState) (h : ¬ c) :
    interpret fi pick (SailME.run (if c then A else B)) s = interpret fi pick (SailME.run B) s := by
  rw [ite_eq_right h]

/-! ## Stepping Through a Program -/

/-- Runs the first part of the bind at the head of the goal, with `h` what it returns. -/
macro "sail_step " h:term : tactic =>
  `(tactic| (refine (interpret_bind_ok _ _ _ _ _ $h).trans ?_))

/-- Runs the first part of the bind at the head of the goal, when it computes: a register read or
written, a `pure`. -/
macro "sail_rfl" : tactic =>
  `(tactic| (refine (interpret_bind_ok _ _ _ _ _ rfl).trans ?_))

/-- `sail_step`, in a program with early returns. -/
macro "sailE_step " h:term : tactic =>
  `(tactic| (refine (interpret_run_bind_ok _ _ _ _ _ $h).trans ?_))

/-- `sail_rfl`, in a program with early returns. -/
macro "sailE_rfl" : tactic =>
  `(tactic| (refine (interpret_run_bind_ok _ _ _ _ _ rfl).trans ?_))

/-- `sailE_step`, when the first part is nested in a bind of its own. -/
macro "sailE_step' " h:term : tactic =>
  `(tactic| (refine (interpret_run_bind_bind_ok _ _ _ _ _ _ $h).trans ?_))

/-- `sailE_rfl`, when the first part is nested in a bind of its own. -/
macro "sailE_rfl'" : tactic =>
  `(tactic| (refine (interpret_run_bind_bind_ok _ _ _ _ _ _ rfl).trans ?_))

end Zisk.RiscV
