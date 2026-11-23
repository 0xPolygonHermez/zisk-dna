import Mathlib.Tactic.IntervalCases
import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# A bus shared by several operations

One AIR that relies on some messages of a bus and proves others.

```
airtemplate TagTable(const int N = 1) {
    col witness mul;
    lookup_proves(TAG_ID, [ADD2], mul);
}

airtemplate Inc(const int N = 1) {
    col witness x, mul;
    lookup_proves(OP_ID, [INC, x, x + 1], mul);
}

airtemplate Add2(const int N = 1) {
    col witness op, x, y, z, mul;
    lookup_assumes(TAG_ID, [op]);
    lookup_assumes(OP_ID, [INC, x, y]);
    lookup_assumes(OP_ID, [INC, y, z]);
    lookup_proves(OP_ID, [op, x, z], mul);
}
```

A message `[op, x, y]` on the operation bus means `y = x + 1` if `op = INC`, and `y = x + 2` if
`op = ADD2`. `Inc` proves increments. `Add2` proves additions of 2 as two increments it assumes,
and its op code is a column that the tag table, a one-row lookup table, fixes to `ADD2`.

`Add2` relies on the operation bus and adds requirements to it, which the per-bus order forbids
(see `Examples.Liar`). But it relies on the `INC` messages only, and its requirements are on the
`ADD2` messages only, so it narrows both sides (`guaranteeMsgs`, `requirementMsgs`): the order is
per message, and `Inc` comes first.

Saying that `Add2` adds requirements to the `ADD2` messages only needs a proof:
`requirementMsgs_complete`. The constraints alone do not give it, since `op` is free; the lookup
into the tag table does. The tag bus is *grounded*: its only provider, the table, relies on
nothing, so its guarantees hold before any ordering argument.

A global term pulls `[ADD2, in, out]`, so an accepted proof shows `out = in + 2`
(`sharedBus_correct`).
-/

namespace Examples.SharedBus

open PilLean

open PilLean.Std

/-- The operation bus. -/
def OP_BUS_ID : ℕ := 1

/-- The tag bus, between `Add2` and its table. -/
def TAG_BUS_ID : ℕ := 2

/-- The public input. -/
def IN : ℕ := 0

/-- The public output. -/
def OUT : ℕ := 1

variable {F : Type} [Field F]

/-- The two op codes differ in every field. -/
theorem one_ne_two' : (1 : F) ≠ 2 := fun h =>
  one_ne_zero (add_left_cancel (a := (1 : F)) (by rw [one_add_one_eq_two, add_zero, h]))

/-! ## Channels -/

/-- Messages `[op, x, y]`: `y = x + 1` for the op code `INC = 1`, `y = x + 2` for `ADD2 = 2`. -/
def opChannel : Channel F where
  name := "operation"
  arity := 3
  Predicate _ v := (v[0] = 1 → v[2] = v[1] + 1) ∧ (v[0] = 2 → v[2] = v[1] + 2)

/-- Messages `[op]` with `op = ADD2`. -/
def tagChannel : Channel F where
  name := "tag"
  arity := 1
  Predicate _ v := v[0] = 2

/-- Buses this system does not use. -/
def unused : Channel F where
  name := "unused"
  arity := 0
  Predicate _ _ := True

/-- The meaning of every bus. -/
def channels : Channels F := fun bus =>
  if bus = OP_BUS_ID then opChannel.toRaw
  else if bus = TAG_BUS_ID then tagChannel.toRaw
  else unused.toRaw

@[simp] theorem channels_op : channels (F := F) OP_BUS_ID = opChannel.toRaw := by
  simp [channels]

@[simp] theorem channels_tag : channels (F := F) TAG_BUS_ID = tagChannel.toRaw := by
  simp [channels, OP_BUS_ID, TAG_BUS_ID]

/-! ## The tag table -/

/-- `lookup_proves(TAG_ID, [ADD2], mul)` -/
def tagPush : BusTerm := lookupProves TAG_BUS_ID [2] (.witness 0 0)

def tagTableAir : Air where
  name := "TagTable"
  N := 1
  witness := ["mul"]
  busTerms := [tagPush]

/-- The table pushes `ADD2`, whatever its multiplicity. -/
theorem tagTableAir_soundness :
    tagTableAir.Soundness (channels (F := F)) [] fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ _ i _ x hx
    simp [Air.rowInteractions, Air.rowTerms, tagTableAir, tagPush] at hx
    subst hx
    exact BusTerm.proves_requirements channels_tag rfl rfl fun _ => by simp [tagChannel]
  · intro _ inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, tagTableAir, tagPush] at hx
  · intros
    trivial

variable [DecidableEq F]

/-- The tag table relies on nothing. -/
def tagTableFormal : FormalAir F channels where
  air := tagTableAir
  guaranteeBuses := []
  soundness := tagTableAir_soundness

/-! ## Inc -/

/-- `lookup_proves(OP_ID, [INC, x, x + 1], mul)` -/
def incPush : BusTerm := lookupProves OP_BUS_ID [1, .witness 0 0, .witness 0 0 + 1] (.witness 1 0)

def incAir : Air where
  name := "Inc"
  N := 1
  witness := ["x", "mul"]
  busTerms := [incPush]

omit [DecidableEq F] in
/-- `Inc` pushes `[INC, x, x + 1]`, an increment, whatever its multiplicity. -/
theorem incAir_soundness : incAir.Soundness (channels (F := F)) [] fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ _ i _ x hx
    simp [Air.rowInteractions, Air.rowTerms, incAir, incPush] at hx
    subst hx
    -- an increment, which no other op code constrains
    exact BusTerm.proves_requirements channels_op rfl rfl fun _ => by simp [opChannel]
  · intro _ inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, incAir, incPush] at hx
  · intros
    trivial

/-- `Inc` relies on nothing. -/
def incFormal : FormalAir F channels where
  air := incAir
  guaranteeBuses := []
  soundness := incAir_soundness

/-! ## Add2 -/

namespace Add2

/-- Column `op`. -/
def op : Expr := .witness 0 0
/-- Column `x`. -/
def x : Expr := .witness 1 0
/-- Column `y`. -/
def y : Expr := .witness 2 0
/-- Column `z`. -/
def z : Expr := .witness 3 0
/-- Column `mul`. -/
def mul : Expr := .witness 4 0

/-- `lookup_assumes(TAG_ID, [op])` -/
def tagPull : BusTerm := lookupAssumes TAG_BUS_ID [op]
/-- `lookup_assumes(OP_ID, [INC, x, y])` -/
def incXY : BusTerm := lookupAssumes OP_BUS_ID [1, x, y]
/-- `lookup_assumes(OP_ID, [INC, y, z])` -/
def incYZ : BusTerm := lookupAssumes OP_BUS_ID [1, y, z]
/-- `lookup_proves(OP_ID, [op, x, z], mul)` -/
def push : BusTerm := lookupProves OP_BUS_ID [op, x, z] mul

end Add2

open Add2 in
def add2Air : Air where
  name := "Add2"
  N := 1
  witness := ["op", "x", "y", "z", "mul"]
  busTerms := [tagPull, incXY, incYZ, push]

/-- The messages of the operation bus that `Add2` relies on: the increments. -/
def incMsgs (bus : ℕ) (msg : Array F) : Prop := bus = OP_BUS_ID → msg[0]? = some 1

/-- The messages of the operation bus that `Add2` adds requirements to: the additions of 2. -/
def add2Msgs (_ : ℕ) (msg : Array F) : Prop := msg[0]? = some 2

omit [DecidableEq F] in
open Add2 in
/-- `Add2` pushes additions of 2. By the table, its op code is `ADD2`; by the two increments it
assumes, `z = y + 1 = x + 2`. It relies on the tag bus, and on the increments of the operation
bus. -/
theorem add2Air_soundness :
    add2Air.Soundness (channels (F := F)) [TAG_BUS_ID, OP_BUS_ID] (fun _ _ => True) incMsgs := by
  apply Air.soundness_of_rows
  · intro _ inst _ hg i hi m hm
    have hi0 : i = 0 := by simpa [add2Air] using hi
    -- the guarantees of the tag and of the two increments
    have gt := BusTerm.assumes_guarantees channels_tag rfl (by simp [tagPull]) rfl
      (Air.guarantees_of_rowTerm_msg hg (t := tagPull) (by simp [Air.rowTerms, add2Air, tagPull])
        (by simp [tagPull]) hi (by simp [incMsgs, tagPull, TAG_BUS_ID, OP_BUS_ID]))
    have g1 := BusTerm.assumes_guarantees channels_op rfl (by simp [incXY]) rfl
      (Air.guarantees_of_rowTerm_msg hg (t := incXY) (by simp [Air.rowTerms, add2Air, incXY])
        (by simp [incXY]) hi (by simp [incMsgs, incXY, BusTerm.eval]))
    have g2 := BusTerm.assumes_guarantees channels_op rfl (by simp [incYZ]) rfl
      (Air.guarantees_of_rowTerm_msg hg (t := incYZ) (by simp [Air.rowTerms, add2Air, incYZ])
        (by simp [incYZ]) hi (by simp [incMsgs, incYZ, BusTerm.eval]))
    simp [tagChannel, opChannel, tagPull, incXY, incYZ, op, x, y, z, add2Air] at gt g1 g2
    simp [Air.rowInteractions, Air.rowTerms, add2Air, tagPull, incXY, incYZ, push] at hm
    rcases hm with rfl | rfl | rfl | rfl
    -- the pulls add no requirement
    · exact BusTerm.assumes_requirements channels_tag rfl (by simp)
    · exact BusTerm.assumes_requirements channels_op rfl (by simp)
    · exact BusTerm.assumes_requirements channels_op rfl (by simp)
    -- the push: an addition of 2, not an increment
    · refine BusTerm.proves_requirements channels_op rfl rfl fun _ => ?_
      simp only [opChannel, BusTerm.msgOn_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ]
      simp only [op, x, z, Expr.eval_witness, Air.env_witness, Air.env_N, gt, g2.1, g1.1]
      exact ⟨fun h => absurd h.symm one_ne_two', fun _ => by ring⟩
  · intro _ inst _ _ m hm
    simp [Air.instanceInteractions, Air.instanceTerms, add2Air, tagPull, incXY, incYZ, push] at hm
  · intros
    trivial

open Add2 in
/-- `Add2` relies on the tag bus and on the increments, and adds requirements to the additions of
2 only: by the table, it pushes no other message. -/
def add2Formal : FormalAir F channels where
  air := add2Air
  guaranteeBuses := [TAG_BUS_ID, OP_BUS_ID]
  guaranteeMsgs := incMsgs
  soundness := add2Air_soundness
  requirementBuses := [OP_BUS_ID]
  -- the tag pull adds no requirement
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ _ inst _ r _
    simp only [add2Air, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [incXY, incYZ, push, OP_BUS_ID] at hQ
    exact BusTerm.assumes_requirements channels_tag rfl (by simp [tagPull]))
  requirementMsgs := add2Msgs
  groundBuses := [TAG_BUS_ID]
  requirementMsgs_complete := by
    intro _ inst _ hg m hm _ hmsg
    obtain ⟨t, ht, ⟨-, r, hr, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hm
    · simp only [add2Air, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      -- the pulls add no requirement
      · exact BusTerm.assumes_requirements channels_tag rfl (by simp [tagPull])
      · exact BusTerm.assumes_requirements channels_op rfl (by simp [incXY])
      · exact BusTerm.assumes_requirements channels_op rfl (by simp [incYZ])
      -- the push has op code `ADD2`, by the table
      · have gt := BusTerm.assumes_guarantees channels_tag rfl (by simp [tagPull]) rfl
          (Air.guarantees_of_rowTerm hg (t := tagPull) (by simp [Air.rowTerms, add2Air, tagPull])
            (by simp [tagPull]) hr)
        simp [tagChannel, tagPull] at gt
        exact absurd (by simp [add2Msgs, push, BusTerm.eval, gt]) hmsg
    · simp [add2Air, tagPull, incXY, incYZ, push] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp at hs

/-! ## The system -/

/-- The pull of `[ADD2, in, out]`, from the public inputs. -/
def check : BusTerm :=
  { kind := .assumes, busId := OP_BUS_ID, msg := [2, .pub IN, .pub OUT] }

/-- Providers first: the tag table, then `Inc`, then `Add2`. -/
def sharedBusSystem : FormalSystem F where
  channels := channels
  airs := [tagTableFormal, incFormal, add2Formal]
  arity := by
    simp [Air.RespectsArity, tagTableFormal, tagTableAir, tagPush, incFormal, incAir, incPush,
      add2Formal, add2Air, Add2.tagPull, Add2.incXY, Add2.incYZ, Add2.push, Channel.toRaw,
      opChannel, tagChannel]
  normal bus := by
    unfold channels
    split_ifs <;> exact inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [check]
  globalArity := by
    simp [check, Channel.toRaw, opChannel]
  globalRequirements := by
    -- the global term is a pull
    intro publics t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact BusTerm.assumes_requirements channels_op rfl (by simp [check])

/-- The system is ordered. Only `Add2` relies on anything: on the tag bus, which only the table
before it adds requirements to, and on the increments, which `Inc` before it may add
requirements to, and `Add2` itself does not. The tag bus it narrows its requirements with is
grounded. -/
theorem sharedBusSystem_ordered : (sharedBusSystem (F := F)).Ordered := by
  have h12 : (1 : F) ≠ 2 := one_ne_two'
  have hbus : OP_BUS_ID ≠ TAG_BUS_ID := by decide
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req msg h_msg h_req_msg
    have hi : i < 3 := by simpa [FormalSystem.system, sharedBusSystem] using hi
    have hj : j < 3 := by simpa [FormalSystem.system, sharedBusSystem] using hj
    interval_cases i <;>
      simp [FormalSystem.formal, sharedBusSystem, tagTableFormal, incFormal] at h_relied
    -- `Add2` relies on the tag bus and the increments; on the increments, it adds no requirement
    interval_cases j
    · exact Fin.mk_lt_mk.2 (by omega)
    · exact Fin.mk_lt_mk.2 (by omega)
    · simp only [FormalSystem.formal, sharedBusSystem, add2Formal, List.getElem_cons_succ,
        List.getElem_cons_zero, List.mem_singleton] at h_req h_msg h_req_msg
      subst h_req
      simp only [incMsgs, add2Msgs, forall_const] at h_msg h_req_msg
      rw [h_msg] at h_req_msg
      exact absurd (Option.some.inj h_req_msg) h12
  · -- the tag bus: the table relies on nothing, and the others add no requirement to it
    rintro ⟨k, hk⟩ bus h_ground ⟨k', hk'⟩ h_req
    have hk : k < 3 := by simpa [FormalSystem.system, sharedBusSystem] using hk
    have hk' : k' < 3 := by simpa [FormalSystem.system, sharedBusSystem] using hk'
    interval_cases k <;>
      simp [FormalSystem.formal, sharedBusSystem, tagTableFormal, incFormal, add2Formal]
        at h_ground
    subst h_ground
    interval_cases k' <;>
      simp_all [FormalSystem.formal, sharedBusSystem, tagTableFormal, incFormal, add2Formal,
        Air.buses, incAir, incPush, eq_comm]

/-- The system adds 2: if the verifier accepts, the public output is the public input plus 2.
The global pull of `[ADD2, in, out]` gets its guarantee from a push of `Add2`, the only AIR that
can push an addition of 2. -/
theorem sharedBus_correct (publics : ℕ → F) (w : (sharedBusSystem (F := F)).system.Witness F)
    (accepts : (sharedBusSystem (F := F)).system.Accepts publics w) :
    publics OUT = publics IN + 2 := by
  have g := ((sharedBusSystem (F := F)).soundness sharedBusSystem_ordered publics w accepts).1
    (check.eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨check, by simp [FormalSystem.system, sharedBusSystem], rfl⟩)))
  change Interaction.Guarantees (channels OP_BUS_ID) _ _ at g
  rw [channels_op] at g
  -- the pull's guarantee is the predicate on `[ADD2, in, out]`
  have := g (by simp [Interaction.SameSize, BusTerm.eval, check, Channel.toRaw, opChannel])
    (by simp [BusTerm.eval, BusKind.sign, check])
  simp [Channel.toRaw, opChannel, BusTerm.eval, check, Interaction.msgVector] at this
  exact this.2

end Examples.SharedBus
