import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# A Bus Shared by Several Operations

One AIR that relies on some messages of a bus and proves others.

```pil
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

`Add2` both pulls and pushes on the operation bus. That is fine because facts are ranked
(`rank`): the tag at the bottom, then the increments, then the additions of 2. `Add2` proves an
addition of 2 from increments, of lower rank, and the tag, lower still. Its `op` column is free,
so a row could push an increment instead; the tag's guarantee, of lower rank than any operation,
says `op = ADD2` and rules it out. `Add2`'s soundness is stated for any rank that orders the
messages this way (`add2Air_soundness`), and the system picks one (`sharedBusSystem`).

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
lemma one_ne_two' : (1 : F) ≠ 2 := fun h =>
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

@[simp] lemma channels_op : channels (F := F) OP_BUS_ID = opChannel.toRaw := by
  simp [channels]

@[simp] lemma channels_tag : channels (F := F) TAG_BUS_ID = tagChannel.toRaw := by
  simp [channels, OP_BUS_ID, TAG_BUS_ID]

/-! ## The Tag Table -/

/-- `lookup_proves(TAG_ID, [ADD2], mul)` -/
def tagPush : BusTerm := lookupProves TAG_BUS_ID [2] (.witness 0 0)

def tagTableAir : Air where
  name := "TagTable"
  N := 1
  witness := ["mul"]
  busTerms := [tagPush]

/-- The table pushes `ADD2`, whatever its multiplicity. -/
theorem tagTableAir_soundness (rank : Rank F) :
    tagTableAir.Soundness (channels (F := F)) rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i _ x hx _
    simp [Air.rowInteractions, Air.rowTerms, tagTableAir, tagPush] at hx
    subst hx
    exact BusTerm.proves_requirements channels_tag rfl rfl fun _ => by simp [tagChannel]
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, tagTableAir, tagPush] at hx
  · intros
    trivial

variable [DecidableEq F]

/-- The tag table: it needs nothing of the rank. -/
def tagTableFormal : FormalAir F channels where
  air := tagTableAir
  soundness rank _ := tagTableAir_soundness rank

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
theorem incAir_soundness (rank : Rank F) :
    incAir.Soundness (channels (F := F)) rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i _ x hx _
    simp [Air.rowInteractions, Air.rowTerms, incAir, incPush] at hx
    subst hx
    -- an increment, which no other op code constrains
    exact BusTerm.proves_requirements channels_op rfl rfl fun _ => by simp [opChannel]
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, incAir, incPush] at hx
  · intros
    trivial

/-- `Inc`: it needs nothing of the rank. -/
def incFormal : FormalAir F channels where
  air := incAir
  soundness rank _ := incAir_soundness rank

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

omit [DecidableEq F] in
/-- What `Add2` needs of the rank: the tag below every operation, and the increments below the
additions of 2. -/
def Add2Ranks (rank : Rank F) : Prop :=
  (∀ m m' : Array F, rank TAG_BUS_ID m < rank OP_BUS_ID m') ∧
    ∀ m m' : Array F, m[0]? = some 1 → m'[0]? = some 2 → rank OP_BUS_ID m < rank OP_BUS_ID m'

omit [DecidableEq F] in
open Add2 in
/-- `Add2` pushes additions of 2, for any rank that meets `Add2Ranks`. By the table, its op code is
`ADD2`; by the two increments it assumes, `z = y + 1 = x + 2`. -/
theorem add2Air_soundness (rank : Rank F) (h : Add2Ranks rank) :
    add2Air.Soundness (channels (F := F)) rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro publics inst _ i hi m hm hg
    simp [Air.rowInteractions, Air.rowTerms, add2Air, tagPull, incXY, incYZ, push] at hm
    rcases hm with rfl | rfl | rfl | rfl
    -- the pulls add no requirement
    · exact BusTerm.assumes_requirements channels_tag rfl (by simp)
    · exact BusTerm.assumes_requirements channels_op rfl (by simp)
    · exact BusTerm.assumes_requirements channels_op rfl (by simp)
    -- the push `[op, x, z]`: the tag, below it, says `op = ADD2`
    have gt := BusTerm.assumes_guarantees channels_tag rfl (by simp [tagPull]) rfl
      (Air.guarantees_of_rowTerm hg (t := tagPull) (by simp [Air.rowTerms, add2Air, tagPull]) hi
        (h.1 _ _))
    simp [tagChannel, tagPull, op] at gt
    -- so it is an addition of 2, and the increments are below it
    have h2 : (push.eval (add2Air.env publics inst) i).msg[0]? = some 2 := by
      simp [BusTerm.eval, push, op, gt]
    have g1 := BusTerm.assumes_guarantees channels_op rfl (by simp [incXY]) rfl
      (Air.guarantees_of_rowTerm hg (t := incXY) (by simp [Air.rowTerms, add2Air, incXY]) hi
        (h.2 _ _ (by simp [BusTerm.eval, incXY]) h2))
    have g2 := BusTerm.assumes_guarantees channels_op rfl (by simp [incYZ]) rfl
      (Air.guarantees_of_rowTerm hg (t := incYZ) (by simp [Air.rowTerms, add2Air, incYZ]) hi
        (h.2 _ _ (by simp [BusTerm.eval, incYZ]) h2))
    simp [opChannel, incXY, incYZ, x, y, z] at g1 g2
    refine BusTerm.proves_requirements channels_op rfl rfl fun _ => ?_
    simp [opChannel, op, x, z] at gt ⊢
    have hr : rowAt add2Air.N i 0 = i := rowAt_zero hi
    have hr' : rowAt 1 i 0 = i := rowAt_zero hi
    simp only [hr] at gt g1 g2
    simp only [hr']
    exact ⟨fun h => absurd (h.symm.trans gt) one_ne_two', fun _ => by rw [g2.1, g1.1]; ring⟩
  · intro _ inst _ m hm _
    simp [Air.instanceInteractions, Air.instanceTerms, add2Air, tagPull, incXY, incYZ, push] at hm
  · intros
    trivial

/-- `Add2`: it needs `Add2Ranks` of the rank. -/
def add2Formal : FormalAir F channels where
  air := add2Air
  ranks := Add2Ranks
  soundness := add2Air_soundness

/-! ## The System -/

/-- The pull of `[ADD2, in, out]`, from the public inputs. -/
def check : BusTerm :=
  { kind := .assumes, busId := OP_BUS_ID, msg := [2, .pub IN, .pub OUT] }

/-- The rank of a message: the tag at the bottom, then every operation but the additions of 2,
then the additions of 2. -/
def rank (bus : ℕ) (msg : Array F) : ℕ :=
  if bus = TAG_BUS_ID then 0 else if msg[0]? = some 2 then 2 else 1

/-- The rank meets what `Add2` needs: the tag has rank 0, an operation 1 or 2, an increment 1 and
an addition of 2 rank 2. -/
lemma add2Ranks_rank : Add2Ranks (rank (F := F)) := by
  refine ⟨fun _ m' => ?_, fun _ _ h1 h2 => ?_⟩
  · by_cases h : m'[0]? = some 2 <;> simp [rank, OP_BUS_ID, TAG_BUS_ID, h]
  · have : (1 : F) ≠ 2 := one_ne_two'
    simp_all [rank, OP_BUS_ID, TAG_BUS_ID]

/-- The system, with that rank. -/
def sharedBusSystem : FormalSystem F where
  channels := channels
  rank := rank
  airs := [tagTableFormal, incFormal, add2Formal]
  ranked := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · trivial
    · exact add2Ranks_rank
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

/-- The system adds 2: if the verifier accepts, the public output is the public input plus 2.
The global pull of `[ADD2, in, out]` gets its guarantee from a push of `Add2`, the only AIR that
can push an addition of 2. -/
theorem sharedBus_correct (publics : ℕ → F) (w : (sharedBusSystem (F := F)).system.Witness F)
    (accepts : (sharedBusSystem (F := F)).system.Accepts publics w) :
    publics OUT = publics IN + 2 := by
  have g := ((sharedBusSystem (F := F)).soundness publics w accepts).1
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
