import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.RangeTable
import Examples.FibonacciSq.Module
import Examples.FibonacciSq.Fibonacci

/-!
# The FibonacciSq system

Over `ZMod p` for a prime `p > 2⁶⁴ - 2³²`, such as Goldilocks, the system is

* the std range tables for `[0, 2¹⁶ - 1]` and `[0, 2¹⁵ - 1]`, on their range buses;
* `Module`, which proves remainders modulo the public `module` on the module bus, checking its
  chunks against the range tables;
* `FibonacciSquare`, which runs `(a, b) ↦ (b, (a² + b²) mod module)` from its air values
  `(a_first, b_first)`, pulls every remainder from the module bus, and pushes
  `[a_first, b_first, b_last]` on the input/output bus once per instance;
* one global term, which pulls `[in1, in2, out]` from the input/output bus.

The global pull ties the public inputs to an instance: balance needs exactly one FibonacciSquare
instance, whose air values are the public inputs. With none, or with two, the bus does not
balance.
-/

namespace Examples.FibonacciSq

open PilLean

open PilLean.Std

variable {p : ℕ}

/-! ## Channels -/

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Predicate _ _ := True

/-- Every range bus means its range (`withRanges`), the module bus `moduleChannel` and the
input/output bus `ioChannel`. -/
def channel : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = MODULE_BUS_ID then moduleChannel
    else if busId = IO_BUS_ID then ioChannel
    else unused

def channels : Channels (ZMod p) :=
  fun busId => (channel busId).toRaw

@[simp] lemma channels_range (min max : ℕ) :
    channels (p := p) (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] lemma channels_module : channels (p := p) MODULE_BUS_ID = moduleChannel.toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MODULE_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] lemma channels_io : channels (p := p) IO_BUS_ID = ioChannel.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show IO_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show IO_BUS_ID ≠ MODULE_BUS_ID by decide]

/-! ## The global term -/

/-- The pull of the inputs and the output, `[in1, in2, out]`, from the public inputs. -/
def ioCheck : BusTerm :=
  { kind := .assumes, busId := IO_BUS_ID, msg := [.pub IN1, .pub IN2, .pub OUT] }

/-! ## The system -/

variable [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)]

/-- The rank of a message: the ranges at the bottom, then the remainders, then the inputs and
outputs. -/
def rank : Rank (ZMod p) := fun bus _ =>
  if bus = IO_BUS_ID then 2 else if bus = MODULE_BUS_ID then 1 else 0

omit [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)] in
/-- A range bus is neither the module bus nor the input/output bus: its messages have rank 0. -/
lemma rank_range (n : ℕ) (m : Array (ZMod p)) :
    rank (p := p) (rangeBusId 0 n) m = 0 := by
  have h1 : rangeBusId 0 n ≠ MODULE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have h2 : rangeBusId 0 n ≠ IO_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  simp [rank, h1, h2]

omit [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)] in
/-- The rank meets what Module needs: the ranges have rank 0, the remainders 1. -/
lemma moduleRanks_rank : ModuleRanks (rank (p := p)) :=
  ⟨fun _ _ => by rw [rank_range]; simp [rank, MODULE_BUS_ID, IO_BUS_ID],
    fun _ _ => by rw [rank_range]; simp [rank, MODULE_BUS_ID, IO_BUS_ID]⟩

omit [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)] in
/-- The rank meets what FibonacciSquare needs: the remainders have rank 1, the inputs and outputs
2. -/
lemma fibonacciSquareRanks_rank : FibonacciSquareRanks (rank (p := p)) :=
  fun _ _ => by simp [rank, MODULE_BUS_ID, IO_BUS_ID]

/-- The two range tables, Module and FibonacciSquare, with that rank. -/
def fibonacciSqSystem : FormalSystem (ZMod p) where
  channels := channels
  rank := rank
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 64 - 2 ^ 32 < p); omega),
    rangeTableFormal 0 (2 ^ 15 - 1) (2 ^ 15) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 64 - 2 ^ 32 < p); omega),
    moduleFormal _ channels_module (channels_range _ _) (channels_range _ _),
    fibonacciSquareFormal _ channels_module channels_io ]
  ranked := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact moduleRanks_rank
    · exact fibonacciSquareRanks_rank
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, moduleFormal, moduleAir,
      ModuleAir.proveRem, fibonacciSquareFormal, fibonacciSquareAir, FibonacciSquare.pullRem,
      FibonacciSquare.pushIO, Channel.toRaw, rangeChannel, moduleChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [ioCheck]
  globalArity := by
    simp [ioCheck, Channel.toRaw]
  globalRequirements := by
    -- the global term is a pull
    intro publics t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact BusTerm.assumes_requirements channels_io rfl (by simp [ioCheck])

/-! ## The statement about public inputs -/

/-- The system proves what the sequence computes: if the verifier accepts, then `out` is `b` after
`255` steps of `(a, b) ↦ (b, (a² + b²) mod module)` from `(in1, in2)`, the squares taken in the
field. This holds whatever instances the prover used: the global pull of `[in1, in2, out]` gets
its guarantee from the push of a FibonacciSquare instance. -/
theorem fibonacciSq_correct (publics : ℕ → ZMod p)
    (w : (fibonacciSqSystem (p := p)).system.Witness (ZMod p))
    (accepts : (fibonacciSqSystem (p := p)).system.Accepts publics w) :
    publics OUT = ((fibStep (publics MODULE))^[255] (publics IN1, publics IN2)).2 := by
  -- the inputs and the output are pulled by a global term, so they get its guarantee
  have g := ((fibonacciSqSystem (p := p)).soundness publics w accepts).1
    (ioCheck.eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨ioCheck, by simp [FormalSystem.system, fibonacciSqSystem], rfl⟩)))
  change Interaction.Guarantees (channels IO_BUS_ID) _ _ at g
  rw [channels_io] at g
  -- the message has the bus's arity, and the pull has multiplicity `-1`: the guarantee is the
  -- channel's predicate on `[in1, in2, out]`
  exact g (by simp [Interaction.SameSize, BusTerm.eval, ioCheck, Channel.toRaw])
    (by simp [BusTerm.eval, BusKind.sign, ioCheck])

end Examples.FibonacciSq
