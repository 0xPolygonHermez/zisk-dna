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

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] theorem channels_module : channels (p := p) MODULE_BUS_ID = moduleChannel.toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MODULE_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] theorem channels_io : channels (p := p) IO_BUS_ID = ioChannel.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show IO_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show IO_BUS_ID ≠ MODULE_BUS_ID by decide]

/-! ## The global term -/

/-- The pull of the inputs and the output, `[in1, in2, out]`, from the public inputs. -/
def ioCheck : BusTerm :=
  { kind := .assumes, busId := IO_BUS_ID, msg := [.pub IN1, .pub IN2, .pub OUT] }

/-! ## The system -/

variable [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)]

/-- Providers first: the two range tables, then Module, then FibonacciSquare. -/
def fibonacciSqSystem : FormalSystem (ZMod p) where
  channels := channels
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 64 - 2 ^ 32 < p); omega),
    rangeTableFormal 0 (2 ^ 15 - 1) (2 ^ 15) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 64 - 2 ^ 32 < p); omega),
    moduleFormal _ channels_module (channels_range _ _) (channels_range _ _),
    fibonacciSquareFormal _ channels_module channels_io ]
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

/-- The range tables rely on nothing; Module relies on the two range buses, which only the tables
add requirements to; FibonacciSquare relies on the module bus, which only Module adds requirements
to. -/
theorem fibonacciSqSystem_ordered : (fibonacciSqSystem (p := p)).Ordered := by
  -- no AIR narrows its requirements, so none needs a grounded bus
  refine ⟨?_, fun ⟨k, hk⟩ bus h => ?_⟩
  swap
  · have hk : k < 4 := by simpa [FormalSystem.system, fibonacciSqSystem] using hk
    interval_cases k <;>
      simp [FormalSystem.formal, fibonacciSqSystem, rangeTableFormal, moduleFormal,
        fibonacciSquareFormal] at h
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req msg - -
  have hi : i < 4 := by simpa [FormalSystem.system, fibonacciSqSystem] using hi
  have hj : j < 4 := by simpa [FormalSystem.system, fibonacciSqSystem] using hj
  -- the buses are distinct
  have h1615 : rangeBusId 0 (2 ^ 16 - 1) ≠ rangeBusId 0 (2 ^ 15 - 1) := fun h => by
    have := (rangeBusId_injective h).2
    norm_num at this
  have h16 : rangeBusId 0 (2 ^ 16 - 1) ≠ MODULE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have h15 : rangeBusId 0 (2 ^ 15 - 1) ≠ MODULE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have h16io : rangeBusId 0 (2 ^ 16 - 1) ≠ IO_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have h15io : rangeBusId 0 (2 ^ 15 - 1) ≠ IO_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have hio : MODULE_BUS_ID ≠ IO_BUS_ID := by decide
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, fibonacciSqSystem, rangeTableFormal, moduleFormal,
      fibonacciSquareFormal, Air.buses, rangeTableAir, eq_comm]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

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
  have g := ((fibonacciSqSystem (p := p)).soundness fibonacciSqSystem_ordered publics w accepts).1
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
