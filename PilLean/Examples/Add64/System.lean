import PilLean.Examples.Add64.BinaryAdd
import PilLean.Examples.Add64.Consumer

/-!
# 64-bit addition, end to end

The three AIRs together, and the soundness of the system: in every witness the verifier
accepts, every addition the consumer assumes is correct.
-/

namespace PilLean.Examples.Add64

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- Providers first: the range table, then BinaryAdd, then a consumer with `N` rows. -/
def add64System (N : ℕ) : FormalSystem (ZMod p) where
  channels := channels
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) channels (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryAddFormal, consumerFormal N]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryAddFormal, binaryAddAir,
      BinaryAdd.padding, BinaryAdd.proveAdd, consumerFormal, consumerAir, Consumer.assumeAdd,
      Consumer.a, Consumer.b, Channel.toRaw, rangeChannel, operation]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal

/-- On the range bus, the table comes first; on the operation bus, BinaryAdd comes before the
consumer. -/
theorem add64System_ordered (N : ℕ) : (add64System (p := p) N).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 3 := by simpa [FormalSystem.system, add64System] using hi
  have hj : j < 3 := by simpa [FormalSystem.system, add64System] using hj
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, add64System, rangeTableFormal, binaryAddFormal, consumerFormal,
      Air.buses, rangeTableAir]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-- The consumer is the third AIR. -/
def consumerIndex (N : ℕ) : Fin (add64System (p := p) N).system.airs.length :=
  ⟨2, by simp [FormalSystem.system, add64System]⟩

/-- In every accepted witness, every row of every consumer instance holds a correct 64-bit
addition. -/
theorem add64_sound (N : ℕ) (w : (add64System (p := p) N).system.Witness (ZMod p))
    (accepts : (add64System (p := p) N).system.Accepts w) :
    ∀ inst ∈ w.instances (consumerIndex N), consumerSpec N inst :=
  ((add64System (p := p) N).soundness (add64System_ordered N) w accepts).2 (consumerIndex N)

end PilLean.Examples.Add64
