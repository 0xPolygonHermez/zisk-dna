import PilLean.Bus.Balance
import PilLean.Security.Air

/-!
# Soundness of a system of AIRs

A system is what a PIL2 build produces: several AIRs, each of which the prover may instantiate
any number of times. The verifier accepts a witness when every instance satisfies its AIR's
constraints and every bus balances (`System.Accepts`). Balance is what the std library's
LogUp argument establishes; here it is part of what the verifier checks.

A system is *sound* when every witness the verifier accepts meets every channel guarantee and
every AIR's spec: whatever an AIR assumed from a bus is true.

Not modelled yet: airgroups, public inputs, proof values and global constraints. With public
inputs, `Soundness` becomes a statement about them, as in Clean's `Ensemble.Soundness`.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

/-- The AIRs of a build. -/
structure System where
  airs : List Air

namespace System

/-- What the prover commits to: a list of instances for each AIR, by position in `airs`. -/
structure Witness (sys : System) (F : Type) where
  instances : ℕ → List (Instance F)

variable {sys : System}

namespace Witness

/-- Every instance with its AIR. -/
def all (w : sys.Witness F) : List (Air × Instance F) :=
  sys.airs.zipIdx.flatMap fun (air, k) => (w.instances k).map (air, ·)

/-- Everything the witness adds to the buses. -/
def interactions (w : sys.Witness F) : List (Interaction F) :=
  w.all.flatMap fun (air, inst) => air.interactions inst

/-- Every instance satisfies its AIR's constraints. -/
def ConstraintsHold (w : sys.Witness F) : Prop :=
  ∀ p ∈ w.all, p.1.ConstraintsHold p.2

/-- Every bus balances: on each opid, every message has total multiplicity zero, and there are
fewer interactions than the characteristic. -/
def Balanced (w : sys.Witness F) : Prop :=
  ∀ bus : ℕ, BalancedInteractions (w.interactions.filter (·.bus = bus))

end Witness

/-- What the verifier checks. -/
def Accepts (w : sys.Witness F) : Prop :=
  w.ConstraintsHold ∧ w.Balanced

/-- A system is sound with respect to `channels` and per-AIR specs when every accepted
witness meets the guarantees of all its interactions and the spec of every instance. -/
def Soundness (channels : Channels F) (sys : System) (Spec : Air → Instance F → Prop) : Prop :=
  ∀ w : sys.Witness F, sys.Accepts w →
    (∀ x ∈ w.interactions, x.Guarantees (channels x.bus)) ∧
    (∀ p ∈ w.all, Spec p.1 p.2)

end System

/-- A system whose AIRs are each proved sound against one channel assignment.

This is not yet enough for `System.Soundness`. Local soundness only says that guarantees
imply requirements, and balance can be met by circular reasoning: an AIR that assumes `[x]`
and proves `[x]` on every row balances by itself and is locally sound for any predicate,
true or not. Global soundness needs an order in which every guarantee is backed by
requirements already established. -/
structure FormalSystem (F : Type) [Field F] [DecidableEq F] where
  /-- The channels of the formal system. -/
  channels : Channels F
  /-- The AIRs of the formal system. -/
  airs : List (FormalAir F channels)
  /-- Every message on a bus has its channel's arity. -/
  arity : ∀ a ∈ airs, a.air.RespectsArity fun bus => (channels bus).arity
  /-- Every channel is normal: a push's requirements imply the matching pull's guarantees. -/
  normal : ∀ bus, (channels bus).Normal

namespace FormalSystem

def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)

end FormalSystem

end PilLean
