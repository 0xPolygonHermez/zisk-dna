import Mathlib.Algebra.Ring.Defs

/-!
# Interactions and channels

Ported from Clean (`Clean/Circuit/Channel.lean`), MIT License, Copyright (c) 2024-2025
zkSecurity, LLC.

## The guarantee/requirement discipline

A channel attaches two predicates to every interaction `(mult, msg)`:

* `Guarantees`: what a consumer may *assume* about the message after interacting;
* `Requirements`: what a producer must *establish* about the message.

An AIR's local soundness proof assumes the guarantees of its interactions and proves their
requirements. Global soundness then follows from bus balance, which forces every pull to have
a matching push (`PilLean.Bus.Balance`).
-/

namespace PilLean

variable {F : Type}

/-- One contribution to a bus: `mult` copies of `msg`. -/
structure Interaction (F : Type) where
  /-- The bus this interaction is on. -/
  busId : ℕ
  /-- The multiplicity of the interaction. -/
  mult : F
  /-- The message carried by the interaction. -/
  msg : Array F
  /-- Whether the interaction assumes the guarantees. -/
  assumeGuarantees : Bool

structure RawChannel (F : Type) where
  /-- The name of the channel. -/
  name : String
  /-- the number of field elements in every message on the channel -/
  arity : ℕ
  /-- what an interaction lets you assume -/
  Guarantees (mult : F) (msg : Vector F arity) : Prop
  /-- what an interaction obliges you to prove. -/
  Requirements (mult : F) (msg : Vector F arity) : Prop

namespace Interaction

/-- The message has the channel's arity. Every interaction on a bus must satisfy this for the
bus's channel. -/
def SameSize (channel : RawChannel F) (i : Interaction F) : Prop :=
  i.msg.size = channel.arity

/-- The message as a vector of the channel's arity. -/
def msgVector (channel : RawChannel F) (i : Interaction F) (h : i.SameSize channel) :
    Vector F channel.arity :=
  ⟨i.msg, h⟩

/-- The guarantees of an interaction on a channel. -/
def Guarantees (channel : RawChannel F) (i : Interaction F) : Prop :=
  i.assumeGuarantees → ∀ h : i.SameSize channel, channel.Guarantees i.mult (i.msgVector channel h)

/-- The requirements of an interaction on a channel. -/
def Requirements (channel : RawChannel F) (i : Interaction F) : Prop :=
  ∀ h : i.SameSize channel, channel.Requirements i.mult (i.msgVector channel h)

end Interaction

/-- A channel given by one predicate on messages: a pull may assume it, and any
other non-zero multiplicity must establish it. -/
structure Channel (F : Type) where
  name : String
  arity : ℕ
  Guarantees : Vector F arity → Prop

namespace Channel
variable [Ring F]

def toRaw (channel : Channel F) : RawChannel F where
  name := channel.name
  arity := channel.arity
  Guarantees mult msg := mult = -1 → channel.Guarantees msg
  Requirements mult msg := mult ≠ -1 → mult ≠ 0 → channel.Guarantees msg

end Channel

end PilLean
