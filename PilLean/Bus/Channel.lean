import Mathlib.Algebra.Ring.Defs

/-!
# Interactions and channels

Based on Clean (`Clean/Circuit/Channel.lean`), MIT License, Copyright (c) 2024-2025
zkSecurity, LLC.

## The guarantee/requirement discipline

A channel attaches two predicates to every interaction `(mult, msg)`:

* `Guarantees`: what a consumer may *assume* about the message after interacting.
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

/-- A raw channel with guarantees and requirements for interactions. -/
structure RawChannel (F : Type) where
  /-- The name of the channel. -/
  name : String
  /-- The number of field elements in every message on the channel -/
  arity : ℕ
  /-- What an interaction lets you assume. -/
  Guarantees (publics : ℕ → F) (mult : F) (msg : Vector F arity) : Prop
  /-- What an interaction obliges you to prove. -/
  Requirements (publics : ℕ → F) (mult : F) (msg : Vector F arity) : Prop

namespace Interaction

/-- Every interaction on a bus must have a message with the channel's arity. -/
def SameSize (channel : RawChannel F) (i : Interaction F) : Prop :=
  i.msg.size = channel.arity

/-- The message as a vector of the channel's arity. -/
def msgVector (channel : RawChannel F) (i : Interaction F) (h : i.SameSize channel) :
    Vector F channel.arity :=
  ⟨i.msg, h⟩

/-- The guarantees of an interaction on a channel. -/
def Guarantees (channel : RawChannel F) (publics : ℕ → F) (i : Interaction F) : Prop :=
  ∀ h : i.SameSize channel, channel.Guarantees publics i.mult (i.msgVector channel h)

/-- The requirements of an interaction on a channel. -/
def Requirements (channel : RawChannel F) (publics : ℕ → F) (i : Interaction F) : Prop :=
  ∀ h : i.SameSize channel, channel.Requirements publics i.mult (i.msgVector channel h)

end Interaction

/-- A channel given by one predicate on messages. -/
structure Channel (F : Type) where
  /-- The name of the channel. -/
  name : String
  /-- The number of field elements in every message on the channel. -/
  arity : ℕ
  /-- What a message on the channel means: what a push must establish and a pull may
  assume. -/
  Guarantees : (ℕ → F) → Vector F arity → Prop

namespace Channel
variable [Ring F]

/-- The raw channel of a predicate: a pull is guaranteed the predicate, a push
is required to establish it. -/
def toRaw (channel : Channel F) : RawChannel F where
  name := channel.name
  arity := channel.arity
  Guarantees publics mult msg := mult = -1 → channel.Guarantees publics msg
  Requirements publics mult msg := mult ≠ -1 → mult ≠ 0 → channel.Guarantees publics msg

end Channel

end PilLean
