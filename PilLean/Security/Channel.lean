import PilLean.Semantics.Interaction

/-!
# Channels

Based on Clean (`Clean/Circuit/Channel.lean` and `Clean/Air/Balance.lean`), MIT License,
Copyright (c) 2024-2025 zkSecurity, LLC.

A channel is the meaning a proof gives to a bus. The verifier knows nothing of channels: it only
checks balance.

## The guarantee/requirement discipline

A channel attaches two predicates to every interaction `(mult, msg)`:

* `Guarantees`: what a consumer may *assume* about the message after interacting.
* `Requirements`: what a producer must *establish* about the message.

An AIR's local soundness proof assumes the guarantees of its interactions and proves their
requirements. Global soundness then follows from bus balance, which forces every pull to have
a matching push (`PilLean.Semantics.Interaction`).
-/

namespace PilLean

variable {F : Type}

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
  Predicate : (ℕ → F) → Vector F arity → Prop

namespace Channel
variable [Ring F]

/-- The raw channel of a predicate: a pull is guaranteed the predicate, a push
is required to establish it. -/
def toRaw (channel : Channel F) : RawChannel F where
  name := channel.name
  arity := channel.arity
  Guarantees publics mult msg := mult = -1 → channel.Predicate publics msg
  Requirements publics mult msg := mult ≠ -1 → mult ≠ 0 → channel.Predicate publics msg

end Channel

section
variable [Field F] [DecidableEq F]

/- ## Conditions on channels that strengthen the implications of balance. -/

namespace RawChannel

/--
A channel is "consistent" if balance + requirements on all interactions
imply guarantees on all interactions.

This can be proved for individual channels without reference to any constraints;
it essentially says that requirements and guarantees are reasonably related.
-/
class Consistent (channel : RawChannel F) : Prop where
  consistent : ∀ (publics : ℕ → F) (interactions : List (Interaction F)),
    BalancedInteractions interactions →
    (∀ i ∈ interactions, i.Requirements channel publics) →
    (∀ i ∈ interactions, i.Guarantees channel publics)

/--
A "normal" channel is one where:
- The requirements for a push interaction imply the guarantees of the corresponding pull.
- Only pull interactions cause guarantees to be added.
-/
class Normal (channel : RawChannel F) : Prop where
  grts_of_reqs : ∀ (publics : ℕ → F) (msg : Vector F channel.arity) (mult : F), mult ≠ 0 →
    mult ≠ -1 → channel.Requirements publics mult msg → channel.Guarantees publics (-1) msg
  grts_of_ne_neg_one : ∀ (publics : ℕ → F) (msg : Vector F channel.arity) (mult : F),
    mult ≠ -1 → channel.Guarantees publics mult msg

/-- Channels given by a predicate are normal by definition. -/
instance (channel : Channel F) : Normal channel.toRaw where
  grts_of_reqs := by
    intro publics msg mult mult_ne_zero mult_ne_neg_one reqs
    simp only [Channel.toRaw] at reqs ⊢
    exact fun _ => reqs mult_ne_neg_one mult_ne_zero
  grts_of_ne_neg_one := by
    intro publics msg mult mult_ne_neg_one
    simp only [Channel.toRaw]
    exact fun h => absurd h mult_ne_neg_one

/-- On a normal channel, an interaction gets its guarantee as soon as the pushes of its message
meet their requirements: balance supplies such a push for every pull, and only pulls are
guaranteed anything. -/
theorem guarantees_of_pushes (channel : RawChannel F) [channel.Normal] (publics : ℕ → F)
    (interactions : List (Interaction F)) (balance : BalancedInteractions interactions)
    (a : Interaction F) (a_mem : a ∈ interactions)
    (reqs : ∀ b ∈ interactions, b.msg = a.msg → b.mult ≠ 0 → b.mult ≠ -1 →
      b.Requirements channel publics) :
    a.Guarantees channel publics := by
  simp only [Interaction.Guarantees]
  intro a_size
  by_cases a_mult : a.mult = -1
  -- if the multiplicity is not -1, this is trivial by `grts_of_ne_neg_one`
  case neg => exact RawChannel.Normal.grts_of_ne_neg_one _ _ a.mult a_mult
  -- if the multiplicity is -1, we get the corresponding push and apply `grts_of_reqs`
  rw [a_mult]
  have ⟨ b, b_mem, b_msg_eq, b_mult_ne_zero, b_mult_ne_neg_one ⟩ :=
    exists_push_of_pull interactions balance a a_mem a_mult
  -- the push carries the same message, so it has the channel's arity too
  have b_size : b.SameSize channel := by
    simp only [Interaction.SameSize] at a_size ⊢
    rw [b_msg_eq]; exact a_size
  have msg_eq : a.msgVector channel a_size = b.msgVector channel b_size := by
    simp [Interaction.msgVector, b_msg_eq]
  apply RawChannel.Normal.grts_of_reqs _ _ b.mult b_mult_ne_zero b_mult_ne_neg_one
  rw [msg_eq]
  exact reqs b b_mem b_msg_eq b_mult_ne_zero b_mult_ne_neg_one b_size

/-- Normal channels are consistent. -/
theorem consistent_of_normal (channel : RawChannel F) [channel.Normal] :
    channel.Consistent :=
  ⟨fun publics interactions balance reqs a a_mem =>
    guarantees_of_pushes channel publics interactions balance a a_mem
      fun b b_mem _ _ _ => reqs b b_mem⟩

instance (channel : RawChannel F) [channel.Normal] : channel.Consistent :=
  consistent_of_normal channel

end RawChannel

end

end PilLean
