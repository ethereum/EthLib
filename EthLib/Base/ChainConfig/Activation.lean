module


/-!
# `Base.ChainConfig.Activation`

When a fork activates, by block or by time, and the order of activations.
-/

@[expose] public section

namespace EthLib.Base

/-- `2^64`: the bound that readers impose on activation block numbers and timestamps.

The fork identifier of [EIP-2124][eip-2124] and [EIP-6122][eip-6122] holds each as a `uint64`.

So no fork identifier can encode an activation of `2^64` or more, as a passed or a next fork.

No EIP bounds a fork block or time itself, so the bound is EthLib's choice, in SOUNDNESS.md.

[eip-2124]: https://eips.ethereum.org/EIPS/eip-2124#specification
[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#specification -/
abbrev ACTIVATION_BOUND : Nat := 2 ^ 64

/-- When a fork activates: by block or by time, as [EIP-6953][eip-6953] describes.

[eip-6953]: https://eips.ethereum.org/EIPS/eip-6953#specification -/
inductive Activation where
  /-- Active from the block with this number on. -/
  | block (number : Nat)
  /-- Active in each block with a timestamp of at least this many seconds, from Shapella on. -/
  | time (timestamp : Nat)
  deriving DecidableEq, Repr

namespace Activation

/-- Whether a block, given its number and timestamp, has reached the activation. -/
def reached : Activation → (number timestamp : Nat) → Bool
  -- Reached by that block and every later one.
  | block n, number, _ => n ≤ number
  -- Reached by every block at or after that time.
  | time t, _, timestamp => t ≤ timestamp

/-- One activation comes no later than another along a chain.

Every fork by timestamp comes at or after every fork by block, by [EIP-6122][eip-6122].

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules -/
def le : Activation → Activation → Prop
  -- Two forks by block: the lower number comes first.
  | block m, block n => m ≤ n
  -- A fork by block comes no later than every fork by timestamp.
  | block _, time _ => True
  -- A fork by timestamp never comes before a fork by block.
  | time _, block _ => False
  -- Two forks by timestamp: the earlier time comes first.
  | time s, time t => s ≤ t

instance : LE Activation := ⟨le⟩

/-- The order of activations is decidable, case by case. -/
instance : (a b : Activation) → Decidable (a ≤ b)
  -- Two forks by block compare their numbers.
  | block m, block n => Nat.decLe m n
  -- A fork by block always comes no later.
  | block _, time _ => isTrue trivial
  -- A fork by timestamp never comes before a fork by block.
  | time _, block _ => isFalse id
  -- Two forks by timestamp compare their timestamps.
  | time s, time t => Nat.decLe s t

end Activation

end EthLib.Base
