module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Slasher`

What a slasher must find among the recorded votes of one validator.

It reports each pair whose data the slashing check of the beacon chain accepts.

That check states the two conditions of [Casper FFG], §2.

The stored spans follow the min-max surround design of [eth2-surround], as vectors over a window.

That design suggests 16-bit values and compression, while these keep 64-bit distances as they are.

[Casper FFG]: https://arxiv.org/abs/1710.09437v4
[eth2-surround]: https://github.com/protolambda/eth2-surround/blob/58c6a9dacc49e243a42e6c698553a4b824f593d9/README.md#min-max-surround
-/

@[expose] public section

namespace EthLib.Consensus.Slasher

/-- The recorded votes whose source is in the window that starts at an epoch. -/
def recent (first : Epoch) (votes : List AttestationData) : List AttestationData :=
  -- This module models a slasher that records only the votes whose source is in a recent window.
  --
  -- The history that the slasher keeps fixes the first epoch of the window.
  --
  -- A vote whose source is before the window is not recorded.
  --
  -- So neither the spans nor the root check see it.
  votes.filter fun vote => first ≤ vote.source.epoch

/-- The least target of the votes whose source is after an epoch, if one exists. -/
def minSpan (votes : List AttestationData) (epoch : Epoch) : Option Epoch :=
  -- A new vote from this epoch surrounds a recorded vote exactly when this is below its target.
  ((votes.filter fun vote => epoch < vote.source.epoch).map (·.target.epoch)).min?

/-- The greatest target of the votes whose source is before an epoch, if one exists. -/
def maxSpan (votes : List AttestationData) (epoch : Epoch) : Option Epoch :=
  -- A recorded vote surrounds a new vote from this epoch exactly when this is above its target.
  ((votes.filter fun vote => vote.source.epoch < epoch).map (·.target.epoch)).max?

/-- Whether a new vote surrounds a recorded vote, read from the least span at its source. -/
def surroundsRecorded (votes : List AttestationData) (data : AttestationData) : Bool :=
  -- Both sides are strict, and the inner vote need not have its source before its target.
  (minSpan votes data.source.epoch).any fun target => target < data.target.epoch

/-- Whether a recorded vote surrounds a new vote, read from the greatest span at its source. -/
def surroundedByRecorded (votes : List AttestationData) (data : AttestationData) : Bool :=
  (maxSpan votes data.source.epoch).any fun target => data.target.epoch < target

/-- Whether a recorded vote has the target epoch of a new vote and another root. -/
def doubleVoteRecorded (root : AttestationData → Root) (votes : List AttestationData)
    (data : AttestationData) : Bool :=
  -- Two different data with one root escape this check.
  votes.any fun vote => vote.target.epoch == data.target.epoch && root vote != root data

/-- Whether a slasher reports a new vote against the recorded votes. -/
def slashableWithRecorded (root : AttestationData → Root) (votes : List AttestationData)
    (data : AttestationData) : Bool :=
  -- A double vote, found by target epoch and root.
  doubleVoteRecorded root votes data ||
    -- A surround vote with the new vote outside, found by the least span.
    surroundsRecorded votes data ||
    -- A surround vote with the new vote inside, found by the greatest span.
    surroundedByRecorded votes data

/-- The spans that a slasher stores for one validator, over a window of epochs.

Each holds, at each epoch of the window, the distance from that epoch to one target, if any. -/
structure Spans (window : Nat) where
  /-- The first epoch of the window. -/
  first : Epoch
  /-- The distance to the least target of the votes whose source is after the epoch. -/
  minDistances : Vector (Option UInt64) window
  /-- The distance to the greatest target of the votes with source before it and target after. -/
  maxDistances : Vector (Option UInt64) window

namespace Spans

variable {window : Nat}

/-- The spans of no recorded vote, over a window from its first epoch. -/
def empty (first : Epoch) : Spans window :=
  ⟨first, .replicate window none, .replicate window none⟩

/-- The epoch at a position of the window.

It wraps past `2^64 - 1`, at a position that no epoch of the window reaches. -/
def epochAt (spans : Spans window) (position : Fin window) : Epoch :=
  spans.first + position.val.toUInt64

/-- The position of an epoch in the window, if the window holds it. -/
def position? (spans : Spans window) (epoch : Epoch) : Option (Fin window) :=
  if inside : spans.first ≤ epoch ∧ (epoch - spans.first).toNat < window then
    some ⟨(epoch - spans.first).toNat, inside.2⟩
  else none

/-- Record a vote in the spans. -/
def record (spans : Spans window) (vote : AttestationData) : Spans window :=
  -- This follows the min-max surround design of [eth2-surround], as plain vectors.
  --
  -- A vote whose source is before the window is not recorded.
  --
  -- Nor is a vote whose source is after its target: the design assumes a source before the target.
  --
  -- A vote with its source at its target is recorded, as a vote of epoch 0 has.
  --
  -- [eth2-surround]: https://github.com/protolambda/eth2-surround/blob/58c6a9dacc49e243a42e6c698553a4b824f593d9/README.md#min-max-surround
  if spans.first ≤ vote.source.epoch ∧ vote.source.epoch ≤ vote.target.epoch then
    { spans with
      -- Before the source, the least target falls to the target of the vote.
      minDistances := Vector.ofFn fun position =>
        if spans.epochAt position < vote.source.epoch then
          some ((spans.minDistances[position]).elim
            (vote.target.epoch - spans.epochAt position)
            (min (vote.target.epoch - spans.epochAt position)))
        else spans.minDistances[position]
      -- Strictly between the source and the target, the greatest target rises to it.
      maxDistances := Vector.ofFn fun position =>
        if vote.source.epoch < spans.epochAt position ∧
            spans.epochAt position < vote.target.epoch then
          some ((spans.maxDistances[position]).elim
            (vote.target.epoch - spans.epochAt position)
            (max (vote.target.epoch - spans.epochAt position)))
        else spans.maxDistances[position] }
  else spans

/-- The stored least target at an epoch, if the window holds the epoch. -/
def minTarget (spans : Spans window) (epoch : Epoch) : Option Epoch := do
  let position ← spans.position? epoch
  let distance ← spans.minDistances[position]
  pure (epoch + distance)

/-- The stored greatest target at an epoch, if the window holds the epoch. -/
def maxTarget (spans : Spans window) (epoch : Epoch) : Option Epoch := do
  let position ← spans.position? epoch
  let distance ← spans.maxDistances[position]
  pure (epoch + distance)

/-- Whether a new vote surrounds a recorded vote, read from the stored least target. -/
def surrounds (spans : Spans window) (data : AttestationData) : Bool :=
  -- A vote whose source is after its target is rejected: the design assumes a source before it.
  decide (data.source.epoch ≤ data.target.epoch) &&
    (spans.minTarget data.source.epoch).any fun target => target < data.target.epoch

/-- Whether a recorded vote surrounds a new vote, read from the stored greatest target. -/
def surroundedBy (spans : Spans window) (data : AttestationData) : Bool :=
  decide (data.source.epoch ≤ data.target.epoch) &&
    (spans.maxTarget data.source.epoch).any fun target => data.target.epoch < target

end Spans

end EthLib.Consensus.Slasher
