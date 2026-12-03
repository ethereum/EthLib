module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Slasher`

What a slasher must find among the recorded votes of one validator.

It reports each pair whose data the slashing check of the beacon chain accepts.

That check states the two conditions of [Casper FFG], §2.

[Casper FFG]: https://arxiv.org/abs/1710.09437v4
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

end EthLib.Consensus.Slasher
