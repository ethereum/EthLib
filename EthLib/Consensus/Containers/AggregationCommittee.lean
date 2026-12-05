module

public import EthLib.Consensus.Containers.Misc

/-!
# `Consensus.Containers.AggregationCommittee`

From PQ: the aggregation committees, and the window of them that the state keeps.

The aggregation committee of a beacon committee publishes the aggregates of its attestations.

The state keeps them for the previous epoch, the current epoch and the lookahead.

[EIP-8530] adds them; on 2026-12-05 the EIP was a Draft.

[EIP-8530]: https://eips.ethereum.org/EIPS/eip-8530#aggregation-committees
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

/-- The aggregators of one beacon committee, in the order of their draws. -/
abbrev AggregationCommittee := ProgressiveList ValidatorIndex

/-- The aggregation committee of each beacon committee of one slot, in committee order. -/
abbrev AggregationCommittees := ProgressiveList AggregationCommittee

/-- The aggregation committees of each slot of the previous, current and lookahead epochs.

The lookahead is the epochs whose committees the seed already fixes.

The window keeps its Merkle tree, since every slot takes the root of the state. -/
abbrev AggregationCommitteeWindow (preset : Preset) :=
  RootedVector AggregationCommittees
    ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)

end EthLib.Consensus
