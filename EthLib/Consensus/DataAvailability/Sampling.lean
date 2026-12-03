module

public import EthLib.Consensus.DataAvailability.CustodyColumns

/-!
# `Consensus.DataAvailability.Sampling`

From Fulu, [EIP-7594] asks a node to sample columns at each slot.

It samples at least `SAMPLES_PER_SLOT` custody groups, and at least the groups it custodies.

The groups come from the same search from its node ID as its custody groups.

A larger count extends that search, so the custody groups are among the sampled groups.

Sampling succeeds when the node gets every column of the sampled groups.

[EIP-7594]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7594.md#specification
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

/-- From Fulu: the minimum number of custody groups that a node samples at each slot.

It is the larger of `SAMPLES_PER_SLOT` and the custody group count of the node. -/
def samplingSize (config : Config) (custodyGroupCount : UInt64) : UInt64 :=
  max config.SAMPLES_PER_SLOT custodyGroupCount

/-- From Fulu: the columns that a node samples at least, at each slot.

They are the columns of its custody groups, for the sampling size in place of its count.

The choice of the groups takes at most `fuel` steps.

It fails when the choice of the groups fails. -/
def getSamplingColumns (config : Config) (preset : Preset) (nodeId : NodeID)
    (custodyGroupCount : UInt64) (fuel : Nat) : Except CustodyError (List ColumnIndex) :=
  -- The search of the custody groups, for `max(SAMPLES_PER_SLOT, custodyGroupCount)` groups.
  getCustodyColumns config preset nodeId (samplingSize config custodyGroupCount) fuel

end EthLib.Consensus.DataAvailability
