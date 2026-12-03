module

public import EthLib.Consensus.Gossip.Sidecar

/-!
# `Consensus.Gossip.CrossSeed`

From Fulu, a node can build column sidecars itself, then must treat them as if gossip had sent them.

It builds them by rebuilding the data from at least half of the columns, as [EIP-7594] allows.

It also builds them from the blobs that its execution layer holds for the block.

Gossip ignores a sidecar whose key it has seen, so the node skips such a sidecar.

It records the key of each other sidecar, and publishes it exactly when it subscribes to its subnet.

[EIP-7594]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7594.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Networking.Gossip (SubnetID SubnetError)

variable {preset : Preset} {fork : Fork}

/-- From Fulu: what a node publishes after it builds column sidecars, and its seen keys after.

Each published sidecar comes with its subnet, in the order in which the node built them.

It fails when the configuration has no column subnet and some sidecar is new. -/
def importBuiltDataColumnSidecars (config : Config) (subscribed : List SubnetID) :
    Seen → List (DataColumnSidecar preset fork) →
      Except (SubnetError ShuffleError) (List (SubnetID × DataColumnSidecar preset fork) × Seen)
  | seen, [] => .ok ([], seen)
  | seen, sidecar :: rest =>
    -- Gossip would ignore a sidecar whose key is seen, so the node neither records nor sends it.
    if seen.containsDataColumnSidecar sidecar then
      importBuiltDataColumnSidecars config subscribed seen rest
    else do
      -- The subnet of its column `j` is `j mod DATA_COLUMN_SIDECAR_SUBNET_COUNT`.
      let subnet ← computeSubnetForDataColumnSidecar config sidecar.index
      -- The node records its key, whether it publishes it or not.
      let (published, seen) ← importBuiltDataColumnSidecars config subscribed
        (seen.recordColumnSidecar sidecar) rest
      -- It publishes it exactly when it subscribes to that subnet.
      return (if subnet ∈ subscribed then (subnet, sidecar) :: published else published, seen)

end EthLib.Consensus
