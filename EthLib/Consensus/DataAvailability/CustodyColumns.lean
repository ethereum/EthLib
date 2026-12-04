module

public import EthLib.Consensus.DataAvailability.Custody
public import EthLib.Serialization.Ssz.Typed.Collections

/-!
# `Consensus.DataAvailability.CustodyColumns`

From Fulu, the columns of a node are those of its custody groups, group after group.

From Gloas, a node tells its execution layer which columns it custodies, one bit per column.

The execution layer samples the blob transactions of its pool on those columns.

A bit is set when its column belongs to one of the custody groups of the node.

[EIP-8070][eip8070], "Engine API extensions", adds this set to the forkchoice update.

[eip8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#engine-api-extensions
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

open Serialization.Ssz (Bitvector)

/-- From Fulu: the columns of the custody groups of a node, group after group.

The choice of the groups takes at most `fuel` steps.

It fails when the choice of the groups fails. -/
def getCustodyColumns (config : Config) (preset : Preset) (nodeId : NodeID) (count : UInt64)
    (fuel : Nat) : Except CustodyError (List ColumnIndex) := do
  -- The custody groups of the node ID, for the custody group count.
  let groups ← getCustodyGroups config nodeId count fuel
  -- The columns of each of those groups, in the order of the groups.
  return (← groups.mapM (computeColumnsForCustodyGroup config preset)).flatten

/-- From Gloas: the columns that a node custodies, one bit per column.

The choice of the groups takes at most `fuel` steps.

It fails when the choice of the groups fails. -/
def getCustodyColumnBits (config : Config) (preset : Preset) (nodeId : NodeID) (count : UInt64)
    (fuel : Nat) : Except CustodyError (Bitvector preset.NUMBER_OF_COLUMNS.toNat) := do
  -- The columns of the custody groups of the node ID, for the custody group count.
  let columns ← getCustodyColumns config preset nodeId count fuel
  -- Bit `i` is set when the node custodies column `i`, as EIP-8070 specifies.
  --
  -- It does when column `i` belongs to one of its groups.
  return ⟨Vector.ofFn fun column => columns.contains (UInt64.ofNat column)⟩

end EthLib.Consensus.DataAvailability
