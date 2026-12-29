module

public import EthLib.Consensus.Gossip.CrossSeed

/-!
# Assemble a Gloas column from partial gossip messages

[EIP-8136] lets peers exchange cells of a column with their proofs.

A node that can build the full column should forward it to peers without partial messages.

Here the node runs the full gossip checks on the column before it forwards it.

The specifications do not require this check.

[EIP-8136]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8136.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg Networking.Gossip
open DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork}

/-- A partial sidecar with its group and the column that its subnet topic gives. -/
structure PartialColumnMessage (preset : Preset) (fork : Fork) where
  group : PartialDataColumnGroupID fork
  index : ColumnIndex
  sidecar : PartialDataColumnSidecar preset fork

/-- The message names the requested block, slot and column. -/
def PartialColumnMessage.Matches (gloas : .glamsterdam ≤ fork)
    (message : PartialColumnMessage preset fork) (group : PartialDataColumnGroupID fork)
    (index : ColumnIndex) : Prop :=
  message.group.beaconBlockRoot = group.beaconBlockRoot ∧
    message.group.slot gloas = group.slot gloas ∧ message.index = index

instance {gloas : .glamsterdam ≤ fork} {message : PartialColumnMessage preset fork}
    {group : PartialDataColumnGroupID fork} {index : ColumnIndex} :
    Decidable (message.Matches gloas group index) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The pairs received for one block, slot and column, each with its position in the bid. -/
def partialColumnEntries (gloas : .glamsterdam ≤ fork) (group : PartialDataColumnGroupID fork)
    (index : ColumnIndex) (messages : List (PartialColumnMessage preset fork)) :
    List (Nat × Cell × KZGProof) :=
  messages.flatMap fun message =>
    if message.Matches gloas group index then
      -- Partial gossip checks give one cell and one proof per set bit, in order.
      let s := message.sidecar
      s.blobIndices.toList.zip (s.partialColumn.data.toList.zip s.kzgProofs.data.toList)
    else []

/-- The full sidecar in bid order, or none for an unknown block, an empty bid or a missing pair. -/
def assembleGloasDataColumnSidecar (store : Store preset fork) (gloas : .glamsterdam ≤ fork)
    (group : PartialDataColumnGroupID fork) (index : ColumnIndex)
    (messages : List (PartialColumnMessage preset fork)) :
    Option (DataColumnSidecar preset fork) := do
  let block ← store.blocks[group.beaconBlockRoot]?
  let bid := block.bidCommitments gloas
  guard (bid.data.size ≠ 0)
  -- Take the first pair at each position, and skip the optional comparison with a held pair.
  let entries := partialColumnEntries gloas group index messages
  let pairs ← (List.range bid.data.size).mapM (fun i => entries.lookup i)
  -- The bid bounds both lists because each position contributes exactly one pair.
  if h : pairs.length = bid.data.size then
    return {
      index
      column := ⟨(pairs.map Prod.fst).toArray, by simpa [h] using bid.bound⟩
      kzgProofs := ⟨(pairs.map Prod.snd).toArray, by simpa [h] using bid.bound⟩
      kzgCommitments := (fun before => absurd gloas (not_glamsterdam_le before))
      signedBlockHeader := (fun before => absurd gloas (not_glamsterdam_le before))
      kzgCommitmentsInclusionProof := (fun before => absurd gloas (not_glamsterdam_le before))
      slot := group.slot
      beaconBlockRoot := fun _ => group.beaconBlockRoot }
  none

/-- Validate an assembled column on the subnet of its topic, and import it on acceptance.

With no full column, there is no verdict. -/
def importGloasColumnParts (config : Config) (setup : TrustedSetup) (store : Store preset fork)
    (gloas : .glamsterdam ≤ fork) (subscribed : List SubnetID) (seen : Seen)
    (group : PartialDataColumnGroupID fork) (index : ColumnIndex)
    (messages : List (PartialColumnMessage preset fork)) (currentTimeMs subnetId : UInt64) :
    Except ForkChoiceError
      (Option ValidationResult × List (SubnetID × DataColumnSidecar preset fork) × Seen) := do
  let some sidecar := assembleGloasDataColumnSidecar store gloas group index messages
    | return (none, [], seen)
  -- The full check verifies the proofs of all cells against the bid commitments again.
  let outcome ← validateGloasDataColumnSidecar config setup seen store gloas sidecar
    currentTimeMs subnetId
  if outcome ≠ .accept then return (some outcome, [], seen)
  -- Validation records nothing, so the import still finds the key new and records it.
  let result ← (importBuiltDataColumnSidecars config subscribed seen [sidecar]).mapError
    SubnetError.toForkChoice
  return (some .accept, result)

end EthLib.Consensus
