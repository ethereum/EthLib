module

public import EthLib.Consensus.Gossip.CrossSeed

/-!
# Assemble a Gloas column from partial gossip messages

[EIP-8136] lets peers exchange cells of a column with their proofs.

A node can forward a full column once it has every pair and the full column passes gossip.

[EIP-8136]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8136.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Kzg Networking.Gossip
open DataAvailability (ColumnIndex)

variable {preset : Preset} {fork : Fork}

/-- A partial sidecar with the group and topic column for which gossip accepted it. -/
structure AcceptedColumnPart (setup : TrustedSetup) (store : Store preset fork)
    (gloas : .glamsterdam ≤ fork) where
  group : PartialDataColumnGroupID fork
  index : ColumnIndex
  sidecar : PartialDataColumnSidecar preset fork
  accepted : validateGloasPartialDataColumnSidecar setup store gloas sidecar group index =
    .ok .accept

variable {setup : TrustedSetup} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}

/-- The pairs received for one block, slot and column, each with its position in the bid. -/
def columnEntries (group : PartialDataColumnGroupID fork) (index : ColumnIndex)
    (parts : List (AcceptedColumnPart setup store gloas)) : List (Nat × Cell × KZGProof) :=
  parts.flatMap fun part =>
    -- A topic supplies the column, and a Gloas group supplies the root and slot.
    if part.group.beaconBlockRoot = group.beaconBlockRoot ∧
        part.group.slot gloas = group.slot gloas ∧ part.index = index then
      -- Partial validation gives one cell and one proof per set bit, in order.
      let s := part.sidecar
      s.blobIndices.toList.zip (s.partialColumn.data.toList.zip s.kzgProofs.data.toList)
    else []

/-- The full sidecar in bid order, or none for an unknown block, an empty bid or a missing pair.

The node still has to validate the full sidecar before publication. -/
def assembleGloasDataColumnSidecar (group : PartialDataColumnGroupID fork) (index : ColumnIndex)
    (parts : List (AcceptedColumnPart setup store gloas)) :
    Option (DataColumnSidecar preset fork) := do
  let block ← store.blocks[group.beaconBlockRoot]?
  let bid := block.bidCommitments gloas
  guard (bid.data.size ≠ 0)
  -- Take the first pair at each position, without the optional comparison of local copies.
  let entries := columnEntries group index parts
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

/-- Validate an assembled column and import it on acceptance, with no outcome until complete. -/
def importGloasColumnParts (config : Config) (subscribed : List SubnetID) (seen : Seen)
    (group : PartialDataColumnGroupID fork) (index : ColumnIndex)
    (parts : List (AcceptedColumnPart setup store gloas)) (currentTimeMs subnetId : UInt64) :
    Except ForkChoiceError
      (Option ValidationResult × List (SubnetID × DataColumnSidecar preset fork) × Seen) := do
  let some sidecar := assembleGloasDataColumnSidecar group index parts
    | return (none, [], seen)
  -- The full check includes a fresh batch check over all the bid commitments.
  let outcome ← validateGloasDataColumnSidecar config setup seen store gloas sidecar
    currentTimeMs subnetId
  if outcome ≠ .accept then return (some outcome, [], seen)
  -- Import with the original keys so the node records the new key just once.
  let result ← (importBuiltDataColumnSidecars config subscribed seen [sidecar]).mapError
    SubnetError.toForkChoice
  return (some .accept, result)

end EthLib.Consensus
