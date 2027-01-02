module

public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.ReqResp.ColumnServing
import EthLib.Consensus.Proofs.DataAvailability.Sampling
import EthLib.Consensus.Proofs.ForkChoice.Sampling
import EthLib.Consensus.Proofs.HonestProposer
import EthLib.Consensus.Proofs.ReqResp.ColumnServing
import EthLib.Consensus.Proofs.ReqResp.ResponseReads

/-!
# Serving Fulu custody columns from sampled blocks

A node that keeps its verified columns answers in full each request by root for its custody.

This holds for accepted blocks with blobs from its earliest available slot on.

It holds for every accepted block with blobs when the custody count is at most the samples per slot.

The earliest available slot moves only when the count grows: backfill and pruning are left out.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.ColumnServingCustody

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.DataAvailability
open EthLib.Serialization.Ssz EthLib.Consensus.Proofs.ReqResp.ColumnServing

variable {preset : Preset} {config : Config}

/-- **At Fulu, a node serves by root its custody columns of accepted blocks with blobs.** -/
theorem length_serveColumnsByRoot_eq_of_advertiseCustody
    -- The identifier of the node and the number of updates of its custody.
    (node : NodeID) (last : Nat)
    -- The metadata and the status after each update, with index 0 before the first update.
    (metadatas : Nat → MetaData config .fusaka) (statuses : Nat → Status .fusaka)
    -- The slot and the requirement of each update.
    (slots : Nat → Slot) (requirements : Nat → UInt64)
    -- The updates come at nondecreasing slots.
    (ordered : ∀ k < last, slots k ≤ slots (k + 1))
    -- Update `k + 1` applies the requirement `k` at the slot `slots (k + 1)`.
    (updated : ∀ k < last, advertiseCustody (metadatas k) (statuses k) (by decide)
      (requirements k) (slots (k + 1)) = .ok (metadatas (k + 1), statuses (k + 1)))
    -- The fuel of the custody search and the custody columns that it finds.
    {fuel : Nat} {custody : List ColumnIndex}
    -- The search gives the custody columns `custody` of the last count.
    (custodied : getCustodyColumns config preset node
      ((metadatas last).custodyGroupCount (by decide)) fuel = .ok custody)
    -- The request, the requested blocks, and the sources and checks used to accept them.
    (request : DataColumnSidecarsByRootRequest preset config)
    (blocks : Root → SignedBeaconBlock preset .fusaka)
    (sources : Root → BlockSources preset .fusaka) (checks : SignatureChecks)
    -- The sidecars that the node holds.
    (held : List ResponseSidecar)
    -- Each requested column is a custody column.
    (wanted : ∀ identifier ∈ request.data, ∀ column ∈ identifier.columns.data, column ∈ custody)
    -- Each requested block was accepted with the sampling of some update `current`.
    (accepted : ∀ identifier ∈ request.data,
      let block := blocks identifier.blockRoot
      ∃ (current sampleFuel : Nat) (before after : Store preset .fusaka)
        (adjust : BlockSources preset .fusaka → BlockSources preset .fusaka),
        -- The update `current` is one of the updates.
        current ≤ last ∧
        -- The last count is at most the samples per slot, or the two facts below hold.
        ((metadatas last).custodyGroupCount (by decide) ≤ config.SAMPLES_PER_SLOT ∨
          -- The block comes before the update after `current`, if there is one.
          (current < last → block.message.slot < slots (current + 1)) ∧
          -- The block is at or after the earliest available slot of the last update.
          (statuses last).earliestAvailableSlot (by decide) ≤ block.message.slot) ∧
        -- The search for the sampling columns of update `current` succeeds.
        BlockSources.withSampling config preset node
          ((metadatas current).custodyGroupCount (by decide)) sampleFuel = .ok adjust ∧
        -- The block has the requested root.
        SszType.hashTreeRoot block.message = .ok identifier.blockRoot ∧
        -- The store did not hold the block.
        ¬ before.blocks.contains identifier.blockRoot ∧
        -- The block carries at least one blob commitment.
        (block.message.body.blobKzgCommitments (by decide)).data.size ≠ 0 ∧
        -- The block handler, with the sampling requests added, accepts the block.
        before.onBlock config checks (adjust (sources identifier.blockRoot)) block = .ok after)
    -- The node holds each sidecar of a requested column from the sources that passes the checks.
    (kept : ∀ identifier ∈ request.data, ∀ sidecars,
      let root := identifier.blockRoot
      let commitments := (blocks root).message.body.blobKzgCommitments (by decide)
      (sources root).columns root = some sidecars →
      ∀ sidecar ∈ sidecars, sidecar.index ∈ identifier.columns.data →
        isDataColumnSidecarOfBlock preset sidecar root = true →
        verifyDataColumnSidecar preset config sidecar (fun _ => commitments) = true →
        verifyDataColumnSidecarKzgProofs (sources root).setup sidecar
          (fun _ => commitments) = true →
        ∀ entry, ResponseSidecar.ofColumn sidecar = .ok entry → entry ∈ held) :
    -- The answer holds one sidecar per requested column.
    (serveColumnsByRoot held request).length = request.columnCount := by
  refine length_serveColumnsByRoot_eq_iff.mpr fun identifier requested column member => ?_
  obtain ⟨current, sampleFuel, before, after, adjust, within, scope, selected, root, new, blobs,
    added⟩ := accepted identifier requested
  obtain ⟨_, search, _⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  -- The sampling columns of update `current` contain the custody columns of the last count.
  have covered : (metadatas last).custodyGroupCount (by decide) ≤
      samplingSize config ((metadatas current).custodyGroupCount (by decide)) := by
    rcases scope with fits | ⟨beforeNext, available⟩
    · exact UInt64.le_trans fits (samplesPerSlot_le_samplingSize _)
    rw [advertiseCustody_custodyGroupCount_eq_of_earliestAvailableSlot_le metadatas statuses slots
      requirements ordered updated within available beforeNext]
    exact le_samplingSize _
  have sampledColumn :=
    getCustodyColumns_mono covered custodied search column
      (wanted identifier requested column member)
  obtain ⟨sidecars, returned, all⟩ :=
    Store.onBlock_sampling_of_withSampling selected search (by decide) (by decide) root new blobs
      added
  obtain ⟨sidecar, mem, index, belongs, shape, proofs⟩ := all column sampledColumn
  obtain ⟨header, -⟩ := (Store.isDataColumnSidecarOfBlock_eq_true_iff_of_lt (by decide)).mp belongs
  -- The node reads the requested root and column from the sidecar.
  let entry : ResponseSidecar := {
    slot := (sidecar.signedBlockHeader (by decide)).message.slot
    blockRoot := identifier.blockRoot
    index := column
  }
  have read : ResponseSidecar.ofColumn sidecar = .ok entry := by
    have beforeGloas : ¬ Fork.glamsterdam ≤ .fusaka := by decide
    rw [ResponseSidecar.ofColumn_eq_ok_iff, dite_eq_right beforeGloas]
    exact ⟨identifier.blockRoot, header, by rw [index]⟩
  exact ⟨entry, kept identifier requested sidecars returned sidecar mem (index ▸ member) belongs
    shape proofs entry read, rfl, rfl⟩

end EthLib.Consensus.Proofs.ReqResp.ColumnServingCustody
