module

public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Fork choice with the sampling columns of a node

Adding the sampling columns succeeds exactly when their search does, and keeps every other request.

The node then requests each sampling column for every root.

A handler that then accepts data with blobs has a valid sidecar for each of those columns.
-/

public section

namespace EthLib.Consensus

open Base DataAvailability Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {nodeId : NodeID}
  {count : UInt64} {fuel : Nat} {adjust : BlockSources preset fork → BlockSources preset fork}

/-- The selection succeeds exactly when the search does.

For each root, the node then requests its selection followed by the original requests. -/
theorem BlockSources.withSampling_eq_ok_iff :
    BlockSources.withSampling config preset nodeId count fuel = .ok adjust ↔
      ∃ columns, getSamplingColumns config preset nodeId count fuel = .ok columns ∧
        adjust = fun sources =>
          { sources with sampled := fun root => columns ++ sources.sampled root } := by
  simp only [BlockSources.withSampling, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    eq_comm (a := adjust)]

/-- After the selection, the node requests each sampling column for every root. -/
theorem BlockSources.mem_sampled_of_withSampling {columns : List ColumnIndex}
    {sources : BlockSources preset fork} {root : Root} {column : ColumnIndex}
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    (member : column ∈ columns) : column ∈ (adjust sources).sampled root := by
  obtain ⟨other, found, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  rw [computed, Except.ok.injEq] at found
  subst other
  exact List.mem_append_left _ member

namespace Store

variable {store : Store preset} {sources : BlockSources preset fork}
  {checks : SignatureChecks} {after : Store preset} {columns : List ColumnIndex}

/-- At Fulu, an accepted new block with blobs has a valid sidecar per sampling column. -/
theorem onBlock_sampling_of_withSampling
    -- The signed block and its root.
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    -- Adding the sampling columns to the requests succeeds, as `adjust`.
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    -- The search gives the sampling columns `columns`.
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block carries at least one blob commitment.
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    -- The block handler, with the requests of the node added, accepts the block.
    (added : store.onBlock config checks (adjust sources) signed = .ok after) :
    -- The source, before the node adds its requests, returns the sidecars `sidecars` for the root.
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      -- For each sampling column, one of those sidecars has that column as its index.
      ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- That sidecar belongs to the block.
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        -- It has a valid shape for the blob commitments of the block.
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          -- Its cells match those commitments by their proofs, under the setup of the source.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  obtain ⟨_, _, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  obtain ⟨sidecars, returned, all⟩ := onBlock_sampled fulu before root new blobs added
  -- The sampling columns hold each custody column that the search finds, so those are covered too.
  exact ⟨sidecars, returned, fun column member =>
    all column (BlockSources.mem_sampled_of_withSampling selected computed member)⟩

/-- From Gloas, an accepted envelope whose bid has blobs has a valid sidecar per sampling column. -/
theorem onExecutionPayloadEnvelope_sampling_of_withSampling
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The signed envelope and the stored state of its block.
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    -- Adding the sampling columns to the requests succeeds, as `adjust`.
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    -- The search gives the sampling columns `columns`.
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    -- The store holds the state `state` of the block of the envelope, at the fork `fork`.
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The latest bid in that state carries at least one blob commitment.
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    -- The envelope handler, with the requests of the node added, accepts the envelope.
    (accepted : store.onExecutionPayloadEnvelope config checks (adjust sources) gloas signed =
      .ok after) :
    -- The source, before the node adds its requests, returns the sidecars `sidecars` for the block.
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      -- For each sampling column, one of those sidecars has that column as its index.
      ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        -- That sidecar belongs to the block of the envelope.
        isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
        -- It has a valid shape for the blob commitments of the bid.
        verifyDataColumnSidecar preset config sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
          -- Its cells match those commitments by their proofs, under the setup of the source.
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  obtain ⟨_, _, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  obtain ⟨sidecars, returned, all⟩ := onExecutionPayloadEnvelope_sampled found blobs accepted
  -- The sampling columns hold each custody column that the search finds, so those are covered too.
  exact ⟨sidecars, returned, fun column member =>
    all column (BlockSources.mem_sampled_of_withSampling selected computed member)⟩

end Store

end EthLib.Consensus
