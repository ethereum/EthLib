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

variable {store : Store preset fork} {sources : BlockSources preset fork}
  {checks : SignatureChecks} {after : Store preset fork} {columns : List ColumnIndex}

/-- At Fulu, an accepted new block with blobs has a valid sidecar per sampling column.

Each custody column that its search finds is among them, so it is covered too.

The sidecars come from the source before the node adds its requests. -/
theorem onBlock_sampling_of_withSampling
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (added : store.onBlock config checks (adjust sources) signed = .ok after) :
    ∃ sidecars, sources.columns blockRoot = some sidecars ∧
      ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
        verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  obtain ⟨other, found, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  rw [computed, Except.ok.injEq] at found
  subst other
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  obtain ⟨sidecars, returned, all⟩ := onBlock_sampled fulu before root new blobs added
  exact ⟨sidecars, returned, fun column member => all column (List.mem_append_left _ member)⟩

/-- From Gloas, an accepted envelope whose bid has blobs has a valid sidecar per sampling column.

The bid is the one in the stored state of the block of the envelope.

Each custody column that its search finds is among them, so it is covered too.

The sidecars come from the source before the node adds its requests. -/
theorem onExecutionPayloadEnvelope_sampling_of_withSampling
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (accepted : store.onExecutionPayloadEnvelope config checks (adjust sources) gloas signed =
      .ok after) :
    ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
      ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
        verifyDataColumnSidecar preset config sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨other, selection, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  rw [computed, Except.ok.injEq] at selection
  subst other
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  obtain ⟨sidecars, returned, all⟩ := onExecutionPayloadEnvelope_sampled found blobs accepted
  exact ⟨sidecars, returned, fun column member => all column (List.mem_append_left _ member)⟩

end Store

end EthLib.Consensus
