module

public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Fork choice with the sampling columns of a node

Adding the sampling columns succeeds exactly when their search does, and keeps every other request.

A handler that accepts data with blobs under these requests has a valid sidecar per custody column.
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

/-- For every root, the adjusted source requests all the columns that the node selected. -/
theorem BlockSources.samplingColumns_subset_of_withSampling
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    {columns : List ColumnIndex}
    (computed : getSamplingColumns config preset nodeId count fuel = .ok columns)
    (sources : BlockSources preset fork) (root : Root) :
    ∀ column ∈ columns, column ∈ (adjust sources).sampled root := by
  obtain ⟨other, found, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  rw [computed, Except.ok.injEq] at found
  subst other
  exact fun _ member => List.mem_append_left _ member

namespace Store

variable {store : Store preset fork} {sources : BlockSources preset fork}
  {checks : SignatureChecks} {after : Store preset fork}

/-- At Fulu, a node that accepts a new block with blobs has a valid sidecar per custody column.

The minimum sample count must be below the number of custody groups.

Then the fuel of the sampling search also finds the custody columns. -/
theorem onBlock_custody_of_withSampling
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    (fewer : config.SAMPLES_PER_SLOT < config.NUMBER_OF_CUSTODY_GROUPS)
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (added : store.onBlock config checks (adjust sources) signed = .ok after) :
    ∃ custody, getCustodyColumns config preset nodeId count fuel = .ok custody ∧
      ∃ sidecars, sources.columns blockRoot = some sidecars ∧
        ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar blockRoot = true ∧
          verifyDataColumnSidecar preset config sidecar
              (fun _ => signed.message.body.blobKzgCommitments
                ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => signed.message.body.blobKzgCommitments
                ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  obtain ⟨columns, computed, same⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  have covers := BlockSources.samplingColumns_subset_of_withSampling selected computed sources
  obtain ⟨custody, custodied⟩ := exists_getCustodyColumns_eq_ok_of_getSamplingColumns fewer computed
  have available := onBlock_custody
    fulu before root new blobs custodied computed (covers blockRoot) added
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  subst adjust
  exact ⟨custody, custodied, available⟩

/-- From Gloas, a node that accepts an envelope whose bid has blobs has each custody column valid.

The minimum sample count must be below the number of custody groups.

Then the fuel of the sampling search also finds the custody columns. -/
theorem onExecutionPayloadEnvelope_custody_of_withSampling
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    (fewer : config.SAMPLES_PER_SLOT < config.NUMBER_OF_CUSTODY_GROUPS)
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (accepted : store.onExecutionPayloadEnvelope config checks (adjust sources) gloas signed =
      .ok after) :
    ∃ custody, getCustodyColumns config preset nodeId count fuel = .ok custody ∧
      ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
        ∀ column ∈ custody, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
          verifyDataColumnSidecar preset config sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
            verifyDataColumnSidecarKzgProofs sources.setup sidecar
              (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨columns, computed, same⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  have covers := BlockSources.samplingColumns_subset_of_withSampling selected computed sources
  obtain ⟨custody, custodied⟩ := exists_getCustodyColumns_eq_ok_of_getSamplingColumns fewer computed
  have available := onExecutionPayloadEnvelope_custody
    found blobs custodied computed (covers signed.message.beaconBlockRoot) accepted
  -- Adding the columns changes only the requests, so the sidecars and the setup stay the same.
  subst adjust
  exact ⟨custody, custodied, available⟩

end Store

end EthLib.Consensus
