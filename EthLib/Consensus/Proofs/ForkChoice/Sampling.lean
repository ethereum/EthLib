module

public import EthLib.Consensus.ForkChoice.Sampling
public import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Fork choice with the sampling columns of a node

For a new block or payload with blobs, acceptance requires a valid sidecar per selected column.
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

/-- The selection fails exactly when the search fails, with the same error. -/
theorem BlockSources.withSampling_eq_error_iff {error : CustodyError} :
    BlockSources.withSampling (fork := fork) config preset nodeId count fuel = .error error ↔
      getSamplingColumns config preset nodeId count fuel = .error error := by
  unfold BlockSources.withSampling
  cases getSamplingColumns config preset nodeId count fuel <;> simp [bind, Except.bind,
    pure, Except.pure]

namespace Store

variable {store after : Store preset fork} {checks : SignatureChecks}
  {sources : BlockSources preset fork}

/-- At Fulu, a new block with blobs that the node accepts has every selected column, each valid. -/
theorem onBlock_samplingColumns {signed : SignedBeaconBlock preset fork} {root : Root}
    (fulu : .fusaka ≤ fork) (before : fork < .glamsterdam)
    (hashed : SszType.hashTreeRoot signed.message = .ok root)
    (new : ¬ store.blocks.contains root)
    (blobs : (signed.message.body.blobKzgCommitments
      ⟨Nat.le_trans (by decide) fulu, before⟩).data.size ≠ 0)
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (added : store.onBlock config checks (adjust sources) signed = .ok after) :
    ∃ columns, getSamplingColumns config preset nodeId count fuel = .ok columns ∧
      ∃ sidecars, sources.columns root = some sidecars ∧
        ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar root = true ∧
          verifyDataColumnSidecar preset config sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => signed.message.body.blobKzgCommitments
              ⟨Nat.le_trans (by decide) fulu, before⟩) = true := by
  obtain ⟨columns, computed, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  obtain ⟨sidecars, found, all⟩ := onBlock_sampled fulu before hashed new blobs added
  exact ⟨columns, computed, sidecars, found,
    fun column member => all column (List.mem_append_left _ member)⟩

/-- From Gloas, acceptance of a new payload with blobs gives each selected column, valid. -/
theorem onExecutionPayloadEnvelope_samplingColumns {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {state : BeaconState preset fork}
    (fresh : .hegota ≤ fork →
      store.isPayloadVerified gloas signed.message.beaconBlockRoot = false)
    (found : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    (blobs : (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≠ 0)
    (selected : BlockSources.withSampling config preset nodeId count fuel = .ok adjust)
    (accepted : store.onExecutionPayloadEnvelope config checks (adjust sources) gloas signed =
      .ok after) :
    ∃ columns, getSamplingColumns config preset nodeId count fuel = .ok columns ∧
      ∃ sidecars, sources.columns signed.message.beaconBlockRoot = some sidecars ∧
        ∀ column ∈ columns, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
          isDataColumnSidecarOfBlock preset sidecar signed.message.beaconBlockRoot = true ∧
          verifyDataColumnSidecar preset config sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar
            (fun _ => (state.latestExecutionPayloadBid gloas).blobKzgCommitments) = true := by
  obtain ⟨columns, computed, rfl⟩ := BlockSources.withSampling_eq_ok_iff.mp selected
  obtain ⟨sidecars, returned, all⟩ := onExecutionPayloadEnvelope_sampled fresh found blobs accepted
  exact ⟨columns, computed, sidecars, returned,
    fun column member => all column (List.mem_append_left _ member)⟩

end Store

end EthLib.Consensus
