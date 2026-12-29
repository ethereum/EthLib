module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Execution

/-!
# Proofs: the execution payload of a block

The payload step runs from Bellatrix, and before Gloas.

A block passes it only when the execution layer accepts its payload request.

The state after the step differs from the state before only in the header of the latest payload.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- By default, the execution layer rejects a payload with a transaction of no bytes. -/
theorem verifyAndNotify_hasEmptyTransaction
    {isValidBlockHash notifyNewPayload : PayloadCheck preset fork}
    {isValidVersionedHashes : NewPayloadRequest preset fork → Bool}
    {request : NewPayloadRequest preset fork}
    (empty : request.executionPayload.hasEmptyTransaction = true) :
    verifyAndNotify isValidBlockHash isValidVersionedHashes notifyNewPayload request ≠
      .ok true := by
  unfold verifyAndNotify
  cases request.requestsList <;> simp [bind, Except.bind, pure, Except.pure, empty]

/-- By default, the execution layer accepts a request exactly when each of its checks passes. -/
theorem verifyAndNotify_ok_true_iff {isValidBlockHash notifyNewPayload : PayloadCheck preset fork}
    {isValidVersionedHashes : NewPayloadRequest preset fork → Bool}
    {request : NewPayloadRequest preset fork} :
    -- The execution layer accepts the request exactly when its checks pass.
    verifyAndNotify isValidBlockHash isValidVersionedHashes notifyNewPayload request = .ok true ↔
      -- The list of execution requests of the request reads as `requests`.
      ∃ requests, request.requestsList = .ok requests ∧
        -- The payload holds no empty transaction.
        request.executionPayload.hasEmptyTransaction = false ∧
        -- The block hash of the payload is valid.
        isValidBlockHash request.executionPayload request.parentBeaconBlockRoot requests ∧
        -- From Deneb, the versioned hashes are valid.
        (.dencun ≤ fork → isValidVersionedHashes request) ∧
        -- The notification of the new payload succeeds.
        notifyNewPayload request.executionPayload request.parentBeaconBlockRoot requests := by
  unfold verifyAndNotify
  cases h : request.requestsList with
  | error e => simp [bind, Except.bind]
  | ok requests =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨empty, hash⟩, hashes⟩, notified⟩
      exact ⟨requests, rfl, empty, hash, fun deneb => hashes.resolve_left (by
        exact Nat.not_lt_of_le deneb), notified⟩
    · rintro ⟨_, found, empty, hash, hashes, notified⟩
      cases found
      refine ⟨⟨⟨empty, hash⟩, ?_⟩, notified⟩
      by_cases deneb : .dencun ≤ fork
      · exact .inr (hashes deneb)
      · exact .inl (Nat.lt_of_not_le deneb)

/-- A payload request has given request lists exactly when, from Electra, its requests give them.

Before Electra it has the only value of their type. -/
theorem NewPayloadRequest.requestsList_eq_ok_iff {request : NewPayloadRequest preset fork}
    {requests : Since .pectra fork (List ByteArray)} :
    request.requestsList = .ok requests ↔
      ∀ electra : .pectra ≤ fork,
        getExecutionRequestsList (request.executionRequests electra) = .ok (requests electra) := by
  unfold NewPayloadRequest.requestsList
  split
  · rename_i electra
    cases listed : getExecutionRequestsList (request.executionRequests electra) with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff]
      intro found
      cases listed.symm.trans (found electra)
    | ok lists =>
      simp only [bind, Except.bind, pure, Except.pure]
      constructor
      · intro same later
        rw [← (Except.ok.inj same : (fun _ => lists) = requests)]
        exact listed
      · intro found
        refine congrArg Except.ok (funext fun later => ?_)
        exact Except.ok.inj (listed.symm.trans (found later))
  · rename_i electra
    simp only [pure, Except.pure]
    exact ⟨fun _ later => absurd later electra,
      fun _ => congrArg Except.ok (funext fun later => absurd later electra)⟩

/-- The default answer is the answer of an execution layer that does not change it. -/
theorem ExecutionEngine.verifyAndNotifyNewPayload_default
    (isValidBlockHash notifyNewPayload : PayloadCheck preset fork)
    (isValidVersionedHashes : NewPayloadRequest preset fork → Bool) :
    ({ isValidBlockHash, isValidVersionedHashes, notifyNewPayload } :
      ExecutionEngine preset fork).verifyAndNotifyNewPayload =
      verifyAndNotify isValidBlockHash isValidVersionedHashes notifyNewPayload :=
  rfl

/-- What a payload step that succeeds has checked, and the state it gives.

The execution layer accepted the payload request of the block.

The state after is the state before with the header of the payload as the latest one. -/
theorem processExecutionPayload_ok {config : Config} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after) :
    engine.verifyAndNotifyNewPayload (body.newPayloadRequest state bellatrix) = .ok true ∧
      ∃ header, (body.executionPayload bellatrix).header = .ok header ∧
        after = { state with latestExecutionPayloadHeader := fun _ => header } := by
  unfold processExecutionPayload at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid, accepted, _, isTrue, header, made, result⟩ :=
    computed
  subst isTrue
  exact ⟨accepted, header, made, (Except.ok.inj result).symm⟩

/-- The payload step leaves the block hash of the payload in the latest header. -/
theorem processExecutionPayload_blockHash {config : Config} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after) :
    (after.latestExecutionPayloadHeader bellatrix).blockHash =
      (body.executionPayload bellatrix).blockHash := by
  obtain ⟨-, header, made, rfl⟩ := processExecutionPayload_ok computed
  unfold ExecutionPayload.header at made
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp made
  dsimp only at rest
  split at rest
  · obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
    cases rest
    rfl
  · cases rest
    rfl

/-- Once the merge is complete, and always from Capella, an accepted payload extends the latest. -/
theorem processExecutionPayload_parentHash {config : Config} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after)
    (extends_ : .shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true) :
    (body.executionPayload bellatrix).parentHash =
      (state.latestExecutionPayloadHeader bellatrix).blockHash := by
  unfold processExecutionPayload at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, parent, _⟩ := computed
  exact parent extends_

/-- An accepted payload reads the RANDAO mix of the current epoch and carries the slot's time. -/
theorem processExecutionPayload_randao_time {config : Config}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after) :
    getRandaoMix state (getCurrentEpoch state) = .ok (body.executionPayload bellatrix).prevRandao ∧
      computeTimeAtSlot config state.genesisTime state.slot =
        .ok (body.executionPayload bellatrix).timestamp := by
  unfold processExecutionPayload at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith] at computed
  obtain ⟨_, _, mix, mixOk, _, isMix, time, timeOk, _, isTime, _⟩ := computed
  subst isMix isTime
  exact ⟨mixOk, mapError_ok_iff.mp timeOk⟩

/-- A block whose payload step succeeds commits to at most as many blobs as the state allows.

Before Deneb a block commits to no blob. -/
theorem processExecutionPayload_blobCommitments {config : Config}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionPayload config engine state body bellatrix = .ok after) :
    (body.blobCommitments bellatrix).size ≤ (maxBlobsPerBlock config state).toNat := by
  unfold processExecutionPayload at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  -- The blob check comes after the checks of the parent, the mix and the time.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, blobs, -⟩ := computed
  exact blobs

/-- An execution layer that rejects every request makes every payload step fail. -/
theorem processExecutionPayload_constant_false {config : Config}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} :
    processExecutionPayload config (.constant false) state body bellatrix ≠ .ok after := fun ok =>
  nomatch (processExecutionPayload_ok ok).1

end EthLib.Consensus
