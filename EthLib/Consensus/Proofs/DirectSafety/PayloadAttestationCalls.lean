module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures

/-!
# The payload attestation calls of a run, as a list

From Gloas, the payload attestation calls of a run form a set: one call for each accepted check.

This module lists them by replaying each block of the run, and bounds the calls and their keys.

These are derived facts about the transition, not protocol rules.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Gloas, the call of the check of a payload attestation on a state, when its reads succeed.

The list holds at most that one call. -/
def payloadAttestationCall {fork : Fork} (config : Config) (gloas : .glamsterdam ≤ fork)
    (state : BeaconState preset fork) (attestation : PayloadAttestation preset) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  ((getIndexedPayloadAttestation config state gloas attestation).toOption.bind
    (indexedPayloadCall config state)).toList

/-- The payload attestation calls of a block, from the state before it.

From Gloas the block is replayed through its operations.

The payload attestations keep the state, so the fold restarts from the state after the operations.
-/
def blockPayloadAttestationCalls {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  if gloas : .glamsterdam ≤ fork then
    match stateBeforeOperations config checks engine before block with
    | .error _ => []
    | .ok input =>
      match processOperationsGloas config checks input block.body gloas
          before.latestBlockHeader.slot with
      | .error _ => []
      | .ok operated =>
        foldlMCollect (processPayloadAttestation config checks · gloas ·)
          (payloadAttestationCall config gloas) operated
          (block.body.payloadAttestations gloas).data.toList
  else []

/-- The payload attestation calls of a step: none for a slot, and those of its block for a block.
-/
def _root_.EthLib.Consensus.Step.payloadAttestationCallList {x y : ForkedBeaconState preset} :
    Step config checks x y → List (Array BLSPubkey × ByteArray × BLSSignature)
  | .slot _ => []
  | .block engine signed _ _ =>
    blockPayloadAttestationCalls config checks engine x.state signed.message

/-- The payload attestation calls of the steps of a run, in order. -/
def _root_.EthLib.Consensus.Run.payloadAttestationCallList {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  run.stepList Step.payloadAttestationCallList

/-- Each payload attestation call of a run is a call of its list.

The list is built by replaying each block of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_payloadAttestationCallList
    {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ payloadAttestationCalls run) : call ∈ run.payloadAttestationCallList := by
  obtain ⟨c, called⟩ := member
  refine Run.mem_stepList_of_contains _ c.member ?_
  simp only [Step.payloadAttestationCallList, blockPayloadAttestationCalls, c.gloas,
    ↓reduceDIte, c.stateBeforeOperations_eq, processOperationsGloas_eq_result c.operations,
    c.operations.result_eq_changed]
  -- The fold of the payload attestations reaches the state that the check reads.
  refine mem_foldlMCollect_of_visits c.visits ?_
  simp [payloadAttestationCall, c.indexedOk, Except.toOption, called]

/-- The payload attestation calls of a run are finite: its list holds them all. -/
theorem _root_.EthLib.Consensus.Run.payloadAttestationCalls_finite
    {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    (payloadAttestationCalls run).Finite :=
  run.payloadAttestationCallList.finite_toSet.subset fun _ member =>
    Run.mem_payloadAttestationCallList member

/-- A block gives at most one payload attestation call for each payload attestation it may hold. -/
theorem length_blockPayloadAttestationCalls_le {fork : Fork}
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    (blockPayloadAttestationCalls config checks engine before block).length ≤
      preset.MAX_PAYLOAD_ATTESTATIONS.toNat := by
  unfold blockPayloadAttestationCalls
  split
  · rename_i gloas
    split
    · simp
    split
    · simp
    refine Nat.le_trans (length_foldlMCollect_le (fun _ => 1) (fun _ _ => ?_) _ _) ?_
    · unfold payloadAttestationCall
      exact Option.length_toList_le
    · have count := (block.body.payloadAttestations gloas).bound
      rw [List.map_const', List.sum_replicate_nat, Array.length_toList]
      omega
  · simp

/-- A call of an indexed payload attestation holds at most one key for each seat of the committee.
-/
theorem keys_size_le_of_indexedPayloadCall {fork : Fork} {state : BeaconState preset fork}
    {indexed : IndexedPayloadAttestation preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (called : indexedPayloadCall config state indexed = some call) :
    call.1.size ≤ preset.PTC_SIZE.toNat := by
  obtain ⟨-, -, mapped, -, -, -⟩ := indexedPayloadCall_eq_some_iff.mp called
  have sized := (array_mapM_ok mapped).1
  have limit := indexed.attestingIndices.bound
  simp only [List.size_toArray, Array.length_toList] at sized
  omega

/-- Each payload attestation call of a block lists at most one key for each seat of the committee.
-/
theorem keys_size_le_of_mem_blockPayloadAttestationCalls {fork : Fork}
    {engine : ExecutionEngine preset fork} {before : BeaconState preset fork}
    {block : BeaconBlock preset fork} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ blockPayloadAttestationCalls config checks engine before block) :
    call.1.size ≤ preset.PTC_SIZE.toNat := by
  unfold blockPayloadAttestationCalls at member
  split at member
  · split at member
    · simp at member
    split at member
    · simp at member
    obtain ⟨state, attestation, -, inCall⟩ := exists_of_mem_foldlMCollect member
    simp only [payloadAttestationCall, Option.mem_toList, Option.bind_eq_some_iff] at inCall
    obtain ⟨indexed, -, called⟩ := inCall
    exact keys_size_le_of_indexedPayloadCall called
  · simp at member

/-- Each payload attestation call of a run lists at most one key for each seat of the committee.
-/
theorem _root_.EthLib.Consensus.Run.keys_size_le_of_mem_payloadAttestationCallList
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} {run : Run config checks first last}
      {call : Array BLSPubkey × ByteArray × BLSSignature},
      call ∈ run.payloadAttestationCallList → call.1.size ≤ preset.PTC_SIZE.toNat
  | _, _, _, member => by
    obtain ⟨_, _, step, -, inStep⟩ := Run.exists_of_mem_stepList _ member
    cases step with
    | slot _ => simp [Step.payloadAttestationCallList] at inStep
    | block engine signed _ _ => exact keys_size_le_of_mem_blockPayloadAttestationCalls inStep

/-- A run gives at most one payload attestation call for each payload attestation of a block. -/
theorem _root_.EthLib.Consensus.Run.length_payloadAttestationCallList_le
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} (run : Run config checks first last),
      run.payloadAttestationCallList.length ≤
        run.blockCount * preset.MAX_PAYLOAD_ATTESTATIONS.toNat
  | _, run => Run.length_stepList_le _ _ (fun _ => rfl) (fun engine signed _ _ =>
      length_blockPayloadAttestationCalls_le engine _ signed.message) run

end EthLib.Consensus.DirectSafety
