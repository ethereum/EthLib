module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures

/-!
# The aggregate calls of a run, as a list

The aggregate calls of a run form a set: one call for each accepted check of an indexed attestation.

This module builds a list of calls by replaying each block of the run up to its operations.

It walks the attester slashings, both sides of each, then the attestations, in operation order.

These are derived facts about the transition, not protocol rules.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The call of a check of an indexed attestation on a state, when each of its reads succeeds.

It holds the keys that the check reads, the signing root as bytes, and the signature. -/
def indexedCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (indexed : IndexedAttestation preset fork) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  let keys ← (indexed.attestingIndices.data.toList.toArray.mapM fun index => do
    return (← liftAccessor (getValidator state index)).pubkey).toOption
  let domain ← (getDomain config state DOMAIN_BEACON_ATTESTER
    (some indexed.data.target.epoch)).toOption
  let root ← (computeSigningRoot indexed.data domain).toOption
  return (keys, bytesOfVector root, indexed.signature)

/-- The calls of both sides of an attester slashing, checked on the state before it. -/
def slashingCalls {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (slashing : AttesterSlashing preset fork) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  (indexedCall config state slashing.attestation1).toList ++
    (indexedCall config state slashing.attestation2).toList

/-- The call of an attestation, checked where the attestation step checks it.

From Altair that is the state before the attestation.

Before Altair it is the state that the attestation step returns. -/
def attestationCall {fork : Fork} (config : Config) (checks : SignatureChecks)
    (parentSlot : Slot) (state : BeaconState preset fork) (attestation : Attestation preset fork) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  let checked : Option (BeaconState preset fork) :=
    if .altair ≤ fork then some state
    else (processAttestation config checks state parentSlot attestation).toOption
  (do
    let checked ← checked
    let indexed ← (getIndexedAttestation checked attestation).toOption
    indexedCall config checked indexed).toList

/-- The aggregate calls of a block, from the state before it.

The block is replayed up to its operations, then through its proposer slashings.

Its attester slashings, then its attestations, give their calls in operation order. -/
def blockAggregateCalls {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  match stateBeforeOperations config checks engine before block with
  | .error _ => []
  | .ok input =>
    match block.body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) input with
    | .error _ => []
    | .ok proposersDone =>
      foldlMCollect (processAttesterSlashing config checks) (slashingCalls config)
        proposersDone block.body.attesterSlashings.data.toList ++
      match block.body.attesterSlashings.data.toList.foldlM
          (processAttesterSlashing config checks) proposersDone with
      | .error _ => []
      | .ok slashingsDone =>
        foldlMCollect (processAttestation config checks · before.latestBlockHeader.slot ·)
          (attestationCall config checks before.latestBlockHeader.slot) slashingsDone
          block.body.attestations.data.toList

/-- The aggregate calls of a step: none for a slot, and those of its block for a block. -/
def _root_.EthLib.Consensus.Step.aggregateCallList {x y : ForkedBeaconState preset} :
    Step config checks x y → List (Array BLSPubkey × ByteArray × BLSSignature)
  | .slot _ => []
  | .block engine signed _ _ => blockAggregateCalls config checks engine x.state signed.message

/-- The aggregate calls of the steps of a run, in order. -/
def _root_.EthLib.Consensus.Run.aggregateCallList {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last →
      List (Array BLSPubkey × ByteArray × BLSSignature)
  | _, .nil => []
  | _, .snoc pre step => pre.aggregateCallList ++ step.aggregateCallList

/-- The calls of a step that a run contains are calls of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_aggregateCallList_of_contains
    {first last before after : ForkedBeaconState preset} {run : Run config checks first last}
    {step : Step config checks before after} (member : run.Contains step)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (inStep : call ∈ step.aggregateCallList) :
    call ∈ run.aggregateCallList := by
  induction member with
  | last pre step => exact List.mem_append_right _ inStep
  | earlier member next ih => exact List.mem_append_left _ (ih inStep)

/-- A check of a block at the place that `AttestationSite` gives is a call of the block. -/
theorem mem_blockAggregateCalls_of_site {fork : Fork} {engine : ExecutionEngine preset fork}
    {before input checked : BeaconState preset fork} {block : BeaconBlock preset fork}
    {indexed : IndexedAttestation preset fork}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (inputOk : stateBeforeOperations config checks engine before block = .ok input)
    (site : AttestationSite config checks input block.body before.latestBlockHeader.slot checked
      indexed)
    (called : indexedCall config checked indexed = some call) :
    call ∈ blockAggregateCalls config checks engine before block := by
  simp only [blockAggregateCalls, inputOk]
  cases site with
  | slashing split proposers earlier processed which =>
    simp only [proposers]
    refine List.mem_append_left _ (mem_foldlMCollect_of_visits ⟨_, _, split, earlier⟩ ?_)
    rcases which with rfl | rfl <;> simp [slashingCalls, called]
  | attestation split proposers slashings earlier processed indexedOk =>
    simp only [proposers, slashings]
    refine List.mem_append_right _ (mem_foldlMCollect_of_visits ⟨_, _, split, earlier⟩ ?_)
    unfold attestationCall
    by_cases altair : Fork.altair ≤ fork
    · simp only [altair, ↓reduceIte] at called indexedOk ⊢
      simp [indexedOk, called, Except.toOption]
    · simp only [altair, ↓reduceIte] at called indexedOk ⊢
      simp [processed, indexedOk, called, Except.toOption]

/-- Each aggregate call of a run is a call of its list.

The list is built by replaying each block of the run, so the set of calls is finite. -/
theorem _root_.EthLib.Consensus.Run.mem_aggregateCallList {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ aggregateCalls run) : call ∈ run.aggregateCallList := by
  obtain ⟨key, c, domain, root, keysOk, domainOk, rootOk, callEq⟩ := member
  -- The check's reads all succeed, so its call is the call of its indexed attestation there.
  have called : indexedCall config c.checked c.indexed = some call := by
    obtain ⟨keys, rest⟩ := call
    simp only at keysOk callEq
    subst callEq
    unfold indexedCall
    rw [keysOk, domainOk]
    simp [Except.toOption, rootOk]
  refine Run.mem_aggregateCallList_of_contains c.member ?_
  -- The replay of the block reaches the state at which its operations start.
  obtain ⟨inputRun, inputEq⟩ := c.started.exists_run
  have inputOk := stateBeforeOperations_eq_result inputRun
  rw [← inputEq] at inputOk
  exact mem_blockAggregateCalls_of_site inputOk c.site called

end EthLib.Consensus.DirectSafety
