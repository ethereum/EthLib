module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures
import EthLib.Consensus.Proofs.Containers.Attestation

/-!
# The aggregate calls of a run, as a list

The aggregate calls of a run form a set: one call for each accepted check of an indexed attestation.

This module lists them by replaying each block of the run, and bounds the calls and their keys.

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

/-- The calls of two runs in sequence are the calls of each, in order. -/
theorem _root_.EthLib.Consensus.Run.aggregateCallList_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).aggregateCallList = pre.aggregateCallList ++ tail.aggregateCallList := by
  induction tail with
  | nil => simp [Run.append, Run.aggregateCallList]
  | snoc tail step ih => simp [Run.append, Run.aggregateCallList, ih]

/-- The calls of a step that a run contains are calls of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_aggregateCallList_of_contains
    {first last before after : ForkedBeaconState preset} {run : Run config checks first last}
    {step : Step config checks before after} (member : run.Contains step)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (inStep : call ∈ step.aggregateCallList) :
    call ∈ run.aggregateCallList := by
  induction member with
  | last pre step => exact List.mem_append_right _ inStep
  | earlier member next ih => exact List.mem_append_left _ (ih inStep)

/-- A check of an indexed attestation by the operations of a block is a call of the block. -/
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

The list is built by replaying each block of the run. -/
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

/-- The aggregate calls of a run are finite: its list holds them all. -/
theorem _root_.EthLib.Consensus.Run.aggregateCalls_finite {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : (aggregateCalls run).Finite :=
  run.aggregateCallList.finite_toSet.subset fun _ member => Run.mem_aggregateCallList member

/-- A bound on the calls that a block gives, at any fork.

A block gives two calls for each attester slashing and one for each attestation. -/
def _root_.EthLib.Consensus.Preset.largestAggregateCallsPerBlock (preset : Preset) : Nat :=
  max (2 * preset.MAX_ATTESTER_SLASHINGS.toNat + preset.MAX_ATTESTATIONS.toNat)
    (2 * preset.MAX_ATTESTER_SLASHINGS_ELECTRA.toNat + preset.MAX_ATTESTATIONS_ELECTRA.toNat)

/-- A bound on the validators that an indexed attestation lists, at any fork. -/
def _root_.EthLib.Consensus.Preset.largestAttesters (preset : Preset) : Nat :=
  max preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
    (preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)

/-- A call of an indexed attestation holds at most the bound on its validators as keys. -/
theorem keys_size_le_of_indexedCall {fork : Fork} {state : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (called : indexedCall config state indexed = some call) :
    call.1.size ≤ preset.largestAttesters := by
  unfold indexedCall at called
  simp only [Option.bind_eq_some_iff, Option.some.injEq, bind, pure] at called
  obtain ⟨keys, keysOk, -, -, -, -, rfl⟩ := called
  revert keysOk
  cases mapped : (indexed.attestingIndices.data.toList.toArray.mapM fun index =>
      (liftAccessor (getValidator state index)).bind fun v => Except.pure v.pubkey) with
  | error e => simp [Except.toOption]
  | ok ks =>
    simp only [Except.toOption, Option.some.injEq]
    rintro rfl
    have sized := (array_mapM_ok mapped).1
    have limit := indexed.attestingIndices.size_le_limit
    simp only [List.size_toArray, Array.length_toList] at sized
    unfold Preset.largestAttesters
    by_cases electra : Fork.pectra ≤ fork
    · have bound := maxAttesters_of_le (preset := preset) electra
      omega
    · have bound := maxAttesters_of_lt (preset := preset) (Nat.lt_of_not_le electra)
      omega

/-- Each call of a block lists at most the bound on the validators of an attestation. -/
theorem keys_size_le_of_mem_blockAggregateCalls {fork : Fork}
    {engine : ExecutionEngine preset fork} {before : BeaconState preset fork}
    {block : BeaconBlock preset fork} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ blockAggregateCalls config checks engine before block) :
    call.1.size ≤ preset.largestAttesters := by
  unfold blockAggregateCalls at member
  split at member
  · simp at member
  split at member
  · simp at member
  rcases List.mem_append.mp member with slashing | attestation
  · obtain ⟨state, slashing, -, inCalls⟩ := exists_of_mem_foldlMCollect slashing
    rcases List.mem_append.mp inCalls with first | second
    · exact keys_size_le_of_indexedCall (Option.mem_toList.mp first)
    · exact keys_size_le_of_indexedCall (Option.mem_toList.mp second)
  · split at attestation
    · simp at attestation
    obtain ⟨state, attestation, -, inCall⟩ := exists_of_mem_foldlMCollect attestation
    unfold attestationCall at inCall
    simp only [Option.mem_toList, Option.bind_eq_some_iff, bind] at inCall
    obtain ⟨_, -, _, -, called⟩ := inCall
    exact keys_size_le_of_indexedCall called

/-- A block gives at most the bound on the calls of a block. -/
theorem length_blockAggregateCalls_le {fork : Fork}
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    (blockAggregateCalls config checks engine before block).length ≤
      preset.largestAggregateCallsPerBlock := by
  -- Two calls for each attester slashing, and one for each attestation.
  have slashings := length_foldlMCollect_le
    (g := processAttesterSlashing (preset := preset) (fork := fork) config checks)
    (c := slashingCalls config) (fun _ => 2) (fun state slashing => by
      unfold slashingCalls
      cases indexedCall config state slashing.attestation1 <;>
        cases indexedCall config state slashing.attestation2 <;> simp)
  have attestations := length_foldlMCollect_le
    (g := (processAttestation config checks · before.latestBlockHeader.slot ·))
    (c := attestationCall (preset := preset) (fork := fork) config checks
      before.latestBlockHeader.slot) (fun _ => 1)
    (fun _ _ => by unfold attestationCall; split <;> simp [Option.length_toList_le])
  -- The block limits of its fork give at most the bound.
  have limit : 2 * block.body.attesterSlashings.data.size + block.body.attestations.data.size ≤
      preset.largestAggregateCallsPerBlock := by
    have slashingCount := block.body.attesterSlashings.size_le_limit
    have attestationCount := block.body.attestations.size_le_limit
    unfold Preset.largestAggregateCallsPerBlock
    simp only [parameters] at slashingCount attestationCount
    by_cases electra : Fork.pectra ≤ fork <;>
      simp only [electra, ↓reduceIte] at slashingCount attestationCount <;> omega
  simp only [List.map_const', List.sum_replicate_nat]
    at slashings attestations
  unfold blockAggregateCalls
  split
  · simp
  split
  · simp
  rename_i proposersDone _
  rw [List.length_append]
  have s := slashings proposersDone block.body.attesterSlashings.data.toList
  simp only [Array.length_toList] at s
  split
  · simp only [List.length_nil]
    omega
  · rename_i slashingsDone _
    have a := attestations slashingsDone block.body.attestations.data.toList
    simp only [Array.length_toList] at a
    omega

/-- Each call of a run lists at most the bound on the validators of an attestation. -/
theorem _root_.EthLib.Consensus.Run.keys_size_le_of_mem_aggregateCallList
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} {run : Run config checks first last}
      {call : Array BLSPubkey × ByteArray × BLSSignature},
      call ∈ run.aggregateCallList → call.1.size ≤ preset.largestAttesters
  | _, .nil, _, member => by simp [Run.aggregateCallList] at member
  | _, .snoc pre step, _, member => by
    rcases List.mem_append.mp member with earlier | last
    · exact Run.keys_size_le_of_mem_aggregateCallList earlier
    · cases step with
      | slot _ => simp [Step.aggregateCallList] at last
      | block engine signed _ _ => exact keys_size_le_of_mem_blockAggregateCalls last

/-- A run gives at most the bound on the calls of a block, for each of its blocks. -/
theorem _root_.EthLib.Consensus.Run.length_aggregateCallList_le
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} (run : Run config checks first last),
      run.aggregateCallList.length ≤ run.blockCount * preset.largestAggregateCallsPerBlock
  | _, .nil => by simp [Run.aggregateCallList]
  | _, .snoc pre step => by
    have earlier := Run.length_aggregateCallList_le pre
    cases step with
    | slot _ => simpa [Run.aggregateCallList, Step.aggregateCallList, Run.blockCount] using earlier
    | @block _ before _ engine signed _ _ =>
      have this := length_blockAggregateCalls_le (config := config) (checks := checks) engine
        before signed.message
      simp only [Run.aggregateCallList, Step.aggregateCallList, Run.blockCount,
        List.length_append, Nat.succ_mul]
      omega

/-- The calls of a run list at most the bound on the validators of an attestation, per call.

The count takes each key every time a call lists it. -/
theorem _root_.EthLib.Consensus.Run.keyCount_aggregateCallList_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last) :
    (run.aggregateCallList.map fun call => call.1.size).sum ≤
      run.aggregateCallList.length * preset.largestAttesters :=
  sum_map_le fun _ member => run.keys_size_le_of_mem_aggregateCallList member

end EthLib.Consensus.DirectSafety
