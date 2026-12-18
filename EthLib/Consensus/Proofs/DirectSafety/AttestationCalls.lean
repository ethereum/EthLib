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

/-- The calls of both sides of an attester slashing, checked on the state before it. -/
def slashingCalls {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (slashing : AttesterSlashing preset fork) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  -- Only before PQ do the attestations carry BLS signatures.
  if before : fork < .pq then
    (indexedCall config state slashing.attestation1 before).toList ++
      (indexedCall config state slashing.attestation2 before).toList
  else []

/-- The call of an attestation, checked where the attestation step checks it.

From Altair that is the state before the attestation.

Before Altair it is the state that the attestation step returns. -/
def attestationCall {fork : Fork} (config : Config) (checks : SignatureChecks)
    (parentSlot : Slot) (state : BeaconState preset fork) (attestation : Attestation preset fork) :
    List (Array BLSPubkey × ByteArray × BLSSignature) :=
  let checked : Option (BeaconState preset fork) :=
    if .altair ≤ fork then some state
    else (processAttestation config checks state parentSlot attestation).toOption
  -- Only before PQ does the attestation carry a BLS signature.
  if before : fork < .pq then
    (do
      let checked ← checked
      let indexed ← (getIndexedAttestation config checked attestation (.absent before)).toOption
      indexedCall config checked indexed before).toList
  else []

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
def _root_.EthLib.Consensus.Run.aggregateCallList {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  run.stepList Step.aggregateCallList

/-- The calls of two runs in sequence are the calls of each, in order. -/
theorem _root_.EthLib.Consensus.Run.aggregateCallList_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).aggregateCallList = pre.aggregateCallList ++ tail.aggregateCallList :=
  Run.stepList_append _ pre tail

/-- The calls of a step that a run contains are calls of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_aggregateCallList_of_contains
    {first last before after : ForkedBeaconState preset} {run : Run config checks first last}
    {step : Step config checks before after} (member : run.Contains step)
    {call : Array BLSPubkey × ByteArray × BLSSignature} (inStep : call ∈ step.aggregateCallList) :
    call ∈ run.aggregateCallList :=
  Run.mem_stepList_of_contains _ member inStep

/-- A check of an indexed attestation by the operations of a block is a call of the block. -/
theorem mem_blockAggregateCalls_of_site
    -- The block, the states around its operations, the indexed attestation and its call.
    {fork : Fork} {engine : ExecutionEngine preset fork}
    {before input checked : BeaconState preset fork} {block : BeaconBlock preset fork}
    {indexed : IndexedAttestation preset fork}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- Replaying the block on `before` up to its operations gives the state `input`.
    (inputOk : stateBeforeOperations config checks engine before block = .ok input)
    -- An operation of the block checks `indexed` on the state `checked`.
    (site : AttestationSite config checks input block.body before.latestBlockHeader.slot checked
      indexed)
    -- The fork is before PQ.
    (bls : fork < .pq)
    -- Each read of that check on `checked` succeeds, with the call `call`.
    (called : indexedCall config checked indexed bls = some call) :
    -- The call is among the aggregate calls of the block.
    call ∈ blockAggregateCalls config checks engine before block := by
  simp only [blockAggregateCalls, inputOk]
  cases site with
  | slashing split proposers earlier processed which =>
    simp only [proposers]
    refine List.mem_append_left _ (mem_foldlMCollect_of_visits ⟨_, _, split, earlier⟩ ?_)
    rcases which with rfl | rfl <;> simp [slashingCalls, bls, called]
  | attestation split proposers slashings earlier processed _ indexedOk =>
    simp only [proposers, slashings]
    refine List.mem_append_right _ (mem_foldlMCollect_of_visits ⟨_, _, split, earlier⟩ ?_)
    simp only [attestationCall, bls, ↓reduceDIte]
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
  obtain ⟨key, c, before, called⟩ := member
  refine Run.mem_aggregateCallList_of_contains c.member ?_
  -- The replay of the block reaches the state at which its operations start.
  exact mem_blockAggregateCalls_of_site c.stateBeforeOperations_eq c.site before called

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
    {before : fork < .pq} (called : indexedCall config state indexed before = some call) :
    call.1.size ≤ preset.largestAttesters := by
  have sized := size_of_checkCall_eq_some called
  have limit := indexed.attestingIndices.size_le_limit
  simp only [Array.length_toList] at sized
  unfold Preset.largestAttesters
  by_cases electra : Fork.pectra ≤ fork
  · have bound := maxAttesters_of_le (preset := preset) electra
    -- Before PQ a slot holds at most the committees of the preset.
    have committees : maxCommitteesPerSlot preset fork = preset.MAX_COMMITTEES_PER_SLOT := by
      simp [maxCommitteesPerSlot, show ¬Fork.pq ≤ fork from Nat.not_le.mpr before]
    rw [committees] at bound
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
    unfold slashingCalls at inCalls
    split at inCalls
    · rcases List.mem_append.mp inCalls with first | second
      · exact keys_size_le_of_indexedCall (Option.mem_toList.mp first)
      · exact keys_size_le_of_indexedCall (Option.mem_toList.mp second)
    · simp at inCalls
  · split at attestation
    · simp at attestation
    obtain ⟨state, attestation, -, inCall⟩ := exists_of_mem_foldlMCollect attestation
    unfold attestationCall at inCall
    by_cases bls : fork < .pq
    · simp only [bls, ↓reduceDIte, Option.mem_toList, Option.bind_eq_some_iff, bind] at inCall
      obtain ⟨_, -, _, -, called⟩ := inCall
      exact keys_size_le_of_indexedCall called
    · simp [bls] at inCall

/-- A block gives at most the bound on the calls of a block. -/
theorem length_blockAggregateCalls_le {fork : Fork}
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    (blockAggregateCalls config checks engine before block).length ≤
      preset.largestAggregateCallsPerBlock := by
  -- Each attester slashing gives at most `m` calls and each attestation at most `n`.
  obtain ⟨m, n, slashings, attestations, limit⟩ : ∃ m n : Nat,
      (∀ init (xs : List (AttesterSlashing preset fork)),
        (foldlMCollect (processAttesterSlashing config checks) (slashingCalls config) init
          xs).length ≤ xs.length * m) ∧
      (∀ init (xs : List (Attestation preset fork)),
        (foldlMCollect (processAttestation config checks · before.latestBlockHeader.slot ·)
          (attestationCall config checks before.latestBlockHeader.slot) init xs).length ≤
            xs.length * n) ∧
      block.body.attesterSlashings.data.size * m + block.body.attestations.data.size * n ≤
        preset.largestAggregateCallsPerBlock := by
    by_cases bls : fork < .pq
    -- Before PQ, two calls for each attester slashing and one for each attestation.
    · refine ⟨2, 1, fun init xs => ?_, fun init xs => ?_, ?_⟩
      · simpa only [List.map_const', List.sum_replicate_nat] using
          length_foldlMCollect_le (fun _ => 2) (fun state slashing => by
            simp only [slashingCalls, bls, ↓reduceDIte]
            cases indexedCall config state slashing.attestation1 bls <;>
              cases indexedCall config state slashing.attestation2 bls <;> simp) init xs
      · simpa only [List.map_const', List.sum_replicate_nat] using
          length_foldlMCollect_le (fun _ => 1) (fun _ _ => by
            simp only [attestationCall, bls, ↓reduceDIte]
            split <;> simp [Option.length_toList_le]) init xs
      -- The block limits of its fork give at most the bound.
      have slashingCount := block.body.attesterSlashings.size_le_limit
      have attestationCount := block.body.attestations.size_le_limit
      unfold Preset.largestAggregateCallsPerBlock
      simp only [parameters, show ¬fork ≥ .pq from Nat.not_le.mpr bls, ↓reduceIte]
        at slashingCount attestationCount
      by_cases electra : Fork.pectra ≤ fork <;>
        simp only [electra, ↓reduceIte] at slashingCount attestationCount <;> omega
    -- From PQ, no call at all, since no attestation carries a BLS signature.
    · refine ⟨0, 0, fun init xs => ?_, fun init xs => ?_, by simp⟩
      · simpa only [List.map_const', List.sum_replicate_nat] using
          length_foldlMCollect_le (fun _ => 0) (fun _ _ => by simp [slashingCalls, bls]) init xs
      · simpa only [List.map_const', List.sum_replicate_nat] using
          length_foldlMCollect_le (fun _ => 0) (fun _ _ => by simp [attestationCall, bls]) init xs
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
  | _, _, _, member => Run.of_mem_stepList _ (P := fun call => call.1.size ≤ _) (fun _ => rfl)
      (fun _ _ _ _ _ => keys_size_le_of_mem_blockAggregateCalls) member

/-- A run gives at most the bound on the calls of a block, for each of its blocks. -/
theorem _root_.EthLib.Consensus.Run.length_aggregateCallList_le
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} (run : Run config checks first last),
      run.aggregateCallList.length ≤ run.blockCount * preset.largestAggregateCallsPerBlock :=
  fun run => Run.length_stepList_le _ _ (fun _ => rfl)
    (fun engine signed _ _ => length_blockAggregateCalls_le engine _ signed.message) run

/-- The calls of a run list at most the bound on the validators of an attestation, per call.

The count takes each key every time a call lists it. -/
theorem _root_.EthLib.Consensus.Run.keyCount_aggregateCallList_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last) :
    (run.aggregateCallList.map fun call => call.1.size).sum ≤
      run.aggregateCallList.length * preset.largestAttesters :=
  sum_map_le fun _ member => run.keys_size_le_of_mem_aggregateCallList member

end EthLib.Consensus.DirectSafety
