module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures

/-!
# The sync aggregate calls of a run, as a list

From Altair, the sync aggregate calls of a run form a set, with a call for each accepted sync check.

This module lists them by replaying each block of the run, and bounds the calls and their keys.

These are derived facts about the transition, not protocol rules.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The sync aggregate calls of a block, from the state before it: at most one call.

From Altair the block is replayed through its operations, and the call reads the state after them.
-/
def blockSyncAggregateCalls {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  if altair : .altair ≤ fork then
    match stateBeforeOperations config checks engine before block with
    | .error _ => []
    | .ok input =>
      match processOperations config checks input block.body before.latestBlockHeader.slot with
      | .error _ => []
      | .ok operated =>
        (syncAggregateCall config operated altair (block.body.syncAggregate altair)).toList
  else []

/-- The sync aggregate calls of a step: none for a slot, and those of its block for a block. -/
def _root_.EthLib.Consensus.Step.syncAggregateCallList {x y : ForkedBeaconState preset} :
    Step config checks x y → List (Array BLSPubkey × ByteArray × BLSSignature)
  | .slot _ => []
  | .block engine signed _ _ => blockSyncAggregateCalls config checks engine x.state signed.message

/-- The sync aggregate calls of the steps of a run, in order. -/
def _root_.EthLib.Consensus.Run.syncAggregateCallList {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : List (Array BLSPubkey × ByteArray × BLSSignature) :=
  run.stepList Step.syncAggregateCallList

/-- Each sync aggregate call of a run is a call of its list.

The list is built by replaying each block of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_syncAggregateCallList {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ syncAggregateCalls run) : call ∈ run.syncAggregateCallList := by
  obtain ⟨c, block, -, altair, called⟩ := member
  refine Run.mem_stepList_of_contains _ c.member ?_
  -- The replay reaches the state after the operations of the block, which the call reads.
  simp [Step.syncAggregateCallList, blockSyncAggregateCalls, altair,
    stateBeforeOperations_eq_result block.input, block.operatedOk, called]

/-- The sync aggregate calls of a run are finite: its list holds them all. -/
theorem _root_.EthLib.Consensus.Run.syncAggregateCalls_finite {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : (syncAggregateCalls run).Finite :=
  run.syncAggregateCallList.finite_toSet.subset fun _ member =>
    Run.mem_syncAggregateCallList member

/-- A sync aggregate call holds at most one key for each seat of the sync committee.

A key that holds several seats counts once for each of them whose bit is set. -/
theorem keys_size_le_of_syncAggregateCall {fork : Fork} {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {aggregate : SyncAggregate preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (called : syncAggregateCall config state altair aggregate = some call) :
    call.1.size ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := syncAggregateCall_eq_some_iff.mp called
  -- The keys are some of the pairs of a member key and its bit, one pair for each seat.
  simpa using Array.size_filter_le (p := fun pair : BLSPubkey × Bool => pair.2)
    (xs := (state.currentSyncCommittee altair).value.pubkeys.toArray.zip
      aggregate.syncCommitteeBits.bits.toArray)

/-- Each sync aggregate call of a block lists at most one key for each seat of the committee. -/
theorem keys_size_le_of_mem_blockSyncAggregateCalls {fork : Fork}
    {engine : ExecutionEngine preset fork} {before : BeaconState preset fork}
    {block : BeaconBlock preset fork} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ blockSyncAggregateCalls config checks engine before block) :
    call.1.size ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
  unfold blockSyncAggregateCalls at member
  split at member
  · split at member
    · simp at member
    split at member
    · simp at member
    exact keys_size_le_of_syncAggregateCall (Option.mem_toList.mp member)
  · simp at member

/-- Each sync aggregate call of a run lists at most one key for each seat of the committee.

A key that holds several seats counts once for each of them whose bit is set. -/
theorem _root_.EthLib.Consensus.Run.keys_size_le_of_mem_syncAggregateCallList
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} {run : Run config checks first last}
      {call : Array BLSPubkey × ByteArray × BLSSignature},
      call ∈ run.syncAggregateCallList → call.1.size ≤ preset.SYNC_COMMITTEE_SIZE.toNat
  | _, _, _, member => Run.of_mem_stepList _ (P := fun call => call.1.size ≤ _) (fun _ => rfl)
      (fun _ _ _ _ _ => keys_size_le_of_mem_blockSyncAggregateCalls) member

/-- A block gives at most one sync aggregate call. -/
theorem length_blockSyncAggregateCalls_le {fork : Fork} (engine : ExecutionEngine preset fork)
    (before : BeaconState preset fork) (block : BeaconBlock preset fork) :
    (blockSyncAggregateCalls config checks engine before block).length ≤ 1 := by
  unfold blockSyncAggregateCalls
  split
  · split
    · simp
    split
    · simp
    exact Option.length_toList_le
  · simp

/-- A run gives at most one sync aggregate call for each of its blocks. -/
theorem _root_.EthLib.Consensus.Run.length_syncAggregateCallList_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last) :
    run.syncAggregateCallList.length ≤ run.blockCount :=
  Nat.mul_one run.blockCount ▸ Run.length_stepList_le _ 1 (fun _ => rfl)
    (fun engine signed _ _ => length_blockSyncAggregateCalls_le engine _ signed.message) run

end EthLib.Consensus.DirectSafety
