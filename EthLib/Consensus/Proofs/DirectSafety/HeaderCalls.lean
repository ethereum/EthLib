module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures

/-!
# The header calls of a run, as a list

The header calls of a run form a set: two calls for each accepted check of a proposer slashing.

This module lists them by replaying each block of the run, and bounds their number.

These are derived facts about the transition, not protocol rules.

Source: the two header checks of phase0 `process_proposer_slashing` in the consensus specifications.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The call of a check of a signed header under `key` on a state, when each of its reads succeeds.
-/
def headerCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (key : BLSPubkey) (header : SignedBeaconBlockHeader) :
    Option (BLSPubkey × ByteArray × BLSSignature) := do
  let domain ← (getDomain config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset header.message.slot))).toOption
  let root ← (computeSigningRoot header.message domain).toOption
  return (key, bytesOfVector root, header.signature)

/-- The calls of both headers of a proposer slashing, under the key of its proposer in the state. -/
def proposerSlashingCalls {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (slashing : ProposerSlashing) : List (BLSPubkey × ByteArray × BLSSignature) :=
  match state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? with
  | none => []
  | some proposer =>
    (headerCall config state proposer.pubkey slashing.signedHeader1).toList ++
      (headerCall config state proposer.pubkey slashing.signedHeader2).toList

/-- The header calls of a block, from the state before it.

The block is replayed up to its operations, and its proposer slashings give their calls in order. -/
def blockHeaderCalls {fork : Fork} (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) : List (BLSPubkey × ByteArray × BLSSignature) :=
  match stateBeforeOperations config checks engine before block with
  | .error _ => []
  | .ok input =>
    foldlMCollect (processProposerSlashing config checks) (proposerSlashingCalls config) input
      block.body.proposerSlashings.data.toList

/-- The header calls of a step: none for a slot, and those of its block for a block. -/
def _root_.EthLib.Consensus.Step.headerCallList {x y : ForkedBeaconState preset} :
    Step config checks x y → List (BLSPubkey × ByteArray × BLSSignature)
  | .slot _ => []
  | .block engine signed _ _ => blockHeaderCalls config checks engine x.state signed.message

/-- The header calls of the steps of a run, in order. -/
def _root_.EthLib.Consensus.Run.headerCallList {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last →
      List (BLSPubkey × ByteArray × BLSSignature)
  | _, run => run.stepList Step.headerCallList

/-- The calls of two runs in sequence are the calls of each, in order. -/
theorem _root_.EthLib.Consensus.Run.headerCallList_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).headerCallList = pre.headerCallList ++ tail.headerCallList :=
  Run.stepList_append _ pre tail

/-- The calls of a step that a run contains are calls of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_headerCallList_of_contains
    {first last before after : ForkedBeaconState preset} {run : Run config checks first last}
    {step : Step config checks before after} (member : run.Contains step)
    {call : BLSPubkey × ByteArray × BLSSignature} (inStep : call ∈ step.headerCallList) :
    call ∈ run.headerCallList :=
  Run.mem_stepList_of_contains _ member inStep

/-- Each header call of a run is a call of its list.

The list is built by replaying each block of the run. -/
theorem _root_.EthLib.Consensus.Run.mem_headerCallList {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {call : BLSPubkey × ByteArray × BLSSignature}
    (member : call ∈ verifyCalls run) : call ∈ run.headerCallList := by
  obtain ⟨key, c, header, which, domain, root, domainOk, rootOk, rfl⟩ := member
  refine Run.mem_headerCallList_of_contains c.member ?_
  -- The replay of the block reaches the state at which its operations start.
  obtain ⟨inputRun, inputEq⟩ := c.started.exists_run
  have inputOk := stateBeforeOperations_eq_result inputRun
  rw [← inputEq] at inputOk
  simp only [Step.headerCallList, blockHeaderCalls, inputOk]
  -- The proposer slashings before the checked one reach the state that the check reads.
  refine mem_foldlMCollect_of_visits ⟨c.pre, c.post, c.split, c.earlier⟩ ?_
  obtain ⟨proposer, found, rfl⟩ := c.proposer
  have called : headerCall config c.checked proposer.pubkey header =
      some (proposer.pubkey, bytesOfVector root, header.signature) := by
    simp [headerCall, domainOk, rootOk, Except.toOption]
  simp only [proposerSlashingCalls, found]
  rcases List.mem_pair.mp which with rfl | rfl <;> simp [called]

/-- The header calls of a run are finite: its list holds them all. -/
theorem _root_.EthLib.Consensus.Run.verifyCalls_finite {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : (verifyCalls run).Finite :=
  run.headerCallList.finite_toSet.subset fun _ member => Run.mem_headerCallList member

/-- A block gives at most two header calls for each proposer slashing it may hold. -/
theorem length_blockHeaderCalls_le {fork : Fork}
    (engine : ExecutionEngine preset fork) (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    (blockHeaderCalls config checks engine before block).length ≤
      2 * preset.MAX_PROPOSER_SLASHINGS.toNat := by
  have count := block.body.proposerSlashings.size_le_limit
  unfold blockHeaderCalls
  split
  · simp
  refine Nat.le_trans (length_foldlMCollect_le (fun _ => 2) (fun state slashing => ?_) _ _) ?_
  · unfold proposerSlashingCalls
    split
    · simp
    · cases headerCall config state _ slashing.signedHeader1 <;>
        cases headerCall config state _ slashing.signedHeader2 <;> simp
  · rw [List.map_const', List.sum_replicate_nat, Array.length_toList]
    omega

/-- A run gives at most two header calls for each proposer slashing that its blocks may hold. -/
theorem _root_.EthLib.Consensus.Run.length_headerCallList_le
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} (run : Run config checks first last),
      run.headerCallList.length ≤ run.blockCount * (2 * preset.MAX_PROPOSER_SLASHINGS.toNat)
  | _, run => Run.length_stepList_le _ _ (fun _ => rfl) (fun step => by
      cases step with
      | slot _ => simp [Step.headerCallList]
      | block engine signed _ _ => exact length_blockHeaderCalls_le engine _ signed.message) run

end EthLib.Consensus.DirectSafety
