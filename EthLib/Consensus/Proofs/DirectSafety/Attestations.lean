module

public import EthLib.Consensus.Proofs.DirectSafety.Execution
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain
public import EthLib.Consensus.Proofs.Transition.TargetPending
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Accepted attestations of one selected execution

The votes are those that the blocks of the run cast, taken from the blocks that the run applied.

Each index is interpreted in the registry before its own block, not in the other branch.

Each accepted vote comes with the aggregate check that a block of the run executed on it.

The check is that of the indexed attestation, on the state where the operations ran it.

No assumption about the signature checks is made.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The votes that a step casts: none for a slot, and the votes of its block for a block. -/
def Step.votes {before after : ForkedBeaconState preset}
    (step : Step config checks before after) : Set (ValidatorIndex × AttestationData) :=
  match step with
  | .slot _ => ∅
  | .block _ signed _ _ => blockVotes config before.state signed.message

/-- The votes that the steps of a run cast. -/
def Run.votes {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧ vote ∈ step.votes}

/-- A vote of the step for `data` names a validator whose key is `key` before the step.

The index is read in the registry of the state before the step. -/
def Step.Accepted {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (key : BLSPubkey) (data : AttestationData) : Prop :=
  ∃ i v, (i, data) ∈ step.votes ∧ before.state.validators.data[i.toNat]? = some v ∧ v.pubkey = key

/-- A step of the run accepted a vote for `data` by the validator with key `key`. -/
def Run.Accepted {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (key : BLSPubkey) (data : AttestationData) : Prop :=
  ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧ step.Accepted key data

namespace DirectSafety

/-- A block step of a run, with the state at which its operations start. -/
structure CheckSite {g a : ForkedBeaconState preset} (run : Run config checks g a) where
  fork : Fork
  before : BeaconState preset fork
  after : BeaconState preset fork
  engine : ExecutionEngine preset fork
  signed : SignedBeaconBlock preset fork
  due : upgradeDue config ⟨fork, before⟩ = false
  applied : applySignedBlock config checks engine before signed true = .ok after
  member : run.Contains (.block engine signed due applied)
  input : BeaconState preset fork
  started : OperationsInput config checks engine before signed.message input

/-- A check of an indexed attestation that a block of the run executed, and that accepted.

The check ran where the operations of the block put it, at an attestation or a slashing.

An index of the indexed attestation holds `key` at the state of the check. -/
structure AttestationCheck {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (key : BLSPubkey) extends CheckSite run where
  checked : BeaconState preset fork
  indexed : IndexedAttestation preset fork
  site : AttestationSite config checks input signed.message.body
    before.latestBlockHeader.slot checked indexed
  /-- Some index of the aggregate holds `key` in the registry of the checked state.

  This does not say that `key` signed. -/
  signer : ∃ i ∈ indexed.attestingIndices.data.toList, ∃ v,
    checked.validators.data[i.toNat]? = some v ∧ v.pubkey = key
  valid : isValidIndexedAttestation config checks checked indexed = .ok true

/-- A check of an indexed attestation reads the keys of the state before its block.

No step of the block before the check adds a validator.

Those steps come before the operations, or are slashings and earlier attestations. -/
theorem AttestationCheck.validatorKeys_eq {g a : ForkedBeaconState preset}
    -- A block of the run accepted a check of an indexed attestation with an index holding `key`.
    {run : Run config checks g a} {key : BLSPubkey} (c : AttestationCheck run key) :
    -- The check reads the keys of the state before that block.
    validatorKeys c.checked = validatorKeys c.before :=
  (validatorKeys_eq_of_prefix_size c.site.frame.pubkeysPrefix c.site.sameSizes.1).trans
    (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
      c.started.validators_size_eq)

/-- The keys that a check of a run reads are a prefix of the keys of the last state of the run. -/
theorem AttestationCheck.validatorKeys_prefix {g a : ForkedBeaconState preset}
    -- A block of the run accepted a check of an indexed attestation with an index holding `key`.
    {run : Run config checks g a} {key : BLSPubkey} (c : AttestationCheck run key)
    -- The fork of that block and the last fork are on the same side of PQ.
    (within : PqUncrossed c.fork a.fork) :
    -- The keys that the check reads are a prefix of the keys of the last state.
    validatorKeys c.checked <+: validatorKeys a.state := by
  obtain ⟨-, post, -⟩ := run.contains_split (.block c.engine c.signed c.due c.applied) c.member
  rw [c.validatorKeys_eq]
  exact (validatorKeys_prefix_and_distinct_of_chainSteps
    (.head (Step.block c.engine c.signed c.due c.applied).chainStep post.chainSteps) within).1

/-- A vote that a block step of the run accepted for `data` and `key` comes with a check.

The block executed the check, on an indexed attestation with the data `data`, and it accepted.

An index of that attestation holds `key` at the state of the check.

It holds for any signature checks, with more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

The step is before PQ, so its block checks the BLS signatures of its attestations. -/
theorem _root_.EthLib.Consensus.Run.attestationCheck_of_step_accepted
    {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x y : ForkedBeaconState preset} {step : Step config checks x y} (member : run.Contains step)
    (bls : x.fork < .pq) {key : BLSPubkey} {data : AttestationData}
    (accepted : step.Accepted key data) :
    -- The check is at the fork of the step.
    ∃ c : AttestationCheck run key, c.fork = x.fork ∧ c.indexed.data = data := by
  obtain ⟨i, v, vote, found, keyEq⟩ := accepted
  cases step with
  | slot ok => simp [Step.votes] at vote
  | @block fork before after engine signed due applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    have processed := blockRun.processedOk
    obtain ⟨input, checked, indexed, started, site, signs, dataEq, valid⟩ :=
      blockVotes_verified lookahead bls processed vote
    -- The validator of the vote keeps its key from the state before the block to the check.
    obtain ⟨current, foundCurrent, currentKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix
        ((frame_operationsInput started).toFrame.trans site.frame).pubkeysPrefix found
    exact ⟨⟨⟨fork, before, blockRun.result, engine, signed, due, applied, member, input, started⟩,
      checked, indexed, site, ⟨i, signs, current, foundCurrent, currentKey.trans keyEq⟩, valid⟩,
      rfl, dataEq⟩

/-- A vote that the run accepted for `data` and `key` comes with a check that a block executed.

The check is of an indexed attestation with the data `data`, and it accepted.

An index of that attestation holds `key` at the state of the check.

It holds for any signature checks, with more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

The run ends before PQ, so its blocks check the BLS signatures of their attestations. -/
theorem _root_.EthLib.Consensus.Run.attestationCheck_of_accepted {g a : ForkedBeaconState preset}
    {run : Run config checks g a}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (bls : a.fork < .pq)
    {key : BLSPubkey} {data : AttestationData} (accepted : run.Accepted key data) :
    ∃ c : AttestationCheck run key, c.indexed.data = data := by
  obtain ⟨_, _, _, member, accepted⟩ := accepted
  obtain ⟨c, -, dataEq⟩ := Run.attestationCheck_of_step_accepted lookahead member
    (Nat.lt_of_le_of_lt (run.fork_le_last_of_contains member) bls) accepted
  exact ⟨c, dataEq⟩

end DirectSafety
end EthLib.Consensus
