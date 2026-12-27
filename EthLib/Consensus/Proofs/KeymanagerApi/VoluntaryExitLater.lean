module

public import EthLib.Consensus.Proofs.KeymanagerApi.VoluntaryExit
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: an exit signed through the Keymanager API passes the checks of a later block

A validator client signs a voluntary exit once, and a block may include it much later.

From Deneb its signature stays valid.

Before initiation, the checks also read the pending withdrawals from Electra.
-/

@[expose] public section

namespace EthLib.Consensus.KeymanagerApi

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A signed exit is for the epoch that the client names, or for the current epoch of the state. -/
private theorem epoch_of_signVoluntaryExit {state : BeaconState preset fork} {keys : KeyState}
    {pubkey : BLSPubkey} {epoch : Option Epoch} {signed : SignedVoluntaryExit}
    (call : signVoluntaryExit config state keys pubkey epoch = .ok signed) :
    signed.message.epoch = epoch.getD (getCurrentEpoch state) := by
  unfold signVoluntaryExit at call
  split at call
  · split at call
    · dsimp only at call
      split at call
      · split at call
        · split at call
          · simp only [pure, Except.pure, Except.ok.injEq] at call
            rw [← call]
          · simp [throw, throwThe, MonadExceptOf.throw] at call
        · simp [throw, throwThe, MonadExceptOf.throw] at call
      · simp [throw, throwThe, MonadExceptOf.throw] at call
    · simp [throw, throwThe, MonadExceptOf.throw] at call
  · simp [throw, throwThe, MonadExceptOf.throw] at call

/-- When an exit can start, the current epoch is not the far future epoch. -/
private theorem currentEpoch_lt_of_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (unexited : validator.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : initiateValidatorExit config state index = .ok after) :
    getCurrentEpoch state < FAR_FUTURE_EPOCH := by
  obtain ⟨holder, holderRead, ⟨exiting, -⟩ | ⟨-, _, exitEpoch, _, queue, -⟩⟩ :=
    initiateValidatorExit_ok computed
  · obtain rfl := Except.ok.inj (holderRead.symm.trans found)
    exact absurd unexited exiting
  have later := exitEpochAndUpdateChurnAtFork_lt queue
  have small := exitEpoch.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, show FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 from rfl]
  omega

/-- A voluntary exit whose signature verifies succeeds exactly when starting the exit does.

The validator must have no exit and no pending partial withdrawal.

Its shard committee period must have passed, and the epoch of the exit must have come.

Activity is not a premise: an exit that starts puts the current epoch below the far future. -/
theorem processVoluntaryExit_ok_iff_of_checks {checks : SignatureChecks}
    {state : BeaconState preset fork} {signed : SignedVoluntaryExit} {current : Validator}
    -- The validator of the exit is `current`.
    (read : getValidator state signed.message.validatorIndex = .ok current)
    -- The shard committee period has passed since its activation epoch.
    (aged : current.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch state).toNat)
    -- It has no exit.
    (unexited : current.exitEpoch = FAR_FUTURE_EPOCH)
    -- The epoch of the exit has come.
    (come : signed.message.epoch ≤ getCurrentEpoch state)
    -- It has no pending partial withdrawal, which only Electra and later forks have.
    (idle : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok 0)
    -- The domain of a voluntary exit at the epoch of the exit is `domain`.
    {domain : Domain}
    (domainOk : voluntaryExitDomain config state signed.message.epoch = .ok domain)
    -- The signing root of the exit under that domain is `root`.
    {root : Root} (rootOk : computeSigningRoot signed.message domain = .ok root)
    -- The signature verifies against that root under the key of the validator.
    (verified : checks.verify current.pubkey (bytesOfVector root) signed.signature = true)
    (after : BeaconState preset fork) :
    -- The exit takes `state` to `after` exactly when starting the exit does.
    processVoluntaryExit config checks state signed = .ok after ↔
      initiateValidatorExit config state signed.message.validatorIndex = .ok after := by
  refine ⟨processVoluntaryExit_initiates, fun exited => ?_⟩
  -- An exit that starts leaves after the current epoch, which is thus not the far future one.
  have finite := currentEpoch_lt_of_initiateValidatorExit read unexited exited
  have active : isActiveValidator current (getCurrentEpoch state) = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, unexited ▸ finite⟩
    rw [UInt64.le_iff_toNat_le]
    omega
  -- The sum with the shard committee period fits, since it is at most the current epoch.
  have fits : current.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt aged (getCurrentEpoch state).toNat_lt
  have eligible : current.activationEpoch + config.SHARD_COMMITTEE_PERIOD ≤
      getCurrentEpoch state := by
    rw [UInt64.le_iff_toNat_le, Uint64.toNat_add_of_lt fits]
    exact aged
  -- So every check of the exit passes, and the exit starts.
  simp only [processVoluntaryExit, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok,
    liftArith, mapError_ok_iff, checkNoPendingWithdrawal]
  exact ⟨current, read, (), active, (), unexited, (), come, _, Uint64.addChecked_of_lt fits, (),
    eligible, (), ⟨0, idle, rfl⟩, domain, domainOk, root, rootOk, (), verified, exited⟩

/-- An exit signed at a state from Deneb passes its checks in a later block, if it can start there.

It is applied after the first `j` entries of the exit list of the block body.

With fewer entries, it is applied after all of them.

The validator must have no exit and no pending partial withdrawal at that state.

Its shard committee period must have passed, and any epoch that the client names must have come.

The theorem reads neither the deposit count check of the block nor the rest of its exit list. -/
theorem processVoluntaryExit_ok_iff_of_signVoluntaryExit
    {signer : ForkedBeaconState preset} {advanced : BeaconState preset fork}
    {keys : KeyState} {pubkey : BLSPubkey} {epoch : Option Epoch} {signed : SignedVoluntaryExit}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposed slashed attested deposited turn : BeaconState preset fork}
    {j : Nat} {current : Validator}
    -- Each local key of the client holds the public key of its secret key.
    (keyed : keys.Keyed)
    -- The client signs the exit `signed` for the key in the state `signer`.
    (call : signVoluntaryExit config signer.state keys pubkey epoch = .ok signed)
    -- The fork of `signer` is Deneb or later.
    (deneb : .dencun ≤ signer.fork)
    -- Steps of a chain lead from `signer` to the state before the block.
    (steps : Relation.ReflTransGen (ChainStep config .bls) signer ⟨fork, advanced⟩)
    -- The steps of the block before its operations take `advanced` to `input`.
    (started : OperationsInput config .bls engine advanced block input)
    -- Its proposer slashings take `input` to `proposed`.
    (proposersOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposed)
    -- Its attester slashings take `proposed` to `slashed`.
    (attestersOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposed = .ok slashed)
    -- Its attestations take `slashed` to `attested`.
    (attestationsOk : block.body.attestations.data.toList.foldlM
      (processAttestation config .bls · advanced.latestBlockHeader.slot ·) slashed = .ok attested)
    -- Its deposits take `attested` to `deposited`.
    (depositsOk : block.body.deposits.data.toList.foldlM
      (processDeposit config .bls) attested = .ok deposited)
    -- The first `j` entries of its exit list, or all if fewer, take `deposited` to `turn`.
    (exitsOk : (block.body.voluntaryExits.data.toList.take j).foldlM
      (processVoluntaryExit config .bls) deposited = .ok turn)
    -- By the block, the epoch that the client names, if any, has come.
    (reached : ∀ named, epoch = some named → named ≤ getCurrentEpoch advanced)
    -- At `turn` the validator of the exit is `current`.
    (read : getValidator turn signed.message.validatorIndex = .ok current)
    -- The shard committee period has passed since its activation epoch.
    (aged : current.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch turn).toNat)
    -- It has no exit.
    (unexited : current.exitEpoch = FAR_FUTURE_EPOCH)
    -- It has no pending partial withdrawal, which only Electra and later forks have.
    (idle : pendingBalanceToWithdraw turn signed.message.validatorIndex = .ok 0)
    (after : BeaconState preset fork) :
    -- The exit takes `turn` to `after` exactly when starting the exit does.
    processVoluntaryExit config .bls turn signed = .ok after ↔
      initiateValidatorExit config turn signed.message.validatorIndex = .ok after := by
  -- The steps of the block before the exit keep the frame of the state.
  have block : Frame advanced turn :=
    (frame_operationsInput started).toFrame.trans <|
    (foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processProposerSlashing ok).toFrame) proposersOk).trans <|
    (foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processAttesterSlashing ok).toFrame) attestersOk).trans <|
    (foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => frame_processAttestation ok) attestationsOk).trans <|
    (foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processDeposit ok).toFrame) depositsOk).trans
    (foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processVoluntaryExit ok).toFrame) exitsOk)
  have sameEpoch : getCurrentEpoch turn = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, block.slot]
  -- The signature verifies at `turn`, which is of the same chain and keeps the key.
  have keysKept := (validatorKeys_prefix_and_distinct_of_chainSteps steps).1.trans
    block.pubkeysPrefix
  obtain ⟨holder, domain, root, holderRead, domainOk, rootOk, verified⟩ :=
    verify_of_signVoluntaryExit_of_dencun_le keyed call deneb turn
      (Nat.le_trans deneb (fork_le_of_chainSteps steps))
      (block.genesisValidatorsRoot.trans (genesisValidatorsRoot_chainSteps steps))
      (fun old oldRead => by
        obtain ⟨later, laterRead, same⟩ := validators_getElem?_of_validatorKeys_prefix keysKept
          (getValidator_eq_ok_iff.mp oldRead)
        exact ⟨later, getValidator_eq_ok_iff.mpr laterRead, same⟩)
  obtain rfl := Except.ok.inj (read.symm.trans holderRead)
  -- The epoch of the exit has come, since a chain never moves its current epoch back.
  have come : signed.message.epoch ≤ getCurrentEpoch turn := by
    rw [sameEpoch, epoch_of_signVoluntaryExit call]
    cases epoch with
    | none => exact currentEpoch_le_of_chainSteps steps
    | some named => exact reached named rfl
  exact processVoluntaryExit_ok_iff_of_checks read aged unexited come idle domainOk rootOk
    verified after

end EthLib.Consensus.KeymanagerApi
