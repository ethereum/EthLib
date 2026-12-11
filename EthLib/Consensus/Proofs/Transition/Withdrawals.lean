module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Withdrawals

/-!
# Proofs: withdrawals and changes of BLS credentials

A payload passes the withdrawal step only with exactly the withdrawals that the state expects.

The withdrawal step and a change of credentials keep the sizes of the registry and the balances.

From Gloas, a builder withdrawal pays a queued entry, or all that a withdrawable builder has left.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A count of the expected withdrawals is 64 bits exactly when its count on `Nat` is below 2^64.

It then holds that count, unwrapped. -/
theorem liftCount_ok_iff {n : Nat} {count : UInt64} :
    liftAccessor (liftArith (ofNatChecked n)) = .ok count ↔ n < 2 ^ 64 ∧ count.toNat = n := by
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, ofNatChecked_ok_iff]

/-! ## Credentials that name an address -/

/-- The new credentials start with the execution address prefix. -/
theorem executionCredentials_prefix (address : ExecutionAddress) :
    (executionCredentials address)[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by
  simp [executionCredentials]

/-- The address that the new credentials name is the address they were built from. -/
theorem credentialAddress_executionCredentials (address : ExecutionAddress) :
    credentialAddress (executionCredentials address) = address := by
  ext i hi
  simp [credentialAddress, executionCredentials]

/-- A validator with the new credentials has an execution address. -/
theorem hasEth1WithdrawalCredential_executionCredentials (validator : Validator)
    (address : ExecutionAddress) :
    hasEth1WithdrawalCredential
      { validator with withdrawalCredentials := executionCredentials address } = true := by
  simp [hasEth1WithdrawalCredential, executionCredentials_prefix]

/-! ## Changes of BLS credentials -/

/-- The four values of a successful change of BLS credentials, each with the fact that gives it.

It also holds the three checks of the change. -/
structure BlsToExecutionChangeRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedBLSToExecutionChange) where
  /-- The record of the validator of the change. -/
  validator : Validator
  /-- The domain of a change of BLS credentials. -/
  domain : Domain
  /-- The signing root of the change in that domain. -/
  signingRoot : Root
  /-- The state after the validator gets the credentials that name the address of the change. -/
  next : BeaconState preset fork
  /-- The record of the validator is read. -/
  validatorOk : getValidator state signed.message.validatorIndex = .ok validator
  /-- The validator has BLS credentials, with the prefix `0x00`. -/
  blsPrefix : validator.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  /-- Bytes 1 to 31 of the credentials are those of the SHA-256 hash of the key of the change. -/
  keyCommitted : ∀ i : Fin 31, validator.withdrawalCredentials[i.val + 1] =
    (Cryptography.Hash.Sha256.hash32 ⟨signed.message.fromBlsPubkey.bytes.toArray⟩)[i.val + 1]
  /-- The domain is computed, under the genesis fork version and the genesis validators root. -/
  domainOk : computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
    (genesisValidatorsRoot := state.genesisValidatorsRoot) = .ok domain
  /-- The signing root is computed. -/
  signingRootOk : computeSigningRoot signed.message domain = .ok signingRoot
  /-- The signature check accepts the signature of the change under its key on that root. -/
  verified : checks.verify signed.message.fromBlsPubkey (packBytes signingRoot)
    signed.signature = true
  /-- The validator gets the credentials that name the address of the change. -/
  nextOk : state.setValidator signed.message.validatorIndex
    { validator with
      withdrawalCredentials := executionCredentials signed.message.toExecutionAddress } =
    .ok next

/-- The result of a successful change of BLS credentials: the state with the new credentials. -/
abbrev BlsToExecutionChangeRun.result {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {signed : SignedBLSToExecutionChange}
    (run : BlsToExecutionChangeRun config checks state signed) : BeaconState preset fork :=
  run.next

/-- The steps of a successful change of BLS credentials, in order. -/
theorem processBlsToExecutionChange_ok {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ∃ run : BlsToExecutionChangeRun config checks state signed, after = run.result := by
  unfold processBlsToExecutionChange at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨validator, found, _, blsPrefix, _, keyHash, domain, domainOk, signingRoot, rootOk, _,
    signature, set⟩ := computed
  exact ⟨⟨validator, domain, signingRoot, after, found, blsPrefix, keyHash, domainOk, rootOk,
    signature, set⟩, rfl⟩

/-- Given a run, a change of BLS credentials succeeds and returns its result. -/
theorem processBlsToExecutionChange_eq_result {state : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (run : BlsToExecutionChangeRun config checks state signed) :
    processBlsToExecutionChange config checks state signed = .ok run.result := by
  unfold processBlsToExecutionChange
  -- Each bind and check of the change reads its value or its fact from the run.
  simp only [liftAccessor_ok.mpr run.validatorOk, run.blsPrefix, run.keyCommitted,
    liftSsz_ok.mpr run.domainOk, liftSsz_ok.mpr run.signingRootOk, run.verified,
    liftAccessor_ok.mpr run.nextOk, implies_true, ensure, ↓reduceIte, bind, Except.bind]

/-- After a change of BLS credentials, the validator has an execution address. -/
theorem processBlsToExecutionChange_credentials {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ∃ validator : Validator, getValidator after signed.message.validatorIndex = .ok validator ∧
      hasEth1WithdrawalCredential validator = true ∧
      credentialAddress validator.withdrawalCredentials = signed.message.toExecutionAddress := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact ⟨_, getValidator_setValidator_self run.nextOk,
    hasEth1WithdrawalCredential_executionCredentials _ _,
    credentialAddress_executionCredentials _⟩

/-- A change of BLS credentials keeps the sizes. -/
theorem sameSizes_processBlsToExecutionChange {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    SameSizes state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact sameSizes_setValidator run.nextOk

/-- A change of BLS credentials changes only the registry. -/
theorem processBlsToExecutionChange_frame {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    after = { state with validators := after.validators } := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  obtain ⟨_, set⟩ := setValidator_ok run.nextOk
  rw [BlsToExecutionChangeRun.result, set]
  rfl

/-! ## The withdrawals that a state expects -/

/-- Withdrawals whose indices count up by one from a start. -/
def ConsecutiveFrom (start : Nat) (withdrawals : Array Withdrawal) : Prop :=
  ∀ (i : Nat) (h : i < withdrawals.size), withdrawals[i].index.toNat = start + i

theorem consecutiveFrom_empty (start : Nat) : ConsecutiveFrom start #[] :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem ConsecutiveFrom.append {start : Nat} {first second : Array Withdrawal}
    (one : ConsecutiveFrom start first) (two : ConsecutiveFrom (start + first.size) second) :
    ConsecutiveFrom start (first ++ second) := by
  intro i h
  by_cases inFirst : i < first.size
  · rw [Array.getElem_append_left inFirst]
    exact one i inFirst
  · rw [Array.getElem_append_right (Nat.le_of_not_lt inFirst)]
    rw [Array.size_append] at h
    rw [two (i - first.size) (by omega)]
    omega

/-- What a loop of the withdrawals keeps.

The prior withdrawals and those of the loop stay within a limit.

The withdrawals of the loop count up from a start, and the next index follows the last. -/
def LoopRun (limit : Nat) (prior : Array Withdrawal) (start : Nat) (withdrawals : Array Withdrawal)
    (next : WithdrawalIndex) : Prop :=
  prior.size + withdrawals.size ≤ limit ∧ ConsecutiveFrom start withdrawals ∧
    next.toNat = start + withdrawals.size

theorem loopRun_start {limit : Nat} {prior : Array Withdrawal} {next : WithdrawalIndex}
    (fits : prior.size ≤ limit) : LoopRun limit prior next.toNat #[] next :=
  ⟨by simpa using fits, consecutiveFrom_empty _, by simp⟩

/-- A withdrawal appended below the limit keeps what a loop keeps. -/
theorem appendWithdrawal_run {limit start : Nat} {prior withdrawals after : Array Withdrawal}
    {next after' : WithdrawalIndex} {index : ValidatorIndex} {address : ExecutionAddress}
    {amount : Gwei} (run : LoopRun limit prior start withdrawals next)
    (room : ¬ limit ≤ prior.size + withdrawals.size)
    (computed : appendWithdrawal withdrawals next index address amount = .ok (after, after')) :
    LoopRun limit prior start after after' := by
  simp only [appendWithdrawal, bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨following, ⟨_, followingNat⟩, rfl, rfl⟩ := computed
  obtain ⟨_, consecutive, nextNat⟩ := run
  have one : (1 : UInt64).toNat = 1 := rfl
  refine ⟨by simp; omega, ?_, by simp; omega⟩
  intro i h
  simp only [Array.size_push] at h
  by_cases old : i < withdrawals.size
  · rw [Array.getElem_push_lt old]
    exact consecutive i old
  · have : i = withdrawals.size := by omega
    subst this
    simp [nextNat]

theorem getBuilderWithdrawals_loop_run {prior : Array Withdrawal} {limit : UInt64} {start : Nat} :
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    LoopRun limit.toNat prior start withdrawals next →
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    LoopRun limit.toNat prior start result.1 result.2.1
  | [], _, _, _, _, run, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact run
  | _ :: rest, _, _, _, _, run, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact run
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
      exact getBuilderWithdrawals_loop_run rest _ _ _ (appendWithdrawal_run run ‹_› appendedOk)
        rest'

theorem getBuildersSweepWithdrawals_loop_run {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {prior : Array Withdrawal} {epoch : Epoch} {count : Nat}
    {limit : UInt64} {start : Nat} :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    LoopRun limit.toNat prior start withdrawals next →
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    LoopRun limit.toNat prior start result.1 result.2.1
  | 0, _, _, _, _, _, run, computed => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact run
  | visits + 1, _, _, _, _, _, run, computed => by
    simp only [getBuildersSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact run
    · rename_i room
      simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, computed⟩ := computed
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getBuildersSweepWithdrawals_loop_run visits _ _ _ _
          (appendWithdrawal_run run room appendedOk) rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
        obtain ⟨_, _, rest⟩ := computed
        exact getBuildersSweepWithdrawals_loop_run visits _ _ _ _ run rest

theorem getPendingPartialWithdrawals_loop_run {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit start : Nat} :
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    LoopRun limit prior start withdrawals next →
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    LoopRun limit prior start result.1 result.2.1
  | [], _, _, _, _, run, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact run
  | _ :: rest, _, _, _, _, run, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact run
    · rename_i stop
      have room := fun h => stop (.inr h)
      simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, computed⟩ := computed
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
        exact getPendingPartialWithdrawals_loop_run rest _ _ _
          (appendWithdrawal_run run room appendedOk) rest'
      · exact getPendingPartialWithdrawals_loop_run rest _ _ _ run computed

theorem getValidatorsSweepWithdrawals_loop_run {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit start : Nat} :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    LoopRun limit prior start withdrawals next →
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
      processed = .ok result →
    LoopRun limit prior start result.1 result.2.1
  | 0, _, _, _, _, _, run, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact run
  | visits + 1, _, _, _, _, _, run, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact run
    · rename_i room
      simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, computed⟩ := computed
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_run visits _ _ _ _
          (appendWithdrawal_run run room appendedOk) rest
      · split at computed
        · simp only [bind_ok_iff, liftAccessor_ok] at computed
          obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
          exact getValidatorsSweepWithdrawals_loop_run visits _ _ _ _
            (appendWithdrawal_run run room appendedOk) rest
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
            at computed
          obtain ⟨_, _, rest⟩ := computed
          exact getValidatorsSweepWithdrawals_loop_run visits _ _ _ _ run rest

/-- The limit of a loop that leaves one place in the payload. -/
theorem room_of_subChecked {limit : UInt64}
    (computed : liftAccessor (liftArith (subChecked preset.MAX_WITHDRAWALS_PER_PAYLOAD 1)) =
      .ok limit) : limit.toNat + 1 = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
  simp only [liftAccessor_ok, liftArith, mapError_ok_iff, subChecked_ok_iff] at computed
  simp at computed
  omega

theorem LoopRun.weaken {limit limit' start : Nat} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} (run : LoopRun limit prior start withdrawals next)
    (le : limit ≤ limit') : LoopRun limit' prior start withdrawals next :=
  ⟨Nat.le_trans run.1 le, run.2⟩

theorem getBuilderWithdrawals_run {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (computed :
      getBuilderWithdrawals state gloas start prior = .ok (withdrawals, next, processed)) :
    LoopRun preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat prior start.toNat withdrawals next := by
  unfold getBuilderWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨limit, limitOk, _, fits, loopOk⟩ := computed
  have room := room_of_subChecked limitOk
  exact (getBuilderWithdrawals_loop_run _ _ _ _ (loopRun_start fits) loopOk).weaken (by omega)

theorem getBuildersSweepWithdrawals_run {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok (withdrawals, next, processed)) :
    LoopRun preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat prior start.toNat withdrawals next := by
  unfold getBuildersSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨limit, limitOk, _, fits, loopOk⟩ := computed
  have room := room_of_subChecked limitOk
  exact (getBuildersSweepWithdrawals_loop_run _ _ _ _ _ (loopRun_start fits) loopOk).weaken
    (by omega)

theorem getPendingPartialWithdrawals_run {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {start : WithdrawalIndex} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok (withdrawals, next, processed)) :
    LoopRun preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat prior start.toNat withdrawals next := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨limit, limitOk, _, fits, loopOk⟩ := computed
  have room := room_of_subChecked limitOk
  exact (getPendingPartialWithdrawals_loop_run _ _ _ _ (loopRun_start fits) loopOk).weaken
    (by omega)

/-- One read of the pending partial withdrawals pays at most the partials of one sweep. -/
theorem getPendingPartialWithdrawals_size_le {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {start : WithdrawalIndex} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok (withdrawals, next, processed)) :
    withdrawals.size ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨room, _, _, fits, loopOk⟩ := computed
  have run := (getPendingPartialWithdrawals_loop_run _ _ _ _ (loopRun_start fits) loopOk).1
  have := Nat.min_le_left (prior.size + preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
    room.toNat
  dsimp only at run
  omega

theorem getValidatorsSweepWithdrawals_run {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {start : WithdrawalIndex} {prior withdrawals : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (computed : getValidatorsSweepWithdrawals state capella start prior =
      .ok (withdrawals, next, processed)) :
    LoopRun preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat prior start.toNat withdrawals next := by
  unfold getValidatorsSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, fits, loopOk⟩ := computed
  exact getValidatorsSweepWithdrawals_loop_run _ _ _ _ _ (loopRun_start (Nat.le_of_lt fits))
    loopOk

/-- A part of the expected withdrawals counts up from its start, and the next index follows. -/
theorem part_run {limit : Nat} {prior withdrawals : Array Withdrawal}
    {start next : WithdrawalIndex} (run : LoopRun limit prior start.toNat withdrawals next) :
    ConsecutiveFrom start.toNat withdrawals ∧ next.toNat = start.toNat + withdrawals.size :=
  run.2

/-- The expected withdrawals number at most the most per payload.

Their indices count up by one from the next withdrawal index of the state. -/
theorem getExpectedWithdrawals_run {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals state capella = .ok expected) :
    expected.withdrawals.size ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat ∧
      ConsecutiveFrom (state.nextWithdrawalIndex capella).toNat expected.withdrawals := by
  unfold getExpectedWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
  have one : ConsecutiveFrom (state.nextWithdrawalIndex capella).toNat builders ∧
      index1.toNat = (state.nextWithdrawalIndex capella).toNat + builders.size := by
    split at buildersOk
    · exact part_run (getBuilderWithdrawals_run buildersOk)
    · simp only [Except.ok.injEq, Prod.mk.injEq] at buildersOk
      obtain ⟨rfl, rfl, rfl⟩ := buildersOk
      exact ⟨consecutiveFrom_empty _, by simp⟩
  have two : ConsecutiveFrom index1.toNat partials ∧
      index2.toNat = index1.toNat + partials.size := by
    split at partialsOk
    · exact part_run (getPendingPartialWithdrawals_run partialsOk)
    · simp only [Except.ok.injEq, Prod.mk.injEq] at partialsOk
      obtain ⟨rfl, rfl, rfl⟩ := partialsOk
      exact ⟨consecutiveFrom_empty _, by simp⟩
  have three : ConsecutiveFrom index2.toNat buildersSweep ∧
      index3.toNat = index2.toNat + buildersSweep.size := by
    split at buildersSweepOk
    · exact part_run (getBuildersSweepWithdrawals_run buildersSweepOk)
    · simp only [Except.ok.injEq, Prod.mk.injEq] at buildersSweepOk
      obtain ⟨rfl, rfl, rfl⟩ := buildersSweepOk
      exact ⟨consecutiveFrom_empty _, by simp⟩
  have four := getValidatorsSweepWithdrawals_run sweepOk
  refine ⟨by have := four.1; simp only [Array.size_append] at this ⊢; omega, ?_⟩
  refine ((one.1.append ?_).append ?_).append ?_
  · rw [← one.2]
    exact two.1
  · rw [Array.size_append, ← Nat.add_assoc, ← one.2, ← two.2]
    exact three.1
  · rw [Array.size_append, Array.size_append, ← Nat.add_assoc, ← Nat.add_assoc, ← one.2,
      ← two.2, ← three.2]
    exact four.2.1

/-- The state expects at most the most withdrawals per payload. -/
theorem getExpectedWithdrawals_size {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals state capella = .ok expected) :
    expected.withdrawals.size ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat :=
  (getExpectedWithdrawals_run computed).1

/-- The expected withdrawals count up by one from the next withdrawal index of the state. -/
theorem getExpectedWithdrawals_index {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals state capella = .ok expected) (i : Nat)
    (h : i < expected.withdrawals.size) :
    expected.withdrawals[i].index.toNat = (state.nextWithdrawalIndex capella).toNat + i :=
  (getExpectedWithdrawals_run computed).2 i h

/-! ## Processing the withdrawals -/

/-- The values of one withdrawal, which lowers the balance of a builder or of a validator. -/
structure ApplyWithdrawalRun (state : BeaconState preset fork) (withdrawal : Withdrawal) where
  /-- The record of the builder that the withdrawal names, whose balance the result lowers.

  Nothing constrains it when the withdrawal names no builder. -/
  builder : Builder
  /-- From Gloas, for an index with the builder flag, the lookup of its builder succeeds.

  The lookup reads the state, and gives this record. -/
  builderOk : ∀ named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true,
    getBuilder state named.1 (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex) =
      .ok builder
  /-- The state after the balance of the validator that the withdrawal names is lowered.

  Nothing constrains it when the withdrawal names a builder. -/
  next : BeaconState preset fork
  /-- Before Gloas, or for an index without the builder flag, the lowering of a balance succeeds.

  The lowering starts from the state, and gives this next state. -/
  nextOk : ¬(.glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) →
    decreaseBalance state withdrawal.validatorIndex withdrawal.amount = .ok next

/-- The state after one withdrawal, from its values.

From Gloas, an index with the builder flag lowers the balance of its builder, but not below 0.

Any other index gives the state after the lowering of the balance of its validator. -/
abbrev ApplyWithdrawalRun.result {state : BeaconState preset fork} {withdrawal : Withdrawal}
    (run : ApplyWithdrawalRun state withdrawal) : BeaconState preset fork :=
  if named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true then
    state.putBuilder named.1 (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat
      (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp (run.builderOk named))).1
      { run.builder with balance := saturatingSub run.builder.balance withdrawal.amount }
  else run.next

/-- A successful withdrawal returns the result of its values.

From Gloas, an index with the builder flag lowers the balance of its builder, but not below 0.

Any other index lowers the balance of its validator, also not below 0. -/
theorem applyWithdrawal_steps {state after : BeaconState preset fork} {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) :
    ∃ run : ApplyWithdrawalRun state withdrawal, after = run.result := by
  unfold applyWithdrawal at computed
  split at computed
  · rename_i named
    simp only [bind_ok_iff] at computed
    obtain ⟨builder, found, set⟩ := computed
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    -- The values constrain the state after a lowering only when the withdrawal names no builder.
    --
    -- So any state fills that field, and the proof gives the state before.
    exact ⟨⟨builder, fun _ => found, state, fun other => absurd named other⟩,
      by rw [ApplyWithdrawalRun.result, dite_eq_left named]⟩
  · rename_i other
    -- The values constrain the record of a builder only from Gloas, for an index with the flag.
    --
    -- So any record fills that field, and the proof gives one of default values.
    exact ⟨⟨⟨default, default, default, default, default, default, default⟩,
      fun named => absurd named other, after, fun _ => computed⟩,
      by rw [ApplyWithdrawalRun.result, dite_eq_right other]⟩

/-- Given its values, a withdrawal succeeds and returns their result. -/
theorem applyWithdrawal_eq_result {state : BeaconState preset fork} {withdrawal : Withdrawal}
    (run : ApplyWithdrawalRun state withdrawal) :
    applyWithdrawal state withdrawal = .ok run.result := by
  by_cases named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true
  · have inside :=
      (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp (run.builderOk named))).1
    rw [ApplyWithdrawalRun.result, dite_eq_left named, applyWithdrawal, dite_eq_left named]
    simp only [run.builderOk named, bind, Except.bind, BeaconState.setBuilder, inside,
      ↓reduceDIte]
  · rw [ApplyWithdrawalRun.result, dite_eq_right named, applyWithdrawal, dite_eq_right named]
    exact run.nextOk named

/-- A successful withdrawal has values, and one of its two cases holds.

From Gloas, an index with the builder flag lowers the balance of its builder, but not below 0.

Any other index lowers the balance of its validator, also not below 0. -/
theorem applyWithdrawal_cases {state after : BeaconState preset fork} {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) :
    ∃ run : ApplyWithdrawalRun state withdrawal,
      (∃ (named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) (inside :
          (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat <
            (state.builders named.1).data.size),
        after = state.putBuilder named.1
          (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat inside
          { run.builder with balance := saturatingSub run.builder.balance withdrawal.amount }) ∨
      (¬(.glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) ∧
        decreaseBalance state withdrawal.validatorIndex withdrawal.amount = .ok after) := by
  obtain ⟨run, rfl⟩ := applyWithdrawal_steps computed
  refine ⟨run, ?_⟩
  by_cases named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true
  · exact .inl ⟨named, _, by rw [ApplyWithdrawalRun.result, dite_eq_left named]⟩
  · refine .inr ⟨named, ?_⟩
    rw [ApplyWithdrawalRun.result, dite_eq_right named]
    exact run.nextOk named

/-- Applying one withdrawal keeps the sizes. -/
theorem sameSizes_applyWithdrawal {state after : BeaconState preset fork}
    {withdrawal : Withdrawal} (computed : applyWithdrawal state withdrawal = .ok after) :
    SameSizes state after := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · exact ⟨rfl, rfl⟩
  · exact sameSizes_decreaseBalance lowered

/-- Applying withdrawals keeps the sizes. -/
theorem sameSizes_applyWithdrawals {state after : BeaconState preset fork}
    {withdrawals : Array Withdrawal} (computed : applyWithdrawals state withdrawals = .ok after) :
    SameSizes state after := by
  unfold applyWithdrawals at computed
  rw [← Array.foldlM_toList] at computed
  exact foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
    (fun _ _ _ ok => sameSizes_applyWithdrawal ok) computed

/-- Moving the next withdrawal index keeps the sizes and the recorded withdrawals. -/
theorem updateNextWithdrawalIndex_frame {state after : BeaconState preset fork}
    {withdrawals : Array Withdrawal}
    (computed : updateNextWithdrawalIndex state withdrawals = .ok after) :
    SameSizes state after ∧
      after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals := by
  unfold updateNextWithdrawalIndex at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · cases computed
    exact ⟨SameSizes.refl state, rfl⟩

/-- Moving the start of the next sweep keeps the sizes and the recorded withdrawals. -/
theorem updateNextWithdrawalValidatorIndex_frame {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {withdrawals : Array Withdrawal}
    (computed : updateNextWithdrawalValidatorIndex state capella withdrawals = .ok after) :
    SameSizes state after ∧
      after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals := by
  unfold updateNextWithdrawalValidatorIndex at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
  · cases computed
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- Moving the start of the next sweep of builders keeps the sizes and the recorded withdrawals.
-/
theorem updateNextWithdrawalBuilderIndex_frame {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {count : UInt64}
    (computed : updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    SameSizes state after ∧
      after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals := by
  unfold updateNextWithdrawalBuilderIndex at computed
  dsimp only at computed
  split at computed
  · cases computed
    exact ⟨SameSizes.refl state, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- From Gloas, a record of the expected withdrawals within their limit sets that field only. -/
theorem updatePayloadExpectedWithdrawals_ok {state after : BeaconState preset fork}
    {withdrawals : Array Withdrawal}
    (computed : updatePayloadExpectedWithdrawals state withdrawals = .ok after) :
    ∃ within : withdrawals.size ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat,
      after = { state with
        payloadExpectedWithdrawals := fun _ => .ofSszList ⟨withdrawals, within⟩ } :=
  by
  unfold updatePayloadExpectedWithdrawals at computed
  split at computed
  · cases computed
    exact ⟨‹_›, rfl⟩
  · cases computed

/-- From Gloas, expected withdrawals within their limit are recorded. -/
theorem updatePayloadExpectedWithdrawals_of_le {state : BeaconState preset fork}
    {withdrawals : Array Withdrawal}
    (within : withdrawals.size ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) :
    updatePayloadExpectedWithdrawals state withdrawals = .ok { state with
      payloadExpectedWithdrawals := fun _ => .ofSszList ⟨withdrawals, within⟩ } :=
  dite_eq_left within

/-- From Gloas, the expected withdrawals are recorded, and the builder withdrawals read leave.

Before Gloas the step keeps the state. -/
theorem recordExpectedWithdrawals_ok {state after : BeaconState preset fork}
    {expected : ExpectedWithdrawals}
    (computed : (if gloas : .glamsterdam ≤ fork then do
        let state ← updatePayloadExpectedWithdrawals state expected.withdrawals
        pure (updateBuilderPendingWithdrawals state gloas expected.processedBuilderWithdrawalsCount)
      else pure state) = .ok after) :
    (∃ (gloas : .glamsterdam ≤ fork) (within : expected.withdrawals.size ≤
        preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat),
      after = updateBuilderPendingWithdrawals { state with
          payloadExpectedWithdrawals := fun _ =>
            .ofSszList ⟨expected.withdrawals, within⟩ }
        gloas expected.processedBuilderWithdrawalsCount) ∨
      (¬ .glamsterdam ≤ fork ∧ after = state) := by
  split at computed
  · rename_i gloas
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨recorded, recordedOk, rfl⟩ := computed
    obtain ⟨within, rfl⟩ := updatePayloadExpectedWithdrawals_ok recordedOk
    exact .inl ⟨gloas, within, rfl⟩
  · rename_i before
    cases computed
    exact .inr ⟨before, rfl⟩

/-- Applying the expected withdrawals keeps the sizes.

From Gloas the state then records exactly the withdrawals applied. -/
theorem applyExpectedWithdrawals_frame {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    SameSizes state after ∧ ∀ gloas : .glamsterdam ≤ fork,
      (after.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
    computed
  have one := sameSizes_applyWithdrawals appliedOk
  have two := updateNextWithdrawalIndex_frame indexedOk
  have four := updateNextWithdrawalValidatorIndex_frame last
  have recordedFrame : SameSizes indexed recorded ∧ ∀ gloas : .glamsterdam ≤ fork,
      (recorded.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨before, rfl⟩
    · exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
    · exact ⟨SameSizes.refl _, fun gloas => absurd gloas before⟩
  have three : SameSizes recorded swept ∧ ∀ gloas : .glamsterdam ≤ fork,
      (swept.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
    split at sweptOk
    · have frame := updateNextWithdrawalBuilderIndex_frame sweptOk
      refine ⟨SameSizes.trans ?_ frame.1, fun gloas => ?_⟩
      · split <;> exact ⟨rfl, rfl⟩
      · rw [frame.2, ← recordedFrame.2 gloas]
        split <;> rfl
    · rename_i before
      simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
      subst sweptOk
      refine ⟨?_, fun gloas => absurd gloas before⟩
      split <;> exact ⟨rfl, rfl⟩
  refine ⟨one.trans (two.1.trans (recordedFrame.1.trans (three.1.trans four.1))),
    fun gloas => ?_⟩
  rw [four.2]
  exact three.2 gloas

/-- From Gloas, a block whose parent has no payload changes nothing. -/
theorem processWithdrawals_of_parentEmpty {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
    (gloas : .glamsterdam ≤ fork) (empty : isParentBlockFull state gloas = false) :
    processWithdrawals state capella payload = .ok state := by
  unfold processWithdrawals
  split
  · simp only [empty, Bool.false_eq_true, ↓reduceIte]
    rfl
  · contradiction

/-- Before Gloas, a payload passes the withdrawal step only with the expected withdrawals.

The step then applies them. -/
theorem processWithdrawals_expected {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (before : fork < .glamsterdam)
    (computed : processWithdrawals state capella payload = .ok after) :
    ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals state capella = .ok expected ∧
      ((payload before).withdrawals capella).data = expected.withdrawals ∧
      applyExpectedWithdrawals state capella expected = .ok after := by
  unfold processWithdrawals at computed
  split at computed
  · exact absurd ‹.glamsterdam ≤ fork› (Nat.not_le_of_lt before)
  · simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at computed
    obtain ⟨expected, found, _, carried, applied⟩ := computed
    exact ⟨expected, found, carried, applied⟩

/-- From Gloas, after a parent with its payload, the step applies the expected withdrawals.

The state then records them for the next payload. -/
theorem processWithdrawals_recorded {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (gloas : .glamsterdam ≤ fork) (full : isParentBlockFull state gloas = true)
    (computed : processWithdrawals state capella payload = .ok after) :
    ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals state capella = .ok expected ∧
      applyExpectedWithdrawals state capella expected = .ok after ∧
      (after.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
  unfold processWithdrawals at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨expected, found, applied⟩ := computed
    exact ⟨expected, found, applied, (applyExpectedWithdrawals_frame applied).2 gloas⟩
  · contradiction

/-- A relation holds across the withdrawal step when it holds of the state to itself.

It must also hold across the expected withdrawals.

The step either keeps the state or applies the expected withdrawals. -/
theorem processWithdrawals_of {state after : BeaconState preset fork}
    (R : BeaconState preset fork → BeaconState preset fork → Prop) (refl : R state state)
    {capella : .shapella ≤ fork}
    (applied : ∀ {expected : ExpectedWithdrawals},
      getExpectedWithdrawals state capella = .ok expected →
      applyExpectedWithdrawals state capella expected = .ok after → R state after)
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    R state after := by
  by_cases gloas : .glamsterdam ≤ fork
  · cases full : isParentBlockFull state gloas
    · rw [processWithdrawals_of_parentEmpty payload gloas full] at computed
      obtain rfl := Except.ok.inj computed
      exact refl
    · obtain ⟨_, expectedOk, appliedOk, -⟩ := processWithdrawals_recorded gloas full computed
      exact applied expectedOk appliedOk
  · obtain ⟨_, expectedOk, _, appliedOk⟩ :=
      processWithdrawals_expected (Nat.lt_of_not_le gloas) computed
    exact applied expectedOk appliedOk

/-- The withdrawal step keeps the sizes. -/
theorem sameSizes_processWithdrawals {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    SameSizes state after :=
  processWithdrawals_of SameSizes (SameSizes.refl state)
    (fun _ applied => (applyExpectedWithdrawals_frame applied).1) computed

/-! ## The balances that the withdrawals lower -/

/-- The total amount that some withdrawals take from one validator. -/
def withdrawnFrom (withdrawals : Array Withdrawal) (index : ValidatorIndex) : Nat :=
  ((withdrawals.toList.filter fun withdrawal => withdrawal.validatorIndex = index).map
    fun withdrawal => withdrawal.amount.toNat).sum

/-- Withdrawals that never name an index take nothing from it. -/
theorem withdrawnFrom_eq_zero {withdrawals : Array Withdrawal} {index : ValidatorIndex}
    (apart : ∀ withdrawal ∈ withdrawals.toList, withdrawal.validatorIndex ≠ index) :
    withdrawnFrom withdrawals index = 0 := by
  unfold withdrawnFrom
  rw [List.filter_eq_nil_iff.mpr fun withdrawal member same =>
    apart withdrawal member (of_decide_eq_true same)]
  rfl

/-- A withdrawal appended at the end adds its amount to the total of its validator only. -/
theorem withdrawnFrom_push (withdrawals : Array Withdrawal) (withdrawal : Withdrawal)
    (index : ValidatorIndex) :
    withdrawnFrom (withdrawals.push withdrawal) index = withdrawnFrom withdrawals index +
      if withdrawal.validatorIndex = index then withdrawal.amount.toNat else 0 := by
  unfold withdrawnFrom
  simp [Array.toList_push, List.filter_append]
  by_cases h : withdrawal.validatorIndex = index <;> simp [h]

/-- A checked sum of what some withdrawals take from one index is its start plus their total. -/
theorem foldlM_withdrawnFrom {index : ValidatorIndex} :
    ∀ (withdrawals : List Withdrawal) (start total : Gwei),
    withdrawals.foldlM (m := Except AccessorError) (fun sum withdrawal =>
      if withdrawal.validatorIndex = index then liftArith (addChecked sum withdrawal.amount)
      else pure sum) start = .ok total →
    total.toNat = start.toNat + withdrawnFrom withdrawals.toArray index := by
  intro l
  induction l with
  | nil =>
    intro start total h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [h, withdrawnFrom]
  | cons w rest ih =>
    intro start total h
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, step, h⟩ := h
    have := ih _ _ h
    by_cases same : w.validatorIndex = index
    · simp only [same, ↓reduceIte, liftArith, mapError_ok_iff, addChecked_ok_iff] at step
      simp [withdrawnFrom, same] at this ⊢
      omega
    · simp only [same, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
      subst step
      simp [withdrawnFrom, same] at this ⊢
      omega

/-- The balance left after some withdrawals, plus what they take, is the balance. -/
theorem getBalanceAfterWithdrawals_ok {state : BeaconState preset fork} {index : ValidatorIndex}
    {withdrawals : Array Withdrawal} {left : Gwei}
    (computed : getBalanceAfterWithdrawals state index withdrawals = .ok left) :
    ∃ balance, state.balances.data[index.toNat]? = some balance ∧
      withdrawnFrom withdrawals index + left.toNat = balance.toNat := by
  unfold getBalanceAfterWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨balance, found, withdrawn, folded, last⟩ := computed
  rw [← Array.foldlM_toList] at folded
  have total := foldlM_withdrawnFrom _ _ _ folded
  unfold getBalance at found
  split at found
  · rename_i read
    simp only [Except.ok.injEq] at found
    subst found
    simp only [liftArith, mapError_ok_iff, subChecked_ok_iff] at last
    refine ⟨_, read, ?_⟩
    simp at total
    omega
  · cases found

/-- An amount within the balance left keeps the total of a validator within its balance. -/
theorem appendWithdrawal_withdrawnFrom {state : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance)
    {prior withdrawals after : Array Withdrawal} {next next' : WithdrawalIndex}
    {target : ValidatorIndex} {address : ExecutionAddress} {amount left : Gwei}
    (bounded : withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat)
    (leftOk : getBalanceAfterWithdrawals state target (prior ++ withdrawals) = .ok left)
    (small : amount.toNat ≤ left.toNat)
    (computed : appendWithdrawal withdrawals next target address amount = .ok (after, next')) :
    withdrawnFrom (prior ++ after) index ≤ balance.toNat := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at computed
  obtain ⟨_, _, rfl, rfl⟩ := computed
  rw [Array.append_push, withdrawnFrom_push]
  split
  · rename_i same
    subst same
    obtain ⟨_, read, sum⟩ := getBalanceAfterWithdrawals_ok leftOk
    rw [found, Option.some.injEq] at read
    subst read
    dsimp only
    omega
  · simpa using bounded

/-- A difference that does not wrap is at most the first operand. -/
theorem toNat_sub_le_self {a b : UInt64} (le : b ≤ a) : (a - b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ le]
  omega

/-- The minimum of a difference that does not wrap and any value is at most the first operand. -/
theorem toNat_min_sub_le_self {a b c : UInt64} (lt : b < a) : (min (a - b) c).toNat ≤ a.toNat := by
  have := toNat_sub_le_self (UInt64.le_of_lt lt)
  rw [UInt64.min_def]
  split
  · exact this
  · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›)
    omega

/-- The loop of the queued partial withdrawals keeps the total of a validator within its balance. -/
theorem getPendingPartialWithdrawals_loop_withdrawnFrom {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {index : ValidatorIndex}
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat →
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    withdrawnFrom (prior ++ result.1) index ≤ balance.toNat
  | [], _, _, _, _, bounded, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact bounded
  | pending :: rest, _, _, _, _, bounded, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact bounded
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, left, leftOk, computed⟩ := computed
      split at computed
      · rename_i eligible
        simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
          at eligible
        exact getPendingPartialWithdrawals_loop_withdrawnFrom found rest _ _ _
          (appendWithdrawal_withdrawnFrom found bounded (liftAccessor_ok.mp leftOk)
            (toNat_min_sub_le_self eligible.2)
            appendedOk) rest'
      · exact getPendingPartialWithdrawals_loop_withdrawnFrom found rest _ _ _ bounded computed

/-- The loop of the sweep keeps the total of a validator within its balance. -/
theorem getValidatorsSweepWithdrawals_loop_withdrawnFrom {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} {index : ValidatorIndex}
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (target : ValidatorIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat →
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next target
      processed = .ok result →
    withdrawnFrom (prior ++ result.1) index ≤ balance.toNat
  | 0, _, _, _, _, _, bounded, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact bounded
  | visits + 1, _, _, _, _, _, bounded, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact bounded
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, left, leftOk, computed⟩ := computed
      have leftOk := liftAccessor_ok.mp leftOk
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_withdrawnFrom found visits _ _ _ _
          (appendWithdrawal_withdrawnFrom found bounded leftOk (Nat.le_refl _) appendedOk) rest
      · split at computed
        · rename_i excess
          simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq]
            at excess
          simp only [bind_ok_iff, liftAccessor_ok] at computed
          obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
          exact getValidatorsSweepWithdrawals_loop_withdrawnFrom found visits _ _ _ _
            (appendWithdrawal_withdrawnFrom found bounded leftOk
              (toNat_sub_le_self (UInt64.le_of_lt excess.2)) appendedOk) rest
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
            at computed
          obtain ⟨_, _, rest⟩ := computed
          exact getValidatorsSweepWithdrawals_loop_withdrawnFrom found visits _ _ _ _ bounded rest

/-- A withdrawal at the front adds its amount to the total of its validator only. -/
theorem withdrawnFrom_cons (withdrawal : Withdrawal) (rest : List Withdrawal)
    (index : ValidatorIndex) :
    withdrawnFrom (withdrawal :: rest).toArray index =
      (if withdrawal.validatorIndex = index then withdrawal.amount.toNat else 0) +
        withdrawnFrom rest.toArray index := by
  unfold withdrawnFrom
  by_cases h : withdrawal.validatorIndex = index <;> simp [h]

/-- Withdrawals within a validator's balance lower it by exactly their total.

This holds before Gloas, and from Gloas for an index that names no builder.

From Gloas the withdrawals of builders change no balance of a validator. -/
theorem applyWithdrawals_balance {index : ValidatorIndex}
    (named : fork < .glamsterdam ∨ isBuilderIndex index = false) :
    ∀ (withdrawals : List Withdrawal) (state after : BeaconState preset fork) (balance : Gwei),
    withdrawals.foldlM applyWithdrawal state = .ok after →
    state.balances.data[index.toNat]? = some balance →
    withdrawnFrom withdrawals.toArray index ≤ balance.toNat →
    (after.balances.data[index.toNat]?).map UInt64.toNat =
      some (balance.toNat - withdrawnFrom withdrawals.toArray index)
  | [], state, after, balance, computed, found, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [found, withdrawnFrom]
  | withdrawal :: rest, state, after, balance, computed, found, bounded => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, restOk⟩ := computed
    rw [withdrawnFrom_cons] at bounded ⊢
    obtain ⟨_, ⟨builder, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases step
    · -- A withdrawal of a builder changes only the registry of builders.
      have other : withdrawal.validatorIndex ≠ index := fun same => by
        rcases named with before | notBuilder
        · exact Nat.not_le_of_lt before builder.1
        · rw [same, notBuilder] at builder
          exact Bool.false_ne_true builder.2
      simp only [other, ↓reduceIte, Nat.zero_add] at bounded ⊢
      exact applyWithdrawals_balance named rest _ after balance restOk found bounded
    · simp only [decreaseBalance, bind_ok_iff] at lowered
      obtain ⟨old, oldOk, set⟩ := lowered
      obtain ⟨inside, rfl⟩ := setBalance_ok set
      by_cases same : withdrawal.validatorIndex = index
      · simp only [same, ↓reduceIte] at bounded ⊢
        subst same
        simp only [getBalance, found, Except.ok.injEq] at oldOk
        subst oldOk
        have inRange := (Array.getElem?_eq_some_iff.mp found).1
        rw [applyWithdrawals_balance named rest _ after
          (saturatingSub balance withdrawal.amount) restOk
          (by simp [BeaconState.putBalance, inRange]) (by rw [toNat_saturatingSub]; omega),
          toNat_saturatingSub]
        congr 1
        omega
      · simp only [same, ↓reduceIte, Nat.zero_add] at bounded ⊢
        have apart : withdrawal.validatorIndex.toNat ≠ index.toNat :=
          fun h => same (UInt64.toNat_inj.mp h)
        exact applyWithdrawals_balance named rest _ after balance restOk
          (by simp [BeaconState.putBalance, apart, found]) bounded

/-- Moving the start of the next sweep of builders keeps the balances and the builders. -/
theorem updateNextWithdrawalBuilderIndex_balances {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {count : UInt64}
    (computed : updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    after.balances = state.balances ∧ after.builders = state.builders := by
  unfold updateNextWithdrawalBuilderIndex at computed
  dsimp only at computed
  split at computed
  · cases computed
    exact ⟨rfl, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨rfl, rfl⟩

/-- One withdrawal changes only the balances and the builders. -/
theorem applyWithdrawal_eq {state after : BeaconState preset fork} {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) :
    after = { state with balances := after.balances, builders := after.builders } := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · rfl
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    rfl

/-- After the withdrawals themselves, the steps that apply them keep three fields.

They keep the balances, the builders and the pending payments of builders.

From Gloas they drop the queued builder withdrawals that were read, and keep the others. -/
private theorem applyExpectedWithdrawals_after {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    ∃ applied, applyWithdrawals state expected.withdrawals = .ok applied ∧
      after.balances = applied.balances ∧ after.builders = applied.builders ∧
      after.builderPendingPayments = applied.builderPendingPayments ∧
      ∀ gloas : .glamsterdam ≤ fork, (after.builderPendingWithdrawals gloas).data.toList =
        (applied.builderPendingWithdrawals gloas).data.toList.drop
          expected.processedBuilderWithdrawalsCount.toNat := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
    computed
  refine ⟨applied, appliedOk, ?_⟩
  -- Recording the next withdrawal index changes none of the four fields.
  have one : indexed.balances = applied.balances ∧ indexed.builders = applied.builders ∧
      indexed.builderPendingPayments = applied.builderPendingPayments ∧
      indexed.builderPendingWithdrawals = applied.builderPendingWithdrawals := by
    unfold updateNextWithdrawalIndex at indexedOk
    split at indexedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨_, _, rfl⟩ := indexedOk
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases indexedOk
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- The sweep of builders only moves its start.
  have moved : ∀ (gloas : .glamsterdam ≤ fork) (before after : BeaconState preset fork)
      (count : UInt64), updateNextWithdrawalBuilderIndex before gloas count = .ok after →
      after = before ∨ ∃ next, after = { before with nextWithdrawalBuilderIndex := next } := by
    intro gloas before after count computed
    unfold updateNextWithdrawalBuilderIndex at computed
    dsimp only at computed
    split at computed
    · cases computed
      exact .inl rfl
    · obtain ⟨_, _, built⟩ := bind_ok_iff.mp computed
      cases built
      exact .inr ⟨_, rfl⟩
  -- The queued withdrawals that were read leave the queue.
  have two : swept.balances = indexed.balances ∧ swept.builders = indexed.builders ∧
      swept.builderPendingPayments = indexed.builderPendingPayments ∧
      ∀ gloas : .glamsterdam ≤ fork, (swept.builderPendingWithdrawals gloas).data.toList =
        (indexed.builderPendingWithdrawals gloas).data.toList.drop
          expected.processedBuilderWithdrawalsCount.toNat := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨gloas, within, rfl⟩ | ⟨gloas, rfl⟩
    · have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
      simp only [gloas, electra, ↓reduceDIte] at sweptOk
      have queue : ((updatePendingPartialWithdrawals
          (updateBuilderPendingWithdrawals { indexed with
              payloadExpectedWithdrawals := fun _ =>
                .ofSszList ⟨expected.withdrawals, within⟩ }
            gloas expected.processedBuilderWithdrawalsCount) electra
          expected.processedPartialWithdrawalsCount).builderPendingWithdrawals gloas).data.toList =
          (indexed.builderPendingWithdrawals gloas).data.toList.drop
            expected.processedBuilderWithdrawalsCount.toNat := by
        simp only [updatePendingPartialWithdrawals, updateBuilderPendingWithdrawals,
          Array.toList_extract, List.extract_eq_take_drop]
        exact List.take_of_length_le (by simp)
      rcases moved gloas _ _ _ sweptOk with rfl | ⟨_, rfl⟩
      · exact ⟨rfl, rfl, rfl, fun _ => queue⟩
      · exact ⟨rfl, rfl, rfl, fun _ => queue⟩
    · simp only [gloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at sweptOk
      subst sweptOk
      refine ⟨?_, ?_, ?_, fun h => absurd h gloas⟩
      all_goals (split <;> (try split) <;> rfl)
  unfold updateNextWithdrawalValidatorIndex at last
  simp only [bind_ok_iff] at last
  obtain ⟨_, _, last⟩ := last
  split at last
  · cases last
  · cases last
    exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      fun gloas => by rw [two.2.2.2 gloas, one.2.2.2]⟩

/-- From Capella, only the withdrawals themselves change the balances and the builders. -/
theorem applyExpectedWithdrawals_balances {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    ∃ applied, applyWithdrawals state expected.withdrawals = .ok applied ∧
      after.balances = applied.balances ∧ after.builders = applied.builders := by
  obtain ⟨applied, appliedOk, balances, builders, -⟩ := applyExpectedWithdrawals_after computed
  exact ⟨applied, appliedOk, balances, builders⟩

/-- From Gloas, the expected withdrawals keep the pending payments of builders.

They drop from the front of the queue of builder withdrawals as many as they record as read.

They keep the others. -/
theorem applyExpectedWithdrawals_builderQueues {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals} (gloas : .glamsterdam ≤ fork)
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    after.builderPendingPayments = state.builderPendingPayments ∧
      (after.builderPendingWithdrawals gloas).data.toList =
        (state.builderPendingWithdrawals gloas).data.toList.drop
          expected.processedBuilderWithdrawalsCount.toNat := by
  obtain ⟨applied, appliedOk, -, -, payments, queue⟩ := applyExpectedWithdrawals_after computed
  -- Applying the withdrawals keeps both queues.
  have kept : applied.builderPendingPayments = state.builderPendingPayments ∧
      applied.builderPendingWithdrawals = state.builderPendingWithdrawals := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    refine foldlM_ok_invariant (fun s => s.builderPendingPayments = state.builderPendingPayments ∧
      s.builderPendingWithdrawals = state.builderPendingWithdrawals)
      (fun _ _ _ holds ok => ?_) ⟨rfl, rfl⟩ appliedOk
    rw [applyWithdrawal_eq ok]
    exact holds
  exact ⟨payments.trans kept.1, by rw [queue gloas, kept.2]⟩

/-- From Gloas, the withdrawals of a block keep the pending payments. -/
theorem processWithdrawals_payments {state after : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork)
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    after.builderPendingPayments = state.builderPendingPayments :=
  processWithdrawals_of (fun a b => b.builderPendingPayments = a.builderPendingPayments) rfl
    (fun _ applied => (applyExpectedWithdrawals_builderQueues gloas applied).1) computed

section

variable {state : BeaconState preset fork}

/-! ## What the builders withdraw -/

/-- From Gloas, each queued builder withdrawal that a payload pays is one entry of the queue.

It pays the amount of that entry to its fee recipient, under the index that names its builder. -/
theorem getBuilderWithdrawals_loop_pays {prior : Array Withdrawal} {limit : UInt64}
    {whole : List BuilderPendingWithdrawal} :
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    (∀ pending ∈ queue, pending ∈ whole) →
    (∀ withdrawal ∈ withdrawals.toList, ∃ pending ∈ whole,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
      withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount) →
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    ∀ withdrawal ∈ result.1.toList, ∃ pending ∈ whole,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
      withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount
  | [], _, _, _, _, _, pays, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact pays
  | pending :: rest, _, _, _, _, within, pays, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact pays
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      refine getBuilderWithdrawals_loop_pays rest _ _ _
        (fun other member => within other (List.mem_cons_of_mem _ member))
        (fun withdrawal member => ?_) loopOk
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact pays withdrawal member
      · exact ⟨pending, within pending List.mem_cons_self, rfl, rfl, rfl⟩

/-- From Gloas, each queued builder withdrawal of a payload is one entry of the queue.

It pays the amount of that entry to its fee recipient, under the index that names its builder. -/
theorem getBuilderWithdrawals_pays {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex}
    {prior builders : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    (computed : getBuilderWithdrawals state gloas start prior = .ok (builders, next, processed)) :
    ∀ withdrawal ∈ builders.toList,
      ∃ pending ∈ (state.builderPendingWithdrawals gloas).data.toList,
        withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
        withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount := by
  unfold getBuilderWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  exact getBuilderWithdrawals_loop_pays _ _ _ _ (fun _ member => member)
    (fun _ absent => absurd absent (by simp)) loopOk

/-- What the sweep of builders pays one builder, after the withdrawals of the payload before it.

The builder is withdrawable, and it withdraws all of its balance left, which is not zero. -/
private def BuilderSweepPays (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (epoch : Epoch) (before : Array Withdrawal) (withdrawal : Withdrawal) : Prop :=
  ∃ index builder left, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
    getBuilder state gloas index = .ok builder ∧
    getBuilderBalanceAfterWithdrawals state gloas index before = .ok left ∧
    builder.withdrawableEpoch ≤ epoch ∧ 0 < left ∧ withdrawal.amount = left

/-- From Gloas, each withdrawal of the sweep of builders pays by the rule above. -/
private theorem getBuildersSweepWithdrawals_loop_pays {gloas : .glamsterdam ≤ fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count : Nat} {limit : UInt64} :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    (∀ k (inside : k < withdrawals.size),
      BuilderSweepPays state gloas epoch (prior ++ withdrawals.extract 0 k) withdrawals[k]) →
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    ∀ k (inside : k < result.1.size),
      BuilderSweepPays state gloas epoch (prior ++ result.1.extract 0 k) result.1[k]
  | 0, _, _, _, _, _, pays, computed => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact pays
  | visits + 1, withdrawals, next, index, _, _, pays, computed => by
    simp only [getBuildersSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact pays
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨builder, builderOk, left, leftOk, computed⟩ := computed
    split at computed
    · rename_i paid
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, loopOk⟩ := computed
      refine getBuildersSweepWithdrawals_loop_pays visits _ _ _ _ (fun k inside => ?_) loopOk
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      simp only [Array.size_push] at inside
      by_cases old : k < withdrawals.size
      · rw [Array.getElem_push_lt old, Array.extract_push_of_le (by omega)]
        exact pays k old
      · obtain rfl : k = withdrawals.size := by omega
        rw [Array.getElem_push_eq, Array.extract_push_of_le (Nat.le_refl _),
          Array.extract_eq_self_of_le (Nat.le_refl _)]
        exact ⟨index, builder, left, rfl, builderOk, leftOk, paid.1, paid.2, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
      obtain ⟨_, _, loopOk⟩ := computed
      exact getBuildersSweepWithdrawals_loop_pays visits _ _ _ _ pays loopOk

/-- From Gloas, what each withdrawal of the sweep of builders pays.

The builder is withdrawable, and it withdraws all of its balance left, which is not zero.

The balance left is read after the withdrawals before it. -/
theorem getBuildersSweepWithdrawals_pays {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex}
    {prior swept : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok (swept, next, processed)) :
    ∀ k (inside : k < swept.size), ∃ index builder left,
      swept[k].validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      getBuilder state gloas index = .ok builder ∧
      getBuilderBalanceAfterWithdrawals state gloas index (prior ++ swept.extract 0 k) = .ok left ∧
      builder.withdrawableEpoch ≤ getCurrentEpoch state ∧ 0 < left ∧ swept[k].amount = left := by
  unfold getBuildersSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  exact getBuildersSweepWithdrawals_loop_pays _ _ _ _ _
    (fun _ inside => absurd inside (by simp)) loopOk

end

/-! ## The withdrawals that a balance allows -/

/-- Withdrawals that each name a builder. -/
def AllBuilders (withdrawals : Array Withdrawal) : Prop :=
  ∀ withdrawal ∈ withdrawals.toList, isBuilderIndex withdrawal.validatorIndex = true

/-- Withdrawals of builders take nothing from an index that names no builder. -/
theorem withdrawnFrom_of_allBuilders {withdrawals : Array Withdrawal}
    {index : ValidatorIndex}
    (builders : AllBuilders withdrawals) (notBuilder : isBuilderIndex index = false) :
    withdrawnFrom withdrawals index = 0 := by
  refine withdrawnFrom_eq_zero fun withdrawal member same => ?_
  have := builders withdrawal member
  rw [same, notBuilder] at this
  cases this

/-- The total of a validator over two lists of withdrawals is the sum of the two totals. -/
theorem withdrawnFrom_append (first second : Array Withdrawal) (index : ValidatorIndex) :
    withdrawnFrom (first ++ second) index =
      withdrawnFrom first index + withdrawnFrom second index := by
  simp [withdrawnFrom, List.filter_append]

/-- The expected withdrawals take from a validator at most its balance.

This holds before Gloas, and from Gloas for an index that names no builder. -/
theorem getExpectedWithdrawals_withdrawnFrom {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals} {index : ValidatorIndex}
    (named : fork < .glamsterdam ∨ isBuilderIndex index = false)
    (computed : getExpectedWithdrawals state capella = .ok expected)
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    withdrawnFrom expected.withdrawals index ≤ balance.toNat := by
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the withdrawals of builders take nothing from the validator.
    have notBuilder : isBuilderIndex index = false :=
      named.resolve_left (Nat.not_lt_of_le gloas)
    unfold getExpectedWithdrawals at computed
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
      ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
    -- The queued builder withdrawals take nothing from the validator.
    simp only [gloas, ↓reduceDIte] at buildersOk buildersSweepOk
    have one : AllBuilders builders := fun withdrawal member => by
      obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    have two : withdrawnFrom (builders ++ partials) index ≤ balance.toNat := by
      split at partialsOk
      · unfold getPendingPartialWithdrawals at partialsOk
        simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
        obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
        exact getPendingPartialWithdrawals_loop_withdrawnFrom found _ _ _ _
          (by simp [withdrawnFrom_of_allBuilders one notBuilder]) loopOk
      · simp only [Except.ok.injEq, Prod.mk.injEq] at partialsOk
        obtain ⟨rfl, -, -⟩ := partialsOk
        simp [withdrawnFrom_of_allBuilders one notBuilder]
    -- The sweep of builders takes nothing from the validator either.
    have three : AllBuilders buildersSweep := fun withdrawal member => by
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    exact getValidatorsSweepWithdrawals_loop_withdrawnFrom found _ _ _ _ _
      (by simpa [withdrawnFrom_append, withdrawnFrom_of_allBuilders three notBuilder] using two)
      loopOk
  · have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
    unfold getExpectedWithdrawals at computed
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
      ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
    have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
    simp only [noGloas, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at buildersOk buildersSweepOk
    obtain ⟨rfl, rfl, _⟩ := buildersOk
    obtain ⟨rfl, rfl, _⟩ := buildersSweepOk
    have two : withdrawnFrom (#[] ++ partials) index ≤ balance.toNat := by
      split at partialsOk
      · unfold getPendingPartialWithdrawals at partialsOk
        simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
        obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
        exact getPendingPartialWithdrawals_loop_withdrawnFrom found _ _ _ _
          (by simp [withdrawnFrom]) loopOk
      · simp only [Except.ok.injEq, Prod.mk.injEq] at partialsOk
        obtain ⟨rfl, rfl, rfl⟩ := partialsOk
        simp [withdrawnFrom]
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    exact getValidatorsSweepWithdrawals_loop_withdrawnFrom found _ _ _ _ _ (by simpa using two)
      loopOk

/-- Before Gloas, the payload of a withdrawal step never takes more than a balance. -/
theorem processWithdrawals_withdrawnFrom {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (before : fork < .glamsterdam)
    (computed : processWithdrawals state capella payload = .ok after) {index : ValidatorIndex}
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    withdrawnFrom ((payload before).withdrawals capella).data index ≤ balance.toNat := by
  obtain ⟨expected, expectedOk, carried, -⟩ := processWithdrawals_expected before computed
  rw [carried]
  exact getExpectedWithdrawals_withdrawnFrom (.inl before) expectedOk found

/-- Before Gloas, the withdrawal step lowers each balance by exactly what the payload takes from it.

The subtraction does not stop at zero, since the payload never takes more than the balance. -/
theorem processWithdrawals_balance {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (before : fork < .glamsterdam)
    (computed : processWithdrawals state capella payload = .ok after) {index : ValidatorIndex}
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    (after.balances.data[index.toNat]?).map UInt64.toNat =
      some (balance.toNat - withdrawnFrom ((payload before).withdrawals capella).data index) := by
  obtain ⟨expected, expectedOk, carried, appliedOk⟩ := processWithdrawals_expected before computed
  have bounded := getExpectedWithdrawals_withdrawnFrom (.inl before) expectedOk found
  obtain ⟨applied, appliedOk, same, -⟩ := applyExpectedWithdrawals_balances appliedOk
  unfold applyWithdrawals at appliedOk
  rw [← Array.foldlM_toList] at appliedOk
  have lowered := applyWithdrawals_balance (.inl before) _ _ _ _ appliedOk found
    (by simpa using bounded)
  rw [carried, same]
  simpa using lowered

/-! ## The next sweep -/

/-- A full payload starts the next sweep after the validator of its last withdrawal.

The index is that before the sweep wraps around the registry.

An overflow of the index is an error. -/
theorem nextSweepStart_of_full {state : BeaconState preset fork} {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal} {last : Withdrawal} (final : withdrawals.back? = some last)
    (full : withdrawals.size = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) :
    nextSweepStart state capella withdrawals = liftArith (addChecked last.validatorIndex 1) := by
  simp [nextSweepStart, final, full]

/-- A payload that is not full starts the next sweep one sweep after the start of this one.

The index is that before the sweep wraps around the registry.

An overflow of the index is an error. -/
theorem nextSweepStart_of_ne {state : BeaconState preset fork} {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    (notFull : withdrawals.size ≠ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) :
    nextSweepStart state capella withdrawals = liftArith
      (addChecked (state.nextWithdrawalValidatorIndex capella)
        preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP) := by
  unfold nextSweepStart
  split
  · simp [notFull]
  · rfl

/-! ## Full withdrawals -/

/-- A validator can withdraw its whole balance exactly under three conditions.

Its credentials name an address, it is withdrawable by the epoch, and its balance is not zero. -/
theorem isFullyWithdrawableValidator_eq_true_iff {fork : Base.Fork} {validator : Validator}
    {balance : Gwei} {epoch : Epoch} :
    isFullyWithdrawableValidator fork validator balance epoch = true ↔
      hasWithdrawalAddress fork validator = true ∧ validator.withdrawableEpoch ≤ epoch ∧
        0 < balance := by
  simp [isFullyWithdrawableValidator, and_assoc]

/-- Whether the credentials of a validator name an address depends on their first byte and the fork.

The byte `0x01` names one before and after Electra, and the byte `0x02` only from Electra.

No other byte names one. -/
theorem hasWithdrawalAddress_eq_true_iff {validator : Validator} :
    hasWithdrawalAddress fork validator = true ↔
      validator.withdrawalCredentials[0] = 0x01 ∨
        (.pectra ≤ fork ∧ validator.withdrawalCredentials[0] = 0x02) := by
  unfold hasWithdrawalAddress hasExecutionWithdrawalCredential hasEth1WithdrawalCredential
    hasCompoundingWithdrawalCredential isCompoundingWithdrawalCredential
  split <;> simp_all [ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]

/-- Before Electra, a validator whose credentials do not start with `0x01` is not withdrawable.

It is neither fully withdrawable nor partially withdrawable, whatever its balance and the epoch. -/
theorem not_withdrawable_of_lt_pectra (before : fork < .pectra) {validator : Validator}
    (other : validator.withdrawalCredentials[0] ≠ 0x01) (balance : Gwei) (epoch : Epoch) :
    isFullyWithdrawableValidator fork validator balance epoch = false ∧
      isPartiallyWithdrawableValidator preset fork validator balance = false := by
  have noAddress : hasWithdrawalAddress fork validator = false := by
    rw [Bool.eq_false_iff, ne_eq, hasWithdrawalAddress_eq_true_iff]
    exact fun h => h.elim other fun h => absurd h.1 (Nat.not_le_of_lt before)
  simp [isFullyWithdrawableValidator, isPartiallyWithdrawableValidator, noAddress]

/-! ## The latest block header -/

/-- The sweep of validators does not read the latest block header. -/
theorem getValidatorsSweepWithdrawals_loop_latestBlockHeader {state : BeaconState preset fork}
    {header : BeaconBlockHeader} {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat),
    getValidatorsSweepWithdrawals.loop { state with latestBlockHeader := header } prior epoch count
        limit visits withdrawals next index processed =
      getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
        processed
  | 0, _, _, _, _ => rfl
  | visits + 1, withdrawals, next, index, processed => by
    simp only [getValidatorsSweepWithdrawals.loop,
      getValidatorsSweepWithdrawals_loop_latestBlockHeader visits]
    rfl

/-- The queued partial withdrawals do not read the latest block header. -/
theorem getPendingPartialWithdrawals_loop_latestBlockHeader {state : BeaconState preset fork}
    {header : BeaconBlockHeader} {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} :
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat),
    getPendingPartialWithdrawals.loop { state with latestBlockHeader := header } prior epoch limit
        queue withdrawals next processed =
      getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed
  | [], _, _, _ => rfl
  | pending :: rest, withdrawals, next, processed => by
    simp only [getPendingPartialWithdrawals.loop,
      getPendingPartialWithdrawals_loop_latestBlockHeader rest]
    rfl

/-- The sweep of builders does not read the latest block header. -/
theorem getBuildersSweepWithdrawals_loop_latestBlockHeader {state : BeaconState preset fork}
    {header : BeaconBlockHeader} {gloas : .glamsterdam ≤ fork} {prior : Array Withdrawal}
    {epoch : Epoch} {count : Nat} {limit : UInt64} :
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat),
    getBuildersSweepWithdrawals.loop { state with latestBlockHeader := header } gloas prior epoch
        count limit visits withdrawals next index processed =
      getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
        index processed
  | 0, _, _, _, _ => rfl
  | visits + 1, withdrawals, next, index, processed => by
    simp only [getBuildersSweepWithdrawals.loop,
      getBuildersSweepWithdrawals_loop_latestBlockHeader visits]
    rfl

/-- The withdrawals that a state expects do not read its latest block header. -/
theorem getExpectedWithdrawals_latestBlockHeader {state : BeaconState preset fork}
    {header : BeaconBlockHeader} {capella : .shapella ≤ fork} :
    getExpectedWithdrawals { state with latestBlockHeader := header } capella =
      getExpectedWithdrawals state capella := by
  simp only [getExpectedWithdrawals, getBuilderWithdrawals, getBuildersSweepWithdrawals,
    getPendingPartialWithdrawals, getValidatorsSweepWithdrawals,
    getBuildersSweepWithdrawals_loop_latestBlockHeader,
    getPendingPartialWithdrawals_loop_latestBlockHeader,
    getValidatorsSweepWithdrawals_loop_latestBlockHeader]
  rfl

/-- An append below the last index returns the withdrawals with one more and the next index. -/
theorem appendWithdrawal_eq {withdrawals : Array Withdrawal} {next : WithdrawalIndex}
    {index : ValidatorIndex} {address : ExecutionAddress} {amount : Gwei}
    (room : next.toNat + 1 < 2 ^ 64) :
    appendWithdrawal withdrawals next index address amount =
      .ok (withdrawals.push ⟨next, index, address, amount⟩, next + 1) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  simp only [appendWithdrawal, liftArith, Uint64.addChecked, one, room, ↓reduceIte,
    Except.mapError]
  rfl

/-- A checked sum of what withdrawals take from one index passes below 2^64. -/
theorem foldlM_withdrawnFrom_ok {index : ValidatorIndex} :
    ∀ (withdrawals : List Withdrawal) (start : Gwei),
    start.toNat + withdrawnFrom withdrawals.toArray index < 2 ^ 64 →
    ∃ total, withdrawals.foldlM (m := Except AccessorError) (fun sum withdrawal =>
      if withdrawal.validatorIndex = index then liftArith (Uint64.addChecked sum withdrawal.amount)
      else pure sum) start = .ok total
  | [], start, _ => ⟨start, rfl⟩
  | withdrawal :: rest, start, fits => by
    rw [withdrawnFrom_cons] at fits
    rw [List.foldlM_cons]
    by_cases same : withdrawal.validatorIndex = index
    · simp only [same, ↓reduceIte] at fits ⊢
      have sum : (start + withdrawal.amount).toNat = start.toNat + withdrawal.amount.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
      have added : liftArith (Uint64.addChecked start withdrawal.amount) =
          .ok (start + withdrawal.amount) := by
        have fits : start.toNat + withdrawal.amount.toNat < 2 ^ 64 := by omega
        simp only [liftArith, Uint64.addChecked, fits, ↓reduceIte, Except.mapError]
      rw [added, ok_bind]
      exact foldlM_withdrawnFrom_ok rest _ (by omega)
    · simp only [same, ↓reduceIte, Nat.zero_add] at fits ⊢
      exact foldlM_withdrawnFrom_ok rest start fits

/-- The balance left after withdrawals within the balance is read. -/
theorem getBalanceAfterWithdrawals_exists {state : BeaconState preset fork} {index : ValidatorIndex}
    {withdrawals : Array Withdrawal} {balance : Gwei}
    (found : state.balances.data[index.toNat]? = some balance)
    (bounded : withdrawnFrom withdrawals index ≤ balance.toNat) :
    ∃ left, getBalanceAfterWithdrawals state index withdrawals = .ok left := by
  have small := balance.toNat_lt
  obtain ⟨total, folded⟩ := foldlM_withdrawnFrom_ok (index := index) withdrawals.toList 0
    (by simp only [Array.toArray_toList, UInt64.toNat_zero]; simp at small; omega)
  have value := foldlM_withdrawnFrom _ _ _ folded
  simp only [Array.toArray_toList, UInt64.toNat_zero, Nat.zero_add] at value
  have read : getBalance state index = .ok balance := by simp [getBalance, found]
  have le : total ≤ balance := UInt64.le_iff_toNat_le.mpr (by omega)
  refine ⟨balance - total, ?_⟩
  unfold getBalanceAfterWithdrawals
  rw [read, ok_bind, ← Array.foldlM_toList, folded, ok_bind]
  simp only [liftArith, Uint64.subChecked, le, ↓reduceIte, Except.mapError]

/-- At the first difference of unequal withdrawal arrays, all earlier entries agree.

The differing entries can include a missing entry at the end of the shorter array. -/
theorem firstDifference_withdrawals {a b : Array Withdrawal} (ne : a ≠ b) :
    firstDifference a b ≤ min a.size b.size ∧
    (∀ i, i < firstDifference a b → a[i]? = b[i]?) ∧
    a[firstDifference a b]? ≠ b[firstDifference a b]? := by
  unfold firstDifference
  cases h : (a.zip b).findIdx? (fun (x, y) => x != y) with
  | some d =>
    simp only [Option.getD_some]
    obtain ⟨hd, hdiff, hmin⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    have hz : (a.zip b).size = min a.size b.size := Array.size_zip
    have hdlt : d < min a.size b.size := hz ▸ hd
    have hzip : ∀ i (hi : i < min a.size b.size),
        (a.zip b)[i]'(hz ▸ hi) = (a[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)),
          b[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))) :=
      fun i hi => Array.getElem_zip
    refine ⟨Nat.le_of_lt hdlt, ?_, ?_⟩
    · intro i hi
      have hilt : i < min a.size b.size := Nat.lt_trans hi hdlt
      have hnot := hmin i hi
      rw [hzip i hilt] at hnot
      simp only [bne_iff_ne, ne_eq] at hnot
      have heq : a[i]'(Nat.lt_of_lt_of_le hilt (Nat.min_le_left _ _)) =
          b[i]'(Nat.lt_of_lt_of_le hilt (Nat.min_le_right _ _)) :=
        Classical.byContradiction (fun hne => hnot hne)
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hilt (Nat.min_le_left _ _)),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hilt (Nat.min_le_right _ _)), heq]
    · have hd2 := hdiff
      rw [hzip d hdlt] at hd2
      simp only [bne_iff_ne] at hd2
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hdlt (Nat.min_le_left _ _)),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hdlt (Nat.min_le_right _ _))]
      exact fun he => hd2 (Option.some.inj he)
  | none =>
    simp only [Option.getD_none]
    have hnone : ∀ i (hi : i < min a.size b.size),
        a[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)) =
        b[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)) := by
      intro i hi
      have hz : (a.zip b).size = min a.size b.size := Array.size_zip
      have hall := Array.findIdx?_eq_none_iff.mp h
      have hf := hall ((a.zip b)[i]'(hz ▸ hi)) (Array.getElem_mem (hz ▸ hi))
      rw [Array.getElem_zip] at hf
      simpa using hf
    refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro i hi
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)),
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)), hnone i hi]
    · by_cases hsz : a.size = b.size
      · exfalso
        apply ne
        apply Array.ext hsz
        intro i hi1 _
        exact hnone i (by omega)
      · by_cases hlt : a.size < b.size
        · have hmin : min a.size b.size = a.size := Nat.min_eq_left (Nat.le_of_lt hlt)
          rw [hmin, Array.getElem?_eq_none_iff.mpr (Nat.le_refl _),
            Array.getElem?_eq_getElem hlt]
          simp
        · have hgt : b.size < a.size := by omega
          have hmin : min a.size b.size = b.size := Nat.min_eq_right (Nat.le_of_lt hgt)
          rw [hmin, Array.getElem?_eq_none_iff.mpr (Nat.le_refl _),
            Array.getElem?_eq_getElem hgt]
          simp

section
variable {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
  {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}

/-- The fork, the parent and the payload determine when the expected withdrawals apply. -/
theorem processWithdrawals_eq_ok_iff : processWithdrawals state capella payload = .ok after ↔
    (∃ gloas, isParentBlockFull state gloas = false ∧ after = state) ∨
    (∃ expected, getExpectedWithdrawals state capella = .ok expected ∧
      applyExpectedWithdrawals state capella expected = .ok after ∧
      (∀ before, ((payload before).withdrawals capella).data = expected.withdrawals) ∧
      (∀ gloas, isParentBlockFull state gloas = true)) := by
  constructor
  · intro h
    by_cases gloas : .glamsterdam ≤ fork
    · cases full : isParentBlockFull state gloas
      · rw [processWithdrawals_of_parentEmpty payload gloas full] at h
        exact .inl ⟨gloas, full, (Except.ok.inj h).symm⟩
      · obtain ⟨expected, hEX, hAP, -⟩ := processWithdrawals_recorded gloas full h
        exact .inr ⟨expected, hEX, hAP, fun before => (Nat.not_le_of_lt before gloas).elim,
          fun _ => full⟩
    · obtain ⟨expected, hEX, hCD, hAP⟩ := processWithdrawals_expected (Nat.lt_of_not_le gloas) h
      exact .inr ⟨expected, hEX, hAP, fun _ => hCD, fun g => absurd g gloas⟩
  · rintro (⟨gloas, hempty, rfl⟩ | ⟨expected, hEX, hAP, hCD, hFU⟩)
    · exact processWithdrawals_of_parentEmpty payload gloas hempty
    · by_cases gloas : .glamsterdam ≤ fork
      · unfold processWithdrawals
        rw [dite_eq_left gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
        simp [hFU gloas, liftAccessor, hAP, Except.mapError]
      · unfold processWithdrawals
        rw [dite_eq_right gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
        simp [ensure, hCD (Nat.lt_of_not_le gloas), liftAccessor, hAP, Except.mapError]

/-- The first failing check gives the withdrawal error. -/
theorem processWithdrawals_eq_error_iff {e : TransitionError} :
    processWithdrawals state capella payload = .error e ↔
      (∃ before expected, getExpectedWithdrawals state capella = .ok expected ∧
        let carried := ((payload before).withdrawals capella).data
        carried ≠ expected.withdrawals ∧
          e = .wrongWithdrawals (firstDifference carried expected.withdrawals)
            carried.size expected.withdrawals.size) ∨
      (getExpectedWithdrawals state capella = .error e ∧
        ∀ gloas, isParentBlockFull state gloas = true) ∨
      (∃ expected accessorError, getExpectedWithdrawals state capella = .ok expected ∧
        applyExpectedWithdrawals state capella expected = .error accessorError ∧
        e = .accessor accessorError ∧
        (∀ before, ((payload before).withdrawals capella).data = expected.withdrawals) ∧
        (∀ gloas, isParentBlockFull state gloas = true)) := by
  constructor
  · intro h
    by_cases gloas : .glamsterdam ≤ fork
    · cases full : isParentBlockFull state gloas
      · rw [processWithdrawals_of_parentEmpty payload gloas full] at h
        cases h
      · unfold processWithdrawals at h
        rw [dite_eq_left gloas] at h
        cases hEX : getExpectedWithdrawals state capella with
        | error ee =>
          rw [hEX] at h
          dsimp only [Bind.bind, Except.bind] at h
          simp only [full, ↓reduceIte] at h
          exact .inr (.inl ⟨congrArg Except.error (Except.error.inj h), fun _ => full⟩)
        | ok expected =>
          rw [hEX] at h
          dsimp only [Bind.bind, Except.bind] at h
          simp only [full, ↓reduceIte] at h
          cases hAP : applyExpectedWithdrawals state capella expected with
          | error ae =>
            rw [hAP] at h
            simp only [liftAccessor, Except.mapError, Except.error.injEq] at h
            exact .inr (.inr ⟨expected, ae, rfl, hAP, h.symm,
              fun before => (Nat.not_le_of_lt before gloas).elim, fun _ => full⟩)
          | ok _ =>
            rw [hAP] at h
            simp [liftAccessor, Except.mapError] at h
    · unfold processWithdrawals at h
      rw [dite_eq_right gloas] at h
      cases hEX : getExpectedWithdrawals state capella with
      | error ee =>
        rw [hEX] at h
        dsimp only [Bind.bind, Except.bind] at h
        exact .inr (.inl ⟨congrArg Except.error (Except.error.inj h), fun g => absurd g gloas⟩)
      | ok expected =>
        rw [hEX] at h
        dsimp only [Bind.bind, Except.bind] at h
        by_cases hCD :
            ((payload (Nat.lt_of_not_le gloas)).withdrawals capella).data =
              expected.withdrawals
        · cases hAP : applyExpectedWithdrawals state capella expected with
          | error ae =>
            rw [hAP] at h
            simp only [ensure, hCD, ↓reduceIte, liftAccessor,
              Except.mapError, Except.error.injEq] at h
            exact .inr (.inr ⟨expected, ae, rfl, hAP, h.symm, fun _ => hCD,
              fun g => absurd g gloas⟩)
          | ok _ =>
            rw [hAP] at h
            simp [ensure, hCD, liftAccessor, Except.mapError] at h
        · simp only [ensure, hCD, ↓reduceIte, Except.error.injEq] at h
          exact .inl ⟨Nat.lt_of_not_le gloas, expected, rfl, hCD, h.symm⟩
  · rintro (⟨before, expected, hEX, hCD, rfl⟩ | ⟨hEX, hFU⟩ |
      ⟨expected, ae, hEX, hAP, rfl, hCD, hFU⟩)
    · unfold processWithdrawals
      have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
      rw [dite_eq_right notGloas, hEX]
      dsimp only [Bind.bind, Except.bind]
      simp [ensure, hCD]
    · by_cases gloas : .glamsterdam ≤ fork
      · unfold processWithdrawals
        rw [dite_eq_left gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
        simp [hFU gloas]
      · unfold processWithdrawals
        rw [dite_eq_right gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
    · by_cases gloas : .glamsterdam ≤ fork
      · unfold processWithdrawals
        rw [dite_eq_left gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
        simp [hFU gloas, liftAccessor, hAP, Except.mapError]
      · unfold processWithdrawals
        rw [dite_eq_right gloas, hEX]
        dsimp only [Bind.bind, Except.bind]
        simp [ensure, hCD (Nat.lt_of_not_le gloas), liftAccessor, hAP, Except.mapError]

end

private abbrev validatorBalanceTotal (state : BeaconState preset fork) : Nat :=
  (state.balances.data.toList.map (·.toNat)).sum

private theorem sum_set_withdrawals : ∀ (l : List Nat) (i v : Nat) (h : i < l.length),
    (l.set i v).sum + l[i] = l.sum + v
  | [], _, _, h => by simp at h
  | _ :: _, 0, v, _ => by
    simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]
    omega
  | _ :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
    have := sum_set_withdrawals xs i v (by simpa using h)
    omega
-- total validator-balance conservation over a withdrawal list
private theorem foldlM_applyWithdrawal_total :
    ∀ (ws : List Withdrawal) (s af : BeaconState preset fork),
    ws.foldlM applyWithdrawal s = .ok af →
    (∀ (index : ValidatorIndex) (balance : Gwei),
      s.balances.data[index.toNat]? = some balance →
      withdrawnFrom ws.toArray index ≤ balance.toNat) →
    validatorBalanceTotal af +
      (ws.map (fun w => if .glamsterdam ≤ fork ∧ isBuilderIndex w.validatorIndex = true
        then 0 else w.amount.toNat)).sum = validatorBalanceTotal s
  | [], s, af, computed, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst af
    simp
  | w :: rest, s, af, computed, bounded => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, restOk⟩ := computed
    obtain ⟨_, ⟨named, _, hmid⟩ | ⟨notNamed, lowered⟩⟩ := applyWithdrawal_cases step
    · -- builder withdrawal: validator balances unchanged, contribution 0
      have hTV : (if (.glamsterdam ≤ fork ∧ isBuilderIndex w.validatorIndex = true)
          then 0 else w.amount.toNat) = 0 := ite_eq_left named
      have hbal : middle.balances = s.balances := by rw [hmid]; rfl
      have hbound : ∀ (index : ValidatorIndex) (balance : Gwei),
          middle.balances.data[index.toNat]? = some balance →
          withdrawnFrom rest.toArray index ≤ balance.toNat := by
        intro index balance found
        rw [hbal] at found
        have hcons := bounded index balance found
        rw [withdrawnFrom_cons] at hcons
        by_cases same : w.validatorIndex = index
        · simp only [same, ↓reduceIte] at hcons
          omega
        · simp only [same, ↓reduceIte, Nat.zero_add] at hcons
          exact hcons
      have ih := foldlM_applyWithdrawal_total rest middle af restOk hbound
      have totalEq : validatorBalanceTotal middle = validatorBalanceTotal s := by
        unfold validatorBalanceTotal
        rw [hbal]
      rw [totalEq] at ih
      simp only [List.map_cons, List.sum_cons, hTV, Nat.zero_add]
      exact ih
    · -- validator withdrawal: balance lowered by exactly the amount
      obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      have hTV : (if (.glamsterdam ≤ fork ∧ isBuilderIndex w.validatorIndex = true)
          then 0 else w.amount.toNat) = w.amount.toNat := ite_eq_right notNamed
      have hold : s.balances.data[w.validatorIndex.toNat]? =
          some s.balances.data[w.validatorIndex.toNat] :=
        Array.getElem?_eq_getElem inside
      have hle : w.amount.toNat ≤ s.balances.data[w.validatorIndex.toNat].toNat := by
        have hcons := bounded w.validatorIndex _ hold
        rw [withdrawnFrom_cons] at hcons
        simp only [↓reduceIte] at hcons
        omega
      let loweredState := s.putBalance w.validatorIndex.toNat inside
        (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount)
      have hbound : ∀ (index : ValidatorIndex) (balance : Gwei),
          loweredState.balances.data[index.toNat]? = some balance →
          withdrawnFrom rest.toArray index ≤ balance.toNat := by
        intro index balance found
        by_cases same : w.validatorIndex = index
        · subst same
          have hcons := bounded w.validatorIndex _ hold
          rw [withdrawnFrom_cons] at hcons
          simp only [↓reduceIte] at hcons
          have hbal : balance.toNat =
              s.balances.data[w.validatorIndex.toNat].toNat - w.amount.toNat := by
            have h1 : loweredState.balances.data[w.validatorIndex.toNat]? =
                some (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount) := by
              simp [loweredState, BeaconState.putBalance]
            rw [h1] at found
            have h2 := Option.some.inj found
            rw [← h2, toNat_saturatingSub]
          omega
        · have hne : w.validatorIndex.toNat ≠ index.toNat :=
            fun h => same (UInt64.toNat_inj.mp h)
          have hcons := bounded index balance (by
            have h1 : loweredState.balances.data[index.toNat]? =
                s.balances.data[index.toNat]? := by
              simp [loweredState, BeaconState.putBalance, hne]
            rw [h1] at found
            exact found)
          rw [withdrawnFrom_cons] at hcons
          simp only [same, ↓reduceIte, Nat.zero_add] at hcons
          exact hcons
      have ih := foldlM_applyWithdrawal_total rest _ af restOk hbound
      have hTB : validatorBalanceTotal (s.putBalance w.validatorIndex.toNat inside
            (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount)) +
          w.amount.toNat = validatorBalanceTotal s := by
        have hset := sum_set_withdrawals (s.balances.data.toList.map (·.toNat))
          w.validatorIndex.toNat
          (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount).toNat
          (by simp [inside])
        have hget :
            (s.balances.data.toList.map (·.toNat))[w.validatorIndex.toNat]'(by simp [inside]) =
            s.balances.data[w.validatorIndex.toNat].toNat := by
          simp [Array.getElem_toList]
        have hbaldata : (s.putBalance w.validatorIndex.toNat inside
            (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount)).balances.data =
            s.balances.data.set w.validatorIndex.toNat
              (saturatingSub s.balances.data[w.validatorIndex.toNat] w.amount) inside := rfl
        unfold validatorBalanceTotal
        rw [hbaldata, Array.toList_set]
        simp only [List.map_set]
        rw [toNat_saturatingSub, hget] at hset
        have h1 : (((s.balances.data.toList.map (·.toNat)).set w.validatorIndex.toNat
              (s.balances.data[w.validatorIndex.toNat].toNat - w.amount.toNat)).sum +
            w.amount.toNat) + s.balances.data[w.validatorIndex.toNat].toNat =
            (s.balances.data.toList.map (·.toNat)).sum +
            s.balances.data[w.validatorIndex.toNat].toNat := by
          rw [Nat.add_assoc, Nat.add_comm w.amount.toNat _, ← Nat.add_assoc, hset,
            Nat.add_assoc, Nat.sub_add_cancel hle]
        rw [toNat_saturatingSub]
        exact Nat.add_right_cancel h1
      simp only [List.map_cons, List.sum_cons, hTV]
      omega

/-- Funded validator payments debit the total validator balance by their sum. -/
theorem applyExpectedWithdrawals_validatorBalanceTotal {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (applied : applyExpectedWithdrawals state capella expected = .ok after)
    (covered : ∀ (index : ValidatorIndex) (balance : Gwei),
      state.balances.data[index.toNat]? = some balance →
      withdrawnFrom expected.withdrawals index ≤ balance.toNat) :
    (after.balances.data.toList.map (·.toNat)).sum +
      (expected.withdrawals.toList.map (fun withdrawal =>
        if .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true
        then 0 else withdrawal.amount.toNat)).sum =
      (state.balances.data.toList.map (·.toNat)).sum := by
  obtain ⟨withdrawn, paid, balances, _⟩ := applyExpectedWithdrawals_balances applied
  have total := foldlM_applyWithdrawal_total expected.withdrawals.toList state withdrawn
    (by simpa only [Array.foldlM_toList, applyWithdrawals] using paid) (by simpa using covered)
  change validatorBalanceTotal after + _ = _
  rw [show validatorBalanceTotal after = validatorBalanceTotal withdrawn by
    unfold validatorBalanceTotal
    rw [balances]]
  exact total

end EthLib.Consensus
