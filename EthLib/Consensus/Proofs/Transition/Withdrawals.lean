module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Withdrawals

/-!
# Proofs: withdrawals and changes of BLS credentials

A payload passes the withdrawal step only with exactly the withdrawals that the state expects.

The step passes or fails exactly as its checks say, at each fork.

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
theorem eth1WithdrawalCredentials_prefix (address : ExecutionAddress) :
    (eth1WithdrawalCredentials address)[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by
  simp [eth1WithdrawalCredentials]

/-- The address that the new credentials name is the address they were built from. -/
theorem credentialAddress_eth1WithdrawalCredentials (address : ExecutionAddress) :
    credentialAddress (eth1WithdrawalCredentials address) = address := by
  ext i hi
  simp [credentialAddress, eth1WithdrawalCredentials]

/-- A validator with the new credentials has an execution address. -/
theorem hasEth1WithdrawalCredential_eth1WithdrawalCredentials (validator : Validator)
    (address : ExecutionAddress) :
    hasEth1WithdrawalCredential
      { validator with withdrawalCredentials := eth1WithdrawalCredentials address } = true := by
  simp [hasEth1WithdrawalCredential, eth1WithdrawalCredentials_prefix]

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
  /-- The validator has BLS credentials, with the prefix `0x00`.

  The Phase 0 beacon chain specification sets `0x00`, §Constants, Withdrawal prefixes. -/
  blsPrefix : validator.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  /-- Bytes 1 to 31 of the credentials are those of the SHA-256 hash of the key of the change.

  The Capella beacon chain specification checks these bytes, §Block processing. -/
  keyCommitted : ∀ i : Fin 31, validator.withdrawalCredentials[i.val + 1] =
    (Cryptography.Hash.Sha256.hash32 ⟨signed.message.fromBlsPubkey.bytes.toArray⟩)[i.val + 1]
  /-- The domain is computed, under the genesis fork version and the genesis validators root. -/
  domainOk : computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
    (genesisValidatorsRoot := state.genesisValidatorsRoot) = .ok domain
  /-- The signing root is computed. -/
  signingRootOk : computeSigningRoot signed.message domain = .ok signingRoot
  /-- The signature check accepts the signature of the change under its key on that root. -/
  verified : checks.verify signed.message.fromBlsPubkey (bytesOfVector signingRoot)
    signed.signature = true
  /-- The validator gets the credentials that name the address of the change. -/
  nextOk : state.setValidator signed.message.validatorIndex
    { validator with
      withdrawalCredentials := eth1WithdrawalCredentials signed.message.toExecutionAddress } =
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
    hasEth1WithdrawalCredential_eth1WithdrawalCredentials _ _,
    credentialAddress_eth1WithdrawalCredentials _⟩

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
      {result : WithdrawalsPart},
    LoopRun limit.toNat prior start withdrawals next →
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    LoopRun limit.toNat prior start result.withdrawals result.withdrawalIndex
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

theorem getBuildersSweepWithdrawals_loop_run
    {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The prior withdrawals, the epoch, the wrap count `count` and the limit are those of the loop.
    {prior : Array Withdrawal} {epoch : Epoch} {count : Nat}
    {limit : UInt64} {start : Nat} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the builder, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far fit the limit and count up from `start` to the next index.
    LoopRun limit.toNat prior start withdrawals next →
    -- The loop of the sweep of builders gives `result`.
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    -- Its withdrawals fit the limit and count up from `start` to its next index.
    LoopRun limit.toNat prior start result.withdrawals result.withdrawalIndex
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

theorem getPendingPartialWithdrawals_loop_run
    -- A state, the prior withdrawals, the epoch, the limit and the first withdrawal index.
    {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit start : Nat} :
    -- The rest of the queue, the withdrawals so far, the next withdrawal index and the count.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far fit the limit and count up from `start` to the next index.
    LoopRun limit prior start withdrawals next →
    -- The loop of the queued partial withdrawals gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- Its withdrawals fit the limit and count up from `start` to its next index.
    LoopRun limit prior start result.withdrawals result.withdrawalIndex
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

theorem getValidatorsSweepWithdrawals_loop_run
    -- A state, the prior withdrawals, the epoch, the wrap count `count`, the limit, the start.
    {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit start : Nat} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the validator, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far fit the limit and count up from `start` to the next index.
    LoopRun limit prior start withdrawals next →
    -- The loop of the sweep of validators gives `result`.
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
      processed = .ok result →
    -- Its withdrawals fit the limit and count up from `start` to its next index.
    LoopRun limit prior start result.withdrawals result.withdrawalIndex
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
      getBuilderWithdrawals state gloas start prior =
        .ok { withdrawals, withdrawalIndex := next, processedCount := processed }) :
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
      .ok { withdrawals, withdrawalIndex := next, processedCount := processed }) :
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
      .ok { withdrawals, withdrawalIndex := next, processedCount := processed }) :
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
      .ok { withdrawals, withdrawalIndex := next, processedCount := processed }) :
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
      .ok { withdrawals, withdrawalIndex := next, processedCount := processed }) :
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
    · simp only [Except.ok.injEq] at buildersOk
      obtain ⟨rfl, rfl, rfl⟩ := buildersOk
      exact ⟨consecutiveFrom_empty _, by simp⟩
  have two : ConsecutiveFrom index1.toNat partials ∧
      index2.toNat = index1.toNat + partials.size := by
    split at partialsOk
    · exact part_run (getPendingPartialWithdrawals_run partialsOk)
    · simp only [Except.ok.injEq] at partialsOk
      obtain ⟨rfl, rfl, rfl⟩ := partialsOk
      exact ⟨consecutiveFrom_empty _, by simp⟩
  have three : ConsecutiveFrom index2.toNat buildersSweep ∧
      index3.toNat = index2.toNat + buildersSweep.size := by
    split at buildersSweepOk
    · exact part_run (getBuildersSweepWithdrawals_run buildersSweepOk)
    · simp only [Except.ok.injEq] at buildersSweepOk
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
    exact ⟨⟨⟨default, default, default, default, default, default⟩,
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

/-- A successful withdrawal has values, and one of its two cases holds. -/
theorem applyWithdrawal_cases
    -- The states before and after, and the withdrawal.
    {state after : BeaconState preset fork} {withdrawal : Withdrawal}
    -- The withdrawal takes `state` to `after`.
    (computed : applyWithdrawal state withdrawal = .ok after) :
    -- The withdrawal has values `run`.
    ∃ run : ApplyWithdrawalRun state withdrawal,
      -- Either, from Gloas, the index has the builder flag and names a builder of the registry.
      (∃ (named : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) (inside :
          (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat <
            (state.builders named.1).data.size),
        -- Then `after` lowers the balance of that builder by the amount, but not below 0.
        after = state.putBuilder named.1
          (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat inside
          { run.builder with balance := saturatingSub run.builder.balance withdrawal.amount }) ∨
      -- Or the fork is before Gloas, or the index has no builder flag.
      (¬(.glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) ∧
        -- Then `after` lowers the balance of its validator by the amount, also not below 0.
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

/-- From Gloas, the expected withdrawals are recorded, and the builder withdrawals read leave. -/
theorem recordExpectedWithdrawals_ok
    -- The states before and after, and the expected withdrawals.
    {state after : BeaconState preset fork}
    {expected : ExpectedWithdrawals}
    -- The step that records them, from Gloas, takes `state` to `after`.
    (computed : (if gloas : .glamsterdam ≤ fork then do
        let state ← updatePayloadExpectedWithdrawals state expected.withdrawals
        pure (updateBuilderPendingWithdrawals state gloas expected.processedBuilderWithdrawalsCount)
      else pure state) = .ok after) :
    -- Either the fork is Gloas or later, and the withdrawals fit `MAX_WITHDRAWALS_PER_PAYLOAD`.
    (∃ (gloas : .glamsterdam ≤ fork) (within : expected.withdrawals.size ≤
        preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat),
      -- Then `after` records them, and drops the queued builder withdrawals that were read.
      after = updateBuilderPendingWithdrawals { state with
          payloadExpectedWithdrawals := fun _ =>
            .ofSszList ⟨expected.withdrawals, within⟩ }
        gloas expected.processedBuilderWithdrawalsCount) ∨
      -- Or the fork is before Gloas, and the step keeps the state.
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

section
variable {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
  {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}

/-- Before Gloas, the withdrawal step passes exactly when the expected withdrawals apply.

The payload must carry them. -/
theorem processWithdrawals_eq_ok_iff_of_lt (before : fork < .glamsterdam) :
    processWithdrawals state capella payload = .ok after ↔
      ∃ expected, getExpectedWithdrawals state capella = .ok expected ∧
        ((payload before).withdrawals capella).data = expected.withdrawals ∧
        applyExpectedWithdrawals state capella expected = .ok after := by
  unfold processWithdrawals
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  rw [dite_eq_right notGloas]
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, exists_const]

/-- Before Gloas, the withdrawal step fails in the order of its checks. -/
theorem processWithdrawals_eq_error_iff_of_lt
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- An error of the transition.
    {error : TransitionError} :
    -- The withdrawal step fails with `error` exactly when one of the cases below holds.
    processWithdrawals state capella payload = .error error ↔
      -- The expected withdrawals fail with it.
      getExpectedWithdrawals state capella = .error error ∨
      -- Or the expected withdrawals succeed, and `carried` are those that the payload carries.
      ∃ expected, getExpectedWithdrawals state capella = .ok expected ∧
        let carried := ((payload before).withdrawals capella).data
        -- The payload carries others, and the error names their first difference and sizes.
        (carried ≠ expected.withdrawals ∧ error = .wrongWithdrawals
            (firstDifference carried expected.withdrawals) carried.size
            expected.withdrawals.size) ∨
        -- Or the payload carries them, and applying them fails with an accessor error.
        (carried = expected.withdrawals ∧ ∃ accessorError,
          applyExpectedWithdrawals state capella expected = .error accessorError ∧
          error = .accessor accessorError) := by
  unfold processWithdrawals
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  rw [dite_eq_right notGloas]
  dsimp only
  cases expectedOk : getExpectedWithdrawals state capella with
  | error found =>
    simp only [bind, Except.bind, Except.error.injEq, reduceCtorEq, false_and, exists_false,
      or_false]
  | ok expected =>
    simp only [bind, Except.bind, reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left']
    by_cases carried : ((payload before).withdrawals capella).data = expected.withdrawals
    · cases appliedOk : applyExpectedWithdrawals state capella expected <;>
        simp [ensure, carried, liftAccessor, Except.mapError, eq_comm]
    · simp only [ensure, carried, ↓reduceIte, Except.error.injEq, ne_eq, not_false_eq_true,
        true_and, false_and, or_false]
      exact eq_comm

/-- From Gloas, the withdrawal step passes in exactly two ways.

After a parent without its payload, it keeps the state.

After a parent with its payload, it applies the expected withdrawals. -/
theorem processWithdrawals_eq_ok_iff_of_le (gloas : .glamsterdam ≤ fork) :
    processWithdrawals state capella payload = .ok after ↔
      (isParentBlockFull state gloas = false ∧ after = state) ∨
      (isParentBlockFull state gloas = true ∧ ∃ expected,
        getExpectedWithdrawals state capella = .ok expected ∧
        applyExpectedWithdrawals state capella expected = .ok after) := by
  unfold processWithdrawals
  rw [dite_eq_left gloas]
  cases isParentBlockFull state gloas
  · simp [pure, Except.pure, eq_comm]
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, true_and, false_or, bind_ok_iff,
      liftAccessor_ok]

/-- From Gloas, the withdrawal step fails only after a parent with its payload. -/
theorem processWithdrawals_eq_error_iff_of_le
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- An error of the transition.
    {error : TransitionError} :
    -- The withdrawal step fails with `error` exactly when the cases below hold.
    processWithdrawals state capella payload = .error error ↔
      -- The parent has its payload.
      isParentBlockFull state gloas = true ∧
        -- And the expected withdrawals fail with `error`.
        (getExpectedWithdrawals state capella = .error error ∨
          -- Or they succeed, and applying them fails with an accessor error.
          ∃ expected accessorError, getExpectedWithdrawals state capella = .ok expected ∧
            applyExpectedWithdrawals state capella expected = .error accessorError ∧
            error = .accessor accessorError) := by
  unfold processWithdrawals
  rw [dite_eq_left gloas]
  cases isParentBlockFull state gloas
  · simp [pure, Except.pure]
  · cases expectedOk : getExpectedWithdrawals state capella with
    | error found => simp [bind, Except.bind, eq_comm]
    | ok expected =>
      cases appliedOk : applyExpectedWithdrawals state capella expected <;>
        simp [bind, Except.bind, appliedOk, liftAccessor, Except.mapError, eq_comm]

end

/-- From Gloas, a block whose parent has no payload changes nothing. -/
theorem processWithdrawals_of_parentEmpty {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
    (gloas : .glamsterdam ≤ fork) (empty : isParentBlockFull state gloas = false) :
    processWithdrawals state capella payload = .ok state :=
  (processWithdrawals_eq_ok_iff_of_le gloas).mpr (.inl ⟨empty, rfl⟩)

/-- Before Gloas, a payload passes the withdrawal step only with the expected withdrawals.

The step then applies them. -/
theorem processWithdrawals_expected {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (before : fork < .glamsterdam)
    (computed : processWithdrawals state capella payload = .ok after) :
    ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals state capella = .ok expected ∧
      ((payload before).withdrawals capella).data = expected.withdrawals ∧
      applyExpectedWithdrawals state capella expected = .ok after :=
  (processWithdrawals_eq_ok_iff_of_lt before).mp computed

/-- From Gloas, after a parent with its payload, the step applies the expected withdrawals.

The state then records them for the next payload. -/
theorem processWithdrawals_recorded {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (gloas : .glamsterdam ≤ fork) (full : isParentBlockFull state gloas = true)
    (computed : processWithdrawals state capella payload = .ok after) :
    ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals state capella = .ok expected ∧
      applyExpectedWithdrawals state capella expected = .ok after ∧
      (after.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
  obtain (⟨empty, -⟩ | ⟨-, expected, found, applied⟩) :=
    (processWithdrawals_eq_ok_iff_of_le gloas).mp computed
  · rw [full] at empty
    cases empty
  · exact ⟨expected, found, applied, (applyExpectedWithdrawals_frame applied).2 gloas⟩

/-- A relation holds across the withdrawal step when it holds of the state to itself. -/
theorem processWithdrawals_of
    -- The states before and after the step.
    {state after : BeaconState preset fork}
    -- A relation between two states of the fork.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- It relates `state` to itself.
    (refl : R state state)
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The relation holds across the expected withdrawals, once applied.
    (applied : ∀ {expected : ExpectedWithdrawals},
      getExpectedWithdrawals state capella = .ok expected →
      applyExpectedWithdrawals state capella expected = .ok after → R state after)
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The withdrawal step takes `state` to `after`.
    (computed : processWithdrawals state capella payload = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  -- The step either keeps the state or applies the expected withdrawals.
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
theorem appendWithdrawal_withdrawnFrom
    -- A state and a validator index `index`.
    {state : BeaconState preset fork} {index : ValidatorIndex}
    -- The validator at `index` has the balance `balance`.
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance)
    -- The prior withdrawals, the withdrawals so far and after, and the appended values.
    {prior withdrawals after : Array Withdrawal} {next next' : WithdrawalIndex}
    {target : ValidatorIndex} {address : ExecutionAddress} {amount left : Gwei}
    -- The withdrawals before take at most that balance from `index`.
    (bounded : withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat)
    -- The balance of `target` left after them is `left`.
    (leftOk : getBalanceAfterWithdrawals state target (prior ++ withdrawals) = .ok left)
    -- The amount is at most that balance left.
    (small : amount.toNat ≤ left.toNat)
    -- Appending a withdrawal of the amount to `target` gives `after`.
    (computed : appendWithdrawal withdrawals next target address amount = .ok (after, next')) :
    -- The withdrawals after it still take at most the balance from `index`.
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
theorem getPendingPartialWithdrawals_loop_withdrawnFrom
    -- A state, the prior withdrawals, the epoch, the limit and a validator index.
    {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {index : ValidatorIndex}
    -- The validator at `index` has the balance `balance`.
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    -- The rest of the queue, the withdrawals so far, the next withdrawal index and the count.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far take at most that balance from `index`.
    withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat →
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- The withdrawals of the result still take at most the balance from `index`.
    withdrawnFrom (prior ++ result.withdrawals) index ≤ balance.toNat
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
theorem getValidatorsSweepWithdrawals_loop_withdrawnFrom
    -- A state, the prior withdrawals, the epoch, the wrap count `count`, the limit and an index.
    {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} {index : ValidatorIndex}
    -- The validator at `index` has the balance `balance`.
    {balance : Gwei} (found : state.balances.data[index.toNat]? = some balance) :
    -- The visits left, the withdrawals so far, the next index, the visited validator, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (target : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far take at most that balance from `index`.
    withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat →
    -- The loop of the sweep gives `result`.
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next target
      processed = .ok result →
    -- The withdrawals of the result still take at most the balance from `index`.
    withdrawnFrom (prior ++ result.withdrawals) index ≤ balance.toNat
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

/-- Withdrawals within a validator's balance lower it by exactly their total. -/
theorem applyWithdrawals_balance
    {index : ValidatorIndex}
    -- The fork is before Gloas, or the index names no builder.
    (named : fork < .glamsterdam ∨ isBuilderIndex index = false) :
    -- Some withdrawals, the states before and after, and a balance.
    ∀ (withdrawals : List Withdrawal) (state after : BeaconState preset fork) (balance : Gwei),
    -- The withdrawals, one after the other, take `state` to `after`.
    withdrawals.foldlM applyWithdrawal state = .ok after →
    -- The validator at the index has the balance `balance` in `state`.
    state.balances.data[index.toNat]? = some balance →
    -- The withdrawals take at most that balance from the index.
    withdrawnFrom withdrawals.toArray index ≤ balance.toNat →
    -- The balance in `after` is the balance less their total.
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

/-- After the withdrawals themselves, the steps that apply them keep three fields. -/
private theorem applyExpectedWithdrawals_after
    -- The states before and after are `state` and `after`.
    {state after : BeaconState preset fork}
    -- The fork is Capella or later, and `expected` holds the expected withdrawals.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- Applying the expected withdrawals takes `state` to `after`.
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    -- The withdrawals themselves take `state` to a state `applied`.
    ∃ applied, applyWithdrawals state expected.withdrawals = .ok applied ∧
      -- The later steps keep the balances.
      after.balances = applied.balances ∧
      -- They keep the builders.
      after.builders = applied.builders ∧
      -- They keep the pending payments of builders.
      after.builderPendingPayments = applied.builderPendingPayments ∧
      -- From Gloas they drop the queued builder withdrawals that were read, and keep the others.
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

/-- From Gloas, each queued builder withdrawal that a payload pays is one entry of the queue. -/
theorem getBuilderWithdrawals_loop_pays
    -- The prior withdrawals, the limit of the loop and the whole queue.
    {prior : Array Withdrawal} {limit : UInt64}
    {whole : List BuilderPendingWithdrawal} :
    -- The rest of the queue, the withdrawals so far, the next withdrawal index and the count.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- Each entry of the rest is an entry of the whole queue.
    (∀ pending ∈ queue, pending ∈ whole) →
    -- Each withdrawal so far comes from an entry of the whole queue.
    (∀ withdrawal ∈ withdrawals.toList, ∃ pending ∈ whole,
      -- It names the builder of the entry, with the builder flag set.
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
      -- It pays the fee recipient of the entry.
      withdrawal.address = pending.feeRecipient ∧
      -- It pays the amount of the entry.
      withdrawal.amount = pending.amount) →
    -- The loop gives `result`.
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    -- Each withdrawal of the result comes from an entry of the whole queue.
    ∀ withdrawal ∈ result.withdrawals.toList, ∃ pending ∈ whole,
      -- It names the builder of the entry, with the builder flag set.
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
      -- It pays the fee recipient of the entry.
      withdrawal.address = pending.feeRecipient ∧
      -- It pays the amount of the entry.
      withdrawal.amount = pending.amount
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
    -- The queued builder withdrawals are `builders`.
    (computed : getBuilderWithdrawals state gloas start prior =
      .ok { withdrawals := builders, withdrawalIndex := next, processedCount := processed }) :
    -- Each of them comes from an entry `pending` of the queue.
    ∀ withdrawal ∈ builders.toList,
      ∃ pending ∈ (state.builderPendingWithdrawals gloas).data.toList,
        -- It names the builder of that entry.
        withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
        -- It pays the fee recipient of the entry, and its amount.
        withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount := by
  unfold getBuilderWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  exact getBuilderWithdrawals_loop_pays _ _ _ _ (fun _ member => member)
    (fun _ absent => absurd absent (by simp)) loopOk

/-- What the sweep of builders pays one builder, after the withdrawals of the payload before it.

The builder is withdrawable, and it withdraws all of its balance left, which is not zero.

The withdrawal pays the address of the builder. -/
private def BuilderSweepPays (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (epoch : Epoch) (before : Array Withdrawal) (withdrawal : Withdrawal) : Prop :=
  ∃ index builder left, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
    getBuilder state gloas index = .ok builder ∧
    getBuilderBalanceAfterWithdrawals state gloas index before = .ok left ∧
    builder.withdrawableEpoch ≤ epoch ∧ 0 < left ∧ withdrawal.amount = left ∧
    withdrawal.address = builder.executionAddress

/-- From Gloas, each withdrawal of the sweep of builders pays by the rule above. -/
private theorem getBuildersSweepWithdrawals_loop_pays
    -- From Gloas, the prior withdrawals, the epoch, the wrap count `count` and the limit.
    {gloas : .glamsterdam ≤ fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count : Nat} {limit : UInt64} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the builder, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- Each withdrawal so far pays by the rule, after those before it.
    (∀ k (inside : k < withdrawals.size),
      BuilderSweepPays state gloas epoch (prior ++ withdrawals.extract 0 k) withdrawals[k]) →
    -- The loop of the sweep of builders gives `result`.
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    -- Each withdrawal of the result pays by the rule, after those before it.
    ∀ k (inside : k < result.withdrawals.size),
      BuilderSweepPays state gloas epoch (prior ++ result.withdrawals.extract 0 k)
        result.withdrawals[k]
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
        exact ⟨index, builder, left, rfl, builderOk, leftOk, paid.1, paid.2, rfl, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
      obtain ⟨_, _, loopOk⟩ := computed
      exact getBuildersSweepWithdrawals_loop_pays visits _ _ _ _ pays loopOk

/-- From Gloas, the whole sweep of builders pays by the rule above. -/
private theorem getBuildersSweepWithdrawals_rule {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    (k : Nat) (inside : k < swept.size) :
    BuilderSweepPays state gloas (getCurrentEpoch state) (prior ++ swept.extract 0 k) swept[k] := by
  unfold getBuildersSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  exact getBuildersSweepWithdrawals_loop_pays _ _ _ _ _
    (fun _ inside => absurd inside (by simp)) loopOk k inside

/-- From Gloas, what each withdrawal of the sweep of builders pays. -/
theorem getBuildersSweepWithdrawals_pays
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex}
    {prior swept : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    -- The sweep of builders after `prior` gives `swept`, the next index and its count.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed }) :
    -- Each withdrawal of the sweep names a builder index `index`, with the builder flag set.
    ∀ k (inside : k < swept.size), ∃ index builder left,
      swept[k].validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      -- The registry of builders holds `builder` at that index.
      getBuilder state gloas index = .ok builder ∧
      -- Its balance left after the withdrawals before this one is `left`.
      getBuilderBalanceAfterWithdrawals state gloas index (prior ++ swept.extract 0 k) = .ok left ∧
      -- The builder is withdrawable at the current epoch.
      builder.withdrawableEpoch ≤ getCurrentEpoch state ∧
      -- Its balance left is not zero.
      0 < left ∧
      -- It withdraws all of that balance.
      swept[k].amount = left := by
  intro k inside
  obtain ⟨index, builder, left, named, found, leftOk, ready, positive, amount, -⟩ :=
    getBuildersSweepWithdrawals_rule computed k inside
  exact ⟨index, builder, left, named, found, leftOk, ready, positive, amount⟩

/-- From Gloas, each withdrawal of the sweep of builders pays the address of its builder. -/
theorem getBuildersSweepWithdrawals_address
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex}
    {prior swept : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    -- The sweep of builders after `prior` gives `swept`, the next index and its count.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed }) :
    -- Each withdrawal of the sweep names a builder index `index`, with the builder flag set.
    ∀ withdrawal ∈ swept, ∃ index builder,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      -- The registry of builders holds `builder` at that index.
      getBuilder state gloas index = .ok builder ∧
      -- The withdrawal pays the address of that builder.
      withdrawal.address = builder.executionAddress := by
  intro withdrawal member
  obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem member
  obtain ⟨index, builder, _, named, found, -, -, -, -, address⟩ :=
    getBuildersSweepWithdrawals_rule computed k inside
  exact ⟨index, builder, named, found, address⟩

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

/-- From Gloas, the queued withdrawals of builders each name a builder. -/
theorem allBuilders_of_getBuilderWithdrawals {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex} {prior : Array Withdrawal}
    {part : WithdrawalsPart}
    (computed : getBuilderWithdrawals state gloas start prior = .ok part) :
    AllBuilders part.withdrawals := fun withdrawal member => by
  obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays computed withdrawal member
  rw [named]
  exact isBuilderIndex_convertBuilderIndexToValidatorIndex _

/-- From Gloas, the withdrawals of the sweep of builders each name a builder. -/
theorem allBuilders_of_getBuildersSweepWithdrawals {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {start : WithdrawalIndex} {prior : Array Withdrawal}
    {part : WithdrawalsPart}
    (computed : getBuildersSweepWithdrawals state gloas start prior = .ok part) :
    AllBuilders part.withdrawals := fun withdrawal member => by
  obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays computed k inside
  rw [named]
  exact isBuilderIndex_convertBuilderIndexToValidatorIndex _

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
    have one : AllBuilders builders := allBuilders_of_getBuilderWithdrawals buildersOk
    have two : withdrawnFrom (builders ++ partials) index ≤ balance.toNat := by
      split at partialsOk
      · unfold getPendingPartialWithdrawals at partialsOk
        simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
        obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
        exact getPendingPartialWithdrawals_loop_withdrawnFrom found _ _ _ _
          (by simp [withdrawnFrom_of_allBuilders one notBuilder]) loopOk
      · simp only [Except.ok.injEq] at partialsOk
        obtain ⟨rfl, -, -⟩ := partialsOk
        simp [withdrawnFrom_of_allBuilders one notBuilder]
    -- The sweep of builders takes nothing from the validator either.
    have three : AllBuilders buildersSweep :=
      allBuilders_of_getBuildersSweepWithdrawals buildersSweepOk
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
    simp only [noGloas, ↓reduceDIte, Except.ok.injEq] at buildersOk buildersSweepOk
    obtain ⟨rfl, rfl, _⟩ := buildersOk
    obtain ⟨rfl, rfl, _⟩ := buildersSweepOk
    have two : withdrawnFrom (#[] ++ partials) index ≤ balance.toNat := by
      split at partialsOk
      · unfold getPendingPartialWithdrawals at partialsOk
        simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
        obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
        exact getPendingPartialWithdrawals_loop_withdrawnFrom found _ _ _ _
          (by simp [withdrawnFrom]) loopOk
      · simp only [Except.ok.injEq] at partialsOk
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

No other byte names one.

The Phase 0 beacon chain specification sets `0x01`, §Constants, Withdrawal prefixes.

The Electra beacon chain specification sets `0x02` in the same section. -/
theorem hasWithdrawalAddress_eq_true_iff {validator : Validator} :
    hasWithdrawalAddress fork validator = true ↔
      validator.withdrawalCredentials[0] = 0x01 ∨
        (.pectra ≤ fork ∧ validator.withdrawalCredentials[0] = 0x02) := by
  unfold hasWithdrawalAddress hasExecutionWithdrawalCredential hasEth1WithdrawalCredential
    hasCompoundingWithdrawalCredential isCompoundingWithdrawalCredential
  split <;> simp_all [ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]

/-- Before Electra, a validator whose credentials do not start with `0x01` is not withdrawable.

It is neither fully withdrawable nor partially withdrawable, whatever its balance and the epoch.

The Phase 0 beacon chain specification sets `0x01`, §Constants, Withdrawal prefixes. -/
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
theorem getValidatorsSweepWithdrawals_loop_latestBlockHeader
    -- A state, a header, the prior withdrawals, the epoch, the wrap count `count` and the limit.
    {state : BeaconState preset fork}
    {header : BeaconBlockHeader} {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the validator, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat),
    -- The loop reads the state with that header as its latest block header.
    getValidatorsSweepWithdrawals.loop { state with latestBlockHeader := header } prior epoch count
        limit visits withdrawals next index processed =
      -- It gives what the loop on the state itself gives.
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
theorem getBuildersSweepWithdrawals_loop_latestBlockHeader
    -- The loop runs on a state, with a header to put in it.
    {state : BeaconState preset fork}
    {header : BeaconBlockHeader}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The prior withdrawals, the epoch, the wrap count and the limit are those of the loop.
    {prior : Array Withdrawal}
    {epoch : Epoch} {count : Nat} {limit : UInt64} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the builder, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat),
    -- The loop reads the state with that header as its latest block header.
    getBuildersSweepWithdrawals.loop { state with latestBlockHeader := header } gloas prior epoch
        count limit visits withdrawals next index processed =
      -- It gives what the loop on the state itself gives.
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
      .ok (withdrawals.push { index := next, validatorIndex := index, address, amount },
        next + 1) := by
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

end EthLib.Consensus
