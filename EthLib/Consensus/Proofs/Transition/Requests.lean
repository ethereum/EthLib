module

public import EthLib.Base.Proofs.List
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: withdrawal and consolidation requests, and the pending consolidations

A withdrawal request and a consolidation request keep one balance for each validator.

The pending consolidations of an epoch keep the registry and the sum of the balances.

From Electra, a request that meets every condition computes as the queueing of its source.

Withdrawal requests raise a pending total only within the balance above `MIN_ACTIVATION_BALANCE`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- A pending-consolidation pass composes its actual balance transfers. -/
theorem passPendingConsolidations_of {nextEpoch : Epoch}
    -- A relation between two states of the fork.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- A predicate on the queue entries.
    (allowed : PendingConsolidation → Prop)
    -- It holds across the transfer of an allowed entry, read before its debit and credit.
    (transfer : ∀ {s lowered raised : BeaconState preset fork} {entry : PendingConsolidation}
      {source : Validator} {balance : Gwei}, allowed entry →
      getValidator s entry.sourceIndex = .ok source →
      getBalance s entry.sourceIndex = .ok balance →
      decreaseBalance s entry.sourceIndex (min balance source.effectiveBalance) = .ok lowered →
      increaseBalance lowered entry.targetIndex (min balance source.effectiveBalance) = .ok raised →
      R s raised) :
    -- For entries, a state and a result, every entry is allowed.
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      (∀ entry ∈ consolidations, allowed entry) →
      -- The pass over the entries at the next epoch gives `result`.
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      -- The validators and the sum of the balances stay.
      ((result.1.validators = state.validators ∧ balanceSum result.1 = balanceSum state) ∧
        -- The proposer lookahead stays.
        result.1.proposerLookahead = state.proposerLookahead ∧
        -- The queue of partial withdrawals stays.
        result.1.pendingPartialWithdrawals = state.pendingPartialWithdrawals) ∧
        -- The relation holds from `state` to the state of the result.
        R state result.1
  | [], _, _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, refl _⟩
  | consolidation :: rest, state, result, permitted, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      have kept := passPendingConsolidations_of R refl trans allowed transfer
        (fun entry member => permitted entry (List.mem_cons_of_mem _ member)) recur
      exact kept
    split at computed
    · cases computed
      exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, refl _⟩
    split at computed
    · cases computed
    rename_i balance found
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have lowered := liftAccessor_ok.mp loweredOk
    have raised := liftAccessor_ok.mp raisedOk
    obtain ⟨⟨⟨validators, summed⟩, cache, partials⟩, related⟩ :=
      passPendingConsolidations_of R refl trans allowed transfer
        (fun entry member => permitted entry (List.mem_cons_of_mem _ member)) recur
    refine ⟨⟨⟨validators.trans ((increaseBalance_validators raised).trans
      (decreaseBalance_validators lowered)), ?_⟩, ?_⟩, ?_⟩
    · have taken := balanceSum_decreaseBalance (liftAccessor_ok.mp found) Std.min_le_left lowered
      have given := balanceSum_increaseBalance raised
      simp only at summed ⊢
      omega
    · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact ⟨cache, partials⟩
    · exact trans (transfer (permitted consolidation (by simp))
        (liftAccessor_ok.mp (by assumption)) (liftAccessor_ok.mp found) lowered raised) related

private theorem passPendingConsolidations_kept_cache {nextEpoch : Epoch}
    {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result}
    (computed : passPendingConsolidations nextEpoch state consolidations = .ok result) :
    (result.1.validators = state.validators ∧ balanceSum result.1 = balanceSum state) ∧
      result.1.proposerLookahead = state.proposerLookahead ∧
      result.1.pendingPartialWithdrawals = state.pendingPartialWithdrawals :=
  (passPendingConsolidations_of (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) computed).1

/-- A pass over the pending consolidations keeps the registry and the sum of the balances. -/
theorem passPendingConsolidations_kept {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      result.1.validators = state.validators ∧ balanceSum result.1 = balanceSum state := by
  intro _ _ _ computed
  exact (passPendingConsolidations_kept_cache computed).1

/-- From Electra, a successful pending consolidations step runs one pass and trims the queue. -/
theorem processPendingConsolidations_eq
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The step of the pending consolidations takes `state` to `after`.
    (computed : processPendingConsolidations state electra = .ok after) :
    -- The next epoch fits in 64 bits.
    (getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
      -- A pass gives a state `passed` and a count `read`, and `left` is a queue.
      ∃ passed read, ∃ left : PendingConsolidations preset fork,
        -- The pass runs at the next epoch over the whole queue.
        passPendingConsolidations (getCurrentEpoch state + 1) state
            (state.pendingConsolidations electra).data.toList = .ok (passed, read) ∧
          -- The queue `left` keeps what the pass did not read.
          left.data = (state.pendingConsolidations electra).data.extract read ∧
          -- The state after is the state of the pass with that queue.
          after = { passed with pendingConsolidations := fun _ => left } := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i nextEpoch next
  split at computed
  · cases computed
  rename_i passed
  cases computed
  -- The next epoch that the step computes is the wrapping sum, since the step succeeds.
  have added := liftAccessor_ok.mp next
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  exact ⟨by simpa using added.1, _, _, _, passed, rfl, rfl⟩

/-- The pending consolidations of an epoch keep the registry and the sum of the balances. -/
theorem processPendingConsolidations_kept {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    after.validators = state.validators ∧ balanceSum after = balanceSum state := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  -- The pass moves balance from one validator to another, so the sum of the balances stays.
  exact passPendingConsolidations_kept passed

/-- Processing pending consolidations leaves the cached proposers unchanged. -/
theorem processPendingConsolidations_proposerLookahead {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    after.proposerLookahead = state.proposerLookahead := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact (passPendingConsolidations_kept_cache passed).2.1

/-- Processing pending consolidations leaves the pending partial withdrawals unchanged. -/
theorem processPendingConsolidations_pendingPartialWithdrawals {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact (passPendingConsolidations_kept_cache passed).2.2

/-- A pass over the pending consolidations keeps the end of the exit queue and its balance. -/
theorem passPendingConsolidations_exitEpochAndUpdateChurnAtFork {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      result.1.earliestExitEpoch = state.earliestExitEpoch ∧
        result.1.exitBalanceToConsume = state.exitBalanceToConsume
  | [], _, _, computed => by
    cases computed
    exact ⟨rfl, rfl⟩
  | consolidation :: rest, state, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · obtain ⟨⟨passed, read⟩, passedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact passPendingConsolidations_exitEpochAndUpdateChurnAtFork
        (result := (passed, read)) passedOk
    split at computed
    · cases computed
      exact ⟨rfl, rfl⟩
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, _, loweredOk, _, raisedOk, ⟨passed, read⟩, passedOk, computed⟩ := computed
    cases computed
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
    exact (passPendingConsolidations_exitEpochAndUpdateChurnAtFork
      (result := (passed, read)) passedOk :)

/-- The pending consolidations of an epoch keep the end of the exit queue and its balance. -/
theorem processPendingConsolidations_exitEpochAndUpdateChurnAtFork {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    after.earliestExitEpoch = state.earliestExitEpoch ∧
      after.exitBalanceToConsume = state.exitBalanceToConsume := by
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact passPendingConsolidations_exitEpochAndUpdateChurnAtFork passed

/-- A pass leaves its list from the first source that is unslashed and cannot withdraw.

A source can withdraw when its withdrawable epoch is at most the epoch of the pass. -/
theorem passPendingConsolidations_drop {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      consolidations.drop result.2 = consolidations.dropWhile fun consolidation =>
        state.validators.data[consolidation.sourceIndex.toNat]?.any fun source =>
          source.slashed || source.withdrawableEpoch ≤ nextEpoch
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | consolidation :: rest, state, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source looked
    have read := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp looked)
    split at computed
    · rename_i slashed
      split at computed
      · cases computed
      rename_i recur
      cases computed
      rw [List.drop_succ_cons, List.dropWhile_cons_of_pos (by simp [read, slashed])]
      exact passPendingConsolidations_drop recur
    rename_i unslashed
    split at computed
    · rename_i waiting
      cases computed
      have late : ¬source.withdrawableEpoch ≤ nextEpoch := UInt64.not_le.mpr waiting
      rw [List.drop_zero, List.dropWhile_cons_of_neg (by simp [read, unslashed, late])]
    rename_i ready
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have same : raised.validators = state.validators :=
      (increaseBalance_validators (liftAccessor_ok.mp raisedOk)).trans
        (decreaseBalance_validators (liftAccessor_ok.mp loweredOk))
    have dropped := passPendingConsolidations_drop recur
    rw [same] at dropped
    have early : source.withdrawableEpoch ≤ nextEpoch := UInt64.not_lt.mp ready
    rw [List.drop_succ_cons, List.dropWhile_cons_of_pos (by simp [read, unslashed, early])]
    exact dropped

/-- A pass lowers no balance of a validator that is slashed or cannot withdraw at its epoch. -/
theorem balance_passPendingConsolidations {nextEpoch : Epoch} {j : Nat} {validator : Validator}
    (waiting : validator.slashed = true ∨ nextEpoch < validator.withdrawableEpoch) :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result}
      {balance : Gwei},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      state.validators.data[j]? = some validator → state.balances.data[j]? = some balance →
      ∃ now, result.1.balances.data[j]? = some now ∧ balance.toNat ≤ now.toNat
  | [], _, _, _, computed, _, held => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨_, held, Nat.le_refl _⟩
  | consolidation :: rest, state, result, balance, computed, found, held => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source looked
    have read := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp looked)
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact (balance_passPendingConsolidations waiting recur found held :)
    rename_i unslashed
    split at computed
    · cases computed
      exact ⟨_, held, Nat.le_refl _⟩
    rename_i ready
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have other : consolidation.sourceIndex.toNat ≠ j := by
      intro same
      rw [same, found, Option.some.injEq] at read
      subst read
      exact waiting.elim unslashed ready
    obtain ⟨kept, keptAt, keptEq⟩ := balance_decreaseBalance (liftAccessor_ok.mp loweredOk) held
    rw [ite_eq_right_of_eq_false _ _ (eq_false other)] at keptEq
    obtain ⟨grown, grownAt, grownEq⟩ := balance_increaseBalance (liftAccessor_ok.mp raisedOk) keptAt
    have same : raised.validators = state.validators :=
      (increaseBalance_validators (liftAccessor_ok.mp raisedOk)).trans
        (decreaseBalance_validators (liftAccessor_ok.mp loweredOk))
    obtain ⟨now, nowAt, rose⟩ :=
      balance_passPendingConsolidations waiting recur (by rw [same]; exact found) grownAt
    have up : kept.toNat ≤ grown.toNat := by
      rw [grownEq]
      exact Nat.le_add_right _ _
    exact ⟨now, nowAt, by omega⟩

/-- A step of the pending consolidations that succeeds runs one pass at the next epoch.

It keeps the balances of the pass, and the queue loses what the pass read. -/
theorem processPendingConsolidations_pass {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    ∃ result, passPendingConsolidations (getCurrentEpoch state + 1) state
        (state.pendingConsolidations electra).data.toList = .ok result ∧
      after.balances = result.1.balances ∧
      (after.pendingConsolidations electra).data.toList =
        (state.pendingConsolidations electra).data.toList.drop result.2 := by
  obtain ⟨-, passed, read, left, pass, queue, rfl⟩ := processPendingConsolidations_eq computed
  refine ⟨_, pass, rfl, ?_⟩
  simp only [queue, Array.toList_extract, List.drop_eq_extract, Array.length_toList]

/-- From Electra, take a step of the pending consolidations that succeeds.

The queue loses its longest front where each source is slashed or can withdraw in the next epoch.

So the step drops the front of the queue before the first source that must wait.

A source must wait when it is unslashed and cannot withdraw in the next epoch. -/
theorem processPendingConsolidations_queue {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    (after.pendingConsolidations electra).data.toList =
      (state.pendingConsolidations electra).data.toList.dropWhile fun consolidation =>
        state.validators.data[consolidation.sourceIndex.toNat]?.any fun source =>
          source.slashed || source.withdrawableEpoch ≤ getCurrentEpoch state + 1 := by
  obtain ⟨_, passed, -, queue⟩ := processPendingConsolidations_pass computed
  rw [queue]
  exact passPendingConsolidations_drop passed

/-- From Electra, take a step of the pending consolidations that succeeds.

It lowers no balance of a validator that is slashed or cannot withdraw in the next epoch. -/
theorem balance_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {j : Nat}
    {validator : Validator} (found : state.validators.data[j]? = some validator)
    (waiting : validator.slashed = true ∨ getCurrentEpoch state + 1 < validator.withdrawableEpoch)
    {balance : Gwei} (held : state.balances.data[j]? = some balance) :
    ∃ now, after.balances.data[j]? = some now ∧ balance.toNat ≤ now.toNat := by
  obtain ⟨_, passed, balances, -⟩ := processPendingConsolidations_pass computed
  rw [balances]
  exact balance_passPendingConsolidations waiting passed found held

/-- From Electra, a consolidation whose source is slashable next epoch stays in the queue. -/
theorem processPendingConsolidations_of_slashable
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The step of the pending consolidations takes `state` to `after`.
    (computed : processPendingConsolidations state electra = .ok after)
    {consolidation : PendingConsolidation}
    -- The consolidation is pending in the queue of `state`.
    (pending : consolidation ∈ (state.pendingConsolidations electra).data.toList)
    {source : Validator}
    -- Its source index reads `source` in the registry.
    (found : state.validators.data[consolidation.sourceIndex.toNat]? = some source)
    -- The source is slashable in the next epoch.
    (slashable : isSlashableValidator source (getCurrentEpoch state + 1) = true) {balance : Gwei}
    -- The source index reads the balance `balance`.
    (held : state.balances.data[consolidation.sourceIndex.toNat]? = some balance) :
    -- The consolidation is still in the queue of `after`.
    consolidation ∈ (after.pendingConsolidations electra).data.toList ∧
      -- Its source keeps at least its balance.
      ∃ now, after.balances.data[consolidation.sourceIndex.toNat]? = some now ∧
        balance.toNat ≤ now.toNat := by
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at slashable
  obtain ⟨⟨unslashed, -⟩, early⟩ := slashable
  refine ⟨?_, balance_processPendingConsolidations computed found (.inr early) held⟩
  rw [processPendingConsolidations_queue computed]
  have late : ¬source.withdrawableEpoch ≤ getCurrentEpoch state + 1 := UInt64.not_le.mpr early
  exact mem_dropWhile_of_eq_false (by simp [found, unslashed, late]) pending

/-- A request for a partial withdrawal keeps the sizes of the registry and the balances. -/
theorem sameSizes_requestPartialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    SameSizes state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, validators, balances⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact ⟨congrArg (·.data.size) validators, congrArg (·.data.size) balances⟩
  · cases computed
    exact SameSizes.refl _

/-- A withdrawal request keeps the sizes of the registry and the balances. -/
theorem sameSizes_processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    SameSizes state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact SameSizes.refl _)
    | exact sameSizes_initiateValidatorExit (liftAccessor_ok.mp computed)
    | exact sameSizes_requestPartialWithdrawal computed

/-- The checked index of a position of the registry names the validator at that position. -/
theorem getElem?_toNat_of_ofNatChecked {position : Fin state.validators.data.size}
    {index : ValidatorIndex}
    (checked : liftAccessor (liftArith (ofNatChecked position.val)) = .ok index) :
    state.validators.data[index.toNat]? = some state.validators.data[position] := by
  rw [liftAccessor_ok, liftArith, mapError_ok_iff] at checked
  rw [getElem?_toNat_eq_of_ofNatChecked checked]
  simp

/-- From Electra: what queueing a consolidation computes, with the step that gives each value. -/
structure ConsolidationRun (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (sourceIndex : ValidatorIndex) (source : Validator)
    (targetIndex : ValidatorIndex) where
  /-- The consolidation churn of the effective balance of the source. -/
  churn : ConsolidationChurnRun config state electra source.effectiveBalance
  /-- The withdrawable epoch of the source. -/
  withdrawal : Epoch
  /-- The state with the churn updated and the source exiting. -/
  written : BeaconState preset fork
  /-- The queue of pending consolidations with the new one appended. -/
  pending : PendingConsolidations preset fork
  /-- A checked addition gives the withdrawable epoch.

  It adds the withdrawability delay to the exit epoch. -/
  withdrawalOk : addChecked churn.epoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawal
  /-- Setting the validator of the source in the state after the churn gives the written state.

  The source gets both epochs. -/
  writtenOk : churn.result.1.setValidator sourceIndex
    { source with exitEpoch := churn.epoch, withdrawableEpoch := withdrawal } = .ok written
  /-- The consolidation is appended to the queue. -/
  pendingOk : appendWithinLimit (written.pendingConsolidations electra) ⟨sourceIndex, targetIndex⟩ =
    .ok pending

/-- From Electra: the state after queueing a consolidation, with the new queue. -/
abbrev ConsolidationRun.result {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (run : ConsolidationRun config state electra sourceIndex source targetIndex) :
    BeaconState preset fork :=
  { run.written with pendingConsolidations := fun _ => run.pending }

/-- From Electra: the steps of queueing a consolidation.

The consolidation churn writes only the churn left and the earliest consolidation epoch.

The source then gets that epoch as its exit, and the withdrawable epoch a fixed delay later.

The consolidation is appended to the queue. -/
theorem queueConsolidation_steps {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ run : ConsolidationRun config state electra sourceIndex source targetIndex,
      after = run.result := by
  simp only [queueConsolidation, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨_, epoch⟩, churned, withdrawal, added, written, set, pending, appended, rfl⟩ :=
    computed
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨churnRun, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
  exact ⟨⟨churnRun, withdrawal, written, pending, added, set, appended⟩, rfl⟩

/-- From Electra: the consolidation churn of a queueing returns the result of the churn run. -/
theorem ConsolidationRun.churned {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (run : ConsolidationRun config state electra sourceIndex source targetIndex) :
    computeConsolidationEpochAndUpdateChurn config state electra source.effectiveBalance =
      .ok run.churn.result :=
  computeConsolidationEpochAndUpdateChurn_eq_result run.churn

/-- From Electra, queueing a consolidation fails exactly when one of its four checked steps does. -/
theorem queueConsolidation_eq_error_iff
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- Source and target validator indices, the source validator, and an error.
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator} {error : TransitionError} :
    -- Queueing fails with `error` exactly when one step fails and the steps before it succeed.
    queueConsolidation config state electra sourceIndex source targetIndex = .error error ↔
      -- The consolidation epoch and churn fail, and the error is theirs.
      (∃ err, computeConsolidationEpochAndUpdateChurn config state electra
        source.effectiveBalance = .error err ∧ error = .accessor err) ∨
      -- The exit epoch plus the withdrawal delay overflows, and the error is that overflow.
      (∃ churned exitEpoch err, computeConsolidationEpochAndUpdateChurn config state electra
        source.effectiveBalance = .ok (churned, exitEpoch) ∧
        addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .error err ∧
        error = .accessor (.arith err)) ∨
      -- The write of the exit and withdrawable epochs fails, and the error is that of the write.
      (∃ churned exitEpoch withdrawableEpoch err,
        computeConsolidationEpochAndUpdateChurn config state electra
          source.effectiveBalance = .ok (churned, exitEpoch) ∧
        addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawableEpoch ∧
        churned.setValidator sourceIndex { source with exitEpoch, withdrawableEpoch } =
          .error err ∧ error = .accessor err) ∨
      -- The append to the queue fails, and the error is that of the append.
      (∃ churned exitEpoch withdrawableEpoch written err,
        computeConsolidationEpochAndUpdateChurn config state electra
          source.effectiveBalance = .ok (churned, exitEpoch) ∧
        addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawableEpoch ∧
        churned.setValidator sourceIndex { source with exitEpoch, withdrawableEpoch } =
          .ok written ∧
        appendWithinLimit (written.pendingConsolidations electra) { sourceIndex, targetIndex } =
          .error err ∧ error = .accessor err) := by
  constructor
  · intro failed
    -- Each step either fails, or succeeds and hands its value to the rest of the chain.
    rcases bind_eq_error failed with failed | ⟨⟨churned, exitEpoch⟩, churn, failed⟩
    · obtain ⟨err, churn, rfl⟩ := mapError_eq_error_iff.mp failed
      exact .inl ⟨err, churn, rfl⟩
    have churn := liftAccessor_ok.mp churn
    rcases bind_eq_error failed with failed | ⟨withdrawableEpoch, epoch, failed⟩
    · obtain ⟨lifted, arith, rfl⟩ := mapError_eq_error_iff.mp failed
      obtain ⟨err, epoch, rfl⟩ := mapError_eq_error_iff.mp arith
      exact .inr (.inl ⟨churned, exitEpoch, err, churn, epoch, rfl⟩)
    have epoch := mapError_ok_iff.mp (liftAccessor_ok.mp epoch)
    rcases bind_eq_error failed with failed | ⟨written, write, failed⟩
    · obtain ⟨err, write, rfl⟩ := mapError_eq_error_iff.mp failed
      exact .inr (.inr (.inl ⟨churned, exitEpoch, withdrawableEpoch, err, churn, epoch, write,
        rfl⟩))
    have write := liftAccessor_ok.mp write
    rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
    · obtain ⟨err, append, rfl⟩ := mapError_eq_error_iff.mp failed
      exact .inr (.inr (.inr ⟨churned, exitEpoch, withdrawableEpoch, written, err, churn, epoch,
        write, append, rfl⟩))
    -- After the four steps the chain returns a state, which is no error.
    cases failed
  · -- Each step before the failing one returns its value, and the failing one ends the chain.
    rintro (⟨err, churn, rfl⟩ | ⟨churned, exitEpoch, err, churn, epoch, rfl⟩ |
      ⟨churned, exitEpoch, withdrawableEpoch, err, churn, epoch, write, rfl⟩ |
      ⟨churned, exitEpoch, withdrawableEpoch, written, err, churn, epoch, write, append, rfl⟩)
    · simp only [queueConsolidation, liftAccessor, churn, Except.mapError]
      rfl
    · simp only [queueConsolidation, liftAccessor, liftArith, churn, Except.mapError, ok_bind,
        epoch]
      rfl
    · simp only [queueConsolidation, liftAccessor, liftArith, churn, Except.mapError, ok_bind,
        epoch, write]
      rfl
    · simp only [queueConsolidation, liftAccessor, liftArith, churn, Except.mapError, ok_bind,
        epoch, write, append]
      rfl

/-- Queueing a consolidation keeps the size of the registry and every balance. -/
private theorem queueConsolidation_kept {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    after.validators.data.size = state.validators.data.size ∧
      after.balances = state.balances := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have sizes := (sameSizes_setValidator run.writtenOk).1
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  have balances : run.written.balances = state.balances := by rw [written]; rfl
  exact ⟨sizes, balances⟩

/-- Queueing a consolidation keeps the sizes of the registry and the balances. -/
theorem sameSizes_queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    SameSizes state after :=
  have kept := queueConsolidation_kept computed
  ⟨kept.1, congrArg (·.data.size) kept.2⟩

/-- Queueing a consolidation keeps every balance. -/
theorem queueConsolidation_balances {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    after.balances = state.balances :=
  (queueConsolidation_kept computed).2

/-- A consolidation request keeps the sizes of the registry and the balances. -/
theorem sameSizes_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    SameSizes state after := by
  unfold processConsolidationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact SameSizes.refl _)
    | exact (switchToCompoundingValidator_compounding (liftAccessor_ok.mp computed)).1
    | exact sameSizes_queueConsolidation computed

/-! ## The consolidation request -/

/-- From Electra: when a request queues its source to consolidate into a target. -/
structure ConsolidationAccepted (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (request : ConsolidationRequest) (sourceIndex : ValidatorIndex)
    (source : Validator) (targetIndex : ValidatorIndex) (target : Validator) : Prop where
  -- The two keys differ.
  different : request.sourcePubkey ≠ request.targetPubkey
  -- The pending consolidations are not at their limit.
  room : (state.pendingConsolidations electra).data.size ≠ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat
  -- The churn of consolidations is more than the activation balance.
  churn : ∃ churn, getConsolidationChurnLimit config state = .ok churn ∧
    preset.MIN_ACTIVATION_BALANCE < churn
  -- The source is the first validator with its key.
  sourceFirst :
    (findValidatorByPubkey state request.sourcePubkey).map (·.val) = some sourceIndex.toNat
  sourceAt : state.validators.data[sourceIndex.toNat]? = some source
  -- The target is the first validator with its key.
  targetFirst :
    (findValidatorByPubkey state request.targetPubkey).map (·.val) = some targetIndex.toNat
  targetAt : state.validators.data[targetIndex.toNat]? = some target
  -- The request comes from the address of the execution credentials of the source.
  execution : hasExecutionWithdrawalCredential source = true
  address : credentialAddress source.withdrawalCredentials = request.sourceAddress
  -- The target has compounding credentials.
  compounding : hasCompoundingWithdrawalCredential target = true
  -- The source is active in the current epoch.
  sourceActive : isActiveValidator source (getCurrentEpoch state) = true
  -- The target is active in the current epoch.
  targetActive : isActiveValidator target (getCurrentEpoch state) = true
  -- The source has no exit epoch set.
  sourceStays : source.exitEpoch = FAR_FUTURE_EPOCH
  -- The target has no exit epoch set.
  targetStays : target.exitEpoch = FAR_FUTURE_EPOCH
  -- The source has been active for at least the shard committee period.
  served : source.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
    (getCurrentEpoch state).toNat
  -- The source has no pending balance to withdraw.
  owed : getPendingBalanceToWithdraw state electra sourceIndex = .ok 0

/-- From Electra: when a request switches a validator to compounding credentials.

The source and the target have one key.

The validator is the first with that key, at this index.

It passes the check of a switch request. -/
structure SwitchAccepted (state : BeaconState preset fork) (request : ConsolidationRequest)
    (index : ValidatorIndex) (validator : Validator) : Prop where
  same : request.sourcePubkey = request.targetPubkey
  first : (findValidatorByPubkey state request.sourcePubkey).map (·.val) = some index.toNat
  found : state.validators.data[index.toNat]? = some validator
  valid : isValidSwitchToCompoundingRequest state request validator = true

/-- From Electra, a consolidation request that meets every condition is the queueing of its source.

The queueing step may still fail on its own. -/
theorem processConsolidationRequest_eq_queueConsolidation {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {sourceIndex targetIndex : ValidatorIndex}
    {source target : Validator}
    (accepted :
      ConsolidationAccepted config state electra request sourceIndex source targetIndex target) :
    processConsolidationRequest config state electra request =
      queueConsolidation config state electra sourceIndex source targetIndex := by
  obtain ⟨different, room, ⟨churn, churnOk, above⟩, sourceFirst, sourceAt, targetFirst, targetAt,
    execution, address, compounding, sourceActive, targetActive, sourceStays, targetStays, served,
    owed⟩ := accepted
  obtain ⟨sourcePosition, sourceFound, sourceValue⟩ := Option.map_eq_some_iff.mp sourceFirst
  obtain ⟨targetPosition, targetFound, targetValue⟩ := Option.map_eq_some_iff.mp targetFirst
  have sourceChecked : ofNatChecked sourcePosition.val = .ok sourceIndex :=
    ofNatChecked_ok_iff.mpr ⟨sourceValue ▸ sourceIndex.toNat_lt, sourceValue.symm⟩
  have targetChecked : ofNatChecked targetPosition.val = .ok targetIndex :=
    ofNatChecked_ok_iff.mpr ⟨targetValue ▸ targetIndex.toNat_lt, targetValue.symm⟩
  have sourceIs : state.validators.data[sourcePosition] = source := by
    rw [← sourceValue] at sourceAt
    simpa using sourceAt
  have targetIs : state.validators.data[targetPosition] = target := by
    rw [← targetValue] at targetAt
    simpa using targetAt
  have fits : source.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat < 2 ^ 64 := by
    have := (getCurrentEpoch state).toNat_lt
    omega
  have eligible := addChecked_of_lt fits
  have early : ¬getCurrentEpoch state < source.activationEpoch + config.SHARD_COMMITTEE_PERIOD := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt fits]
    omega
  simp [processConsolidationRequest, bind, Except.bind, liftAccessor, liftArith, Except.mapError,
    different, room, churnOk, UInt64.not_le.mpr above, sourceFound, targetFound,
    sourceChecked, targetChecked, sourceIs, targetIs, execution, address, compounding,
    sourceActive, targetActive, sourceStays, targetStays, eligible, early, owed]

/-- From Electra, a request with two different keys that succeeds returns its state, or queues.

It queues only when every condition holds, for the first validators with the two keys. -/
theorem eq_or_queueConsolidation_of_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (different : request.sourcePubkey ≠ request.targetPubkey)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    after = state ∨ ∃ sourceIndex source targetIndex target,
      ConsolidationAccepted config state electra request sourceIndex source targetIndex target ∧
        queueConsolidation config state electra sourceIndex source targetIndex = .ok after := by
  unfold processConsolidationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · simp_all
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact .inl rfl)
    | skip
  rename_i _ room _ churn churnOk above _ sourcePosition sourceFound _ targetPosition targetFound _
    sourceIndex sourceChecked _ targetIndex targetChecked credentials compounding active stays _
    eligible eligibleOk served _ owed owedOk positive
  rw [liftAccessor_ok, liftArith, mapError_ok_iff] at eligibleOk
  have sourceValue := (ofNatChecked_ok_iff.mp
    (mapError_ok_iff.mp (liftAccessor_ok.mp sourceChecked))).2
  have targetValue := (ofNatChecked_ok_iff.mp
    (mapError_ok_iff.mp (liftAccessor_ok.mp targetChecked))).2
  have none : owed = 0 := UInt64.toNat_inj.mp (by
    rw [UInt64.lt_iff_toNat_lt] at positive
    simp only [UInt64.toNat_zero] at positive ⊢
    omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at credentials active stays
  rw [UInt64.not_lt, UInt64.le_iff_toNat_le, (addChecked_ok_iff.mp eligibleOk).2] at served
  refine .inr ⟨sourceIndex, _, targetIndex, state.validators.data[targetPosition],
    ⟨different, by simpa using room, ⟨churn, liftAccessor_ok.mp churnOk, UInt64.not_le.mp above⟩,
      by simp [sourceFound, sourceValue], getElem?_toNat_of_ofNatChecked sourceChecked,
      by simp [targetFound, targetValue], getElem?_toNat_of_ofNatChecked targetChecked,
      credentials.1, credentials.2, compounding, active.1, active.2, stays.1, stays.2, served,
      none ▸ liftAccessor_ok.mp owedOk⟩, computed⟩

/-- From Electra, a request with two different keys returns its state while the churn is too small.

Too small means at most the activation balance. -/
theorem processConsolidationRequest_eq_ok_of_churn_le {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (different : request.sourcePubkey ≠ request.targetPubkey)
    {churn : Gwei} (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (small : churn ≤ preset.MIN_ACTIVATION_BALANCE) :
    processConsolidationRequest config state electra request = .ok state := by
  unfold processConsolidationRequest
  split
  · simp_all
  simp only [bind, Except.bind, pure, Except.pure, liftAccessor, Except.mapError, churnOk, small]
  split <;> simp

/-! ## All the operations of a block -/

/-- The requests of the execution layer in a block keep the sizes of the registry and balances. -/
theorem sameSizes_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    SameSizes state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨deposited, depositedOk, withdrawn, withdrawnOk, consolidated⟩ := computed
  have keep {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      (sizes : ∀ s x s', step s x = .ok s' → SameSizes s s') {items : List α}
      {start finish : BeaconState preset fork} (folded : items.foldlM step start = .ok finish) :
      SameSizes start finish :=
    foldlM_ok_invariant (SameSizes start) (fun _ _ _ same ok => same.trans (sizes _ _ _ ok))
      (SameSizes.refl _) folded
  have requested := keep (fun _ _ _ ok =>
    ⟨congrArg (·.data.size) (validators_processDepositRequest ok),
      congrArg (·.data.size) (balances_processDepositRequest ok)⟩) depositedOk
  exact requested.trans <|
    (keep (fun _ _ _ ok => sameSizes_processWithdrawalRequest ok) withdrawnOk).trans
      (keep (fun _ _ _ ok => sameSizes_processConsolidationRequest ok) consolidated)

/-- From Gloas, the operations of a block keep the sizes of the registry and the balances.

No deposit runs there, and a payload attestation changes nothing. -/
theorem sameSizes_processOperationsGloas {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork} {parentSlot : Slot}
    (computed : processOperationsGloas config checks state body gloas parentSlot = .ok after) :
    SameSizes state after := by
  obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
  rw [run.result_eq_changed]
  have keep {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      (sizes : ∀ s x s', step s x = .ok s' → SameSizes s s') {items : List α}
      {start finish : BeaconState preset fork} (folded : items.foldlM step start = .ok finish) :
      SameSizes start finish :=
    foldlM_ok_invariant (SameSizes start) (fun _ _ _ same ok => same.trans (sizes _ _ _ ok))
      (SameSizes.refl _) folded
  exact (keep (fun _ _ _ ok => sameSizes_processProposerSlashing ok) run.proposerSlashedOk).trans <|
    (keep (fun _ _ _ ok => sameSizes_processAttesterSlashing ok) run.attesterSlashedOk).trans <|
    (keep (fun _ _ _ ok => sameSizes_processAttestation ok) run.attestedOk).trans <|
    (keep (fun _ _ _ ok => sameSizes_processVoluntaryExit ok) run.exitedOk).trans <|
    keep (fun _ _ _ ok => sameSizes_processBlsToExecutionChange ok) run.changedOk

/-- The operations of a block keep one balance for each validator.

From Electra, those operations include the requests. -/
theorem balancesMatch_processOperations {checks : SignatureChecks}
    {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after := by
  unfold processOperations at computed
  split at computed
  · exact balancesMatch_of_sameSizes (sameSizes_processOperationsGloas computed) holds
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, proposers, proposersOk, attesters, attestersOk, attested, attestedOk,
    deposited, depositedOk, exited, exitsOk, changed, changesOk, requestsOk⟩ := computed
  have keep {α : Type} (step : BeaconState preset fork → α → Except TransitionError _)
      (sizes : ∀ s x s', step s x = .ok s' → SameSizes s s') :=
    fun s x s' (h : BalancesMatch s) ok => balancesMatch_of_sameSizes (sizes s x s' ok) h
  have one := foldlM_ok_invariant BalancesMatch
    (keep _ fun _ _ _ ok => sameSizes_processProposerSlashing ok) holds proposersOk
  have two := foldlM_ok_invariant BalancesMatch
    (keep _ fun _ _ _ ok => sameSizes_processAttesterSlashing ok) one attestersOk
  have three := foldlM_ok_invariant BalancesMatch
    (keep _ fun _ _ _ ok => sameSizes_processAttestation ok) two attestedOk
  have four := foldlM_ok_invariant BalancesMatch
    (fun _ _ _ h ok => balancesMatch_processDeposit ok h) three depositedOk
  have five := foldlM_ok_invariant BalancesMatch
    (keep _ fun _ _ _ ok => sameSizes_processVoluntaryExit ok) four exitsOk
  have six : BalancesMatch changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact foldlM_ok_invariant BalancesMatch
        (keep _ fun _ _ _ ok => sameSizes_processBlsToExecutionChange ok) five changesOk
    · cases changesOk
      exact five
  split at requestsOk
  · exact balancesMatch_of_sameSizes (sameSizes_processExecutionRequests requestsOk) six
  · cases requestsOk
    exact six

/-- A partial withdrawal writes the exit churn and the queue of partial withdrawals only. -/
theorem requestPartialWithdrawal_kept {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    t.validators = s.validators ∧ t.balances = s.balances ∧
      t.pendingConsolidations = s.pendingConsolidations ∧
      t.depositBalanceToConsume = s.depositBalanceToConsume := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases ok
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- From Electra: when a withdrawal request is accepted for a validator.

The validator is the first with the key of the request, at this index.

It has execution credentials, from the address of the request.

It may make a request: it is active, does not exit, and has been active for long enough. -/
structure WithdrawalAccepted (config : Config) (state : BeaconState preset fork)
    (request : WithdrawalRequest) (index : ValidatorIndex) (validator : Validator) : Prop where
  first : (findValidatorByPubkey state request.validatorPubkey).map (·.val) = some index.toNat
  found : state.validators.data[index.toNat]? = some validator
  execution : hasExecutionWithdrawalCredential validator = true
  address : credentialAddress validator.withdrawalCredentials = request.sourceAddress
  allowed : canRequestWithdrawal config state validator = .ok true

/-- An accepted request names a validator of the registry. -/
theorem WithdrawalAccepted.lt_size {request : WithdrawalRequest} {index : ValidatorIndex}
    {validator : Validator} (accepted : WithdrawalAccepted config state request index validator) :
    index.toNat < state.validators.data.size :=
  (Array.getElem?_eq_some_iff.mp accepted.found).1

/-- A validator may make a request exactly when the three checks of the rule pass.

It is active, has not started an exit, and has been active for `SHARD_COMMITTEE_PERIOD` epochs. -/
theorem canRequestWithdrawal_eq_ok_true_iff {validator : Validator} :
    canRequestWithdrawal config state validator = .ok true ↔
      isActiveValidator validator (getCurrentEpoch state) = true ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH ∧
      validator.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
        (getCurrentEpoch state).toNat := by
  have bound := (getCurrentEpoch state).toNat_lt
  unfold canRequestWithdrawal
  simp only [bind, Except.bind, liftAccessor, liftArith, Except.mapError, pure, Except.pure]
  -- The check fails at once when the validator is inactive or has an exit epoch set.
  split
  · rename_i failed
    simp only [Bool.or_eq_true, bne_iff_ne] at failed
    simp only [Except.ok.injEq, Bool.false_eq_true, false_iff, not_and]
    rintro active exiting
    rcases failed with inactive | exiting'
    · simp_all
    · exact absurd exiting exiting'
  · rename_i passed
    simp only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, ne_eq,
      Classical.not_not] at passed
    -- Otherwise the sum of the activation epoch and the period decides, and an overflow fails.
    by_cases fits : validator.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat < 2 ^ 64
    · rw [addChecked_of_lt fits]
      simp only [Except.ok.injEq, decide_eq_true_eq, UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
      simp_all
    · rw [show addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .error .overflow
        by simp only [addChecked]; rw [ite_eq_right (by omega)]]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ _ _
      omega

/-- A validator that may make a request is active. -/
theorem isActiveValidator_of_canRequestWithdrawal {validator : Validator}
    (allowed : canRequestWithdrawal config state validator = .ok true) :
    isActiveValidator validator (getCurrentEpoch state) = true :=
  (canRequestWithdrawal_eq_ok_true_iff.mp allowed).1

/-- Withdrawal requests do nothing, exit an accepted validator, or run its partial withdrawal. -/
theorem withdrawalRequest_cases_owed {fork : Fork} {s t : BeaconState preset fork}
    -- From Electra, a withdrawal request.
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    -- The request takes `s` to `t`.
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    -- Either the state stays.
    t = s ∨
      -- Or the request is accepted for a validator, whose exit it starts.
      (∃ index validator, WithdrawalAccepted config s request index validator ∧
        initiateValidatorExit config s index = .ok t) ∨
      -- Or it is accepted, and runs a partial withdrawal given what already waits for it.
      ∃ index validator owed, WithdrawalAccepted config s request index validator ∧
        getPendingBalanceToWithdraw s electra index = .ok owed ∧
        requestPartialWithdrawal config s electra index validator request.amount owed = .ok t := by
  have accepted {position : Fin s.validators.data.size} {index : ValidatorIndex}
      (located : findValidatorByPubkey s request.validatorPubkey = some position)
      (checked : liftAccessor (liftArith (ofNatChecked position.val)) = .ok index)
      (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
        credentialAddress s.validators.data[position].withdrawalCredentials ==
          request.sourceAddress) = true)
      (allowed : canRequestWithdrawal config s s.validators.data[position] = .ok true) :
      WithdrawalAccepted config s request index s.validators.data[position] := by
    have value := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    simp only [Bool.and_eq_true, beq_iff_eq] at credentials
    exact ⟨by simp [located, value], getElem?_toNat_of_ofNatChecked checked, credentials.1,
      credentials.2, allowed⟩
  unfold processWithdrawalRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; exact .inl rfl)
    | (cases ok; done)
  all_goals subst_vars
  · exact .inr (.inl ⟨_, _, accepted ‹_› ‹_› ‹_› ‹_›, liftAccessor_ok.mp ok⟩)
  · exact .inr (.inr ⟨_, _, _, accepted ‹_› ‹_› ‹_› ‹_›, liftAccessor_ok.mp ‹_›, ok⟩)

/-- Withdrawal requests do nothing, exit an accepted validator, or run its partial withdrawal. -/
theorem withdrawalRequest_cases {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t = s ∨ (∃ index validator, WithdrawalAccepted config s request index validator ∧
        initiateValidatorExit config s index = .ok t) ∨
      ∃ index validator owed, WithdrawalAccepted config s request index validator ∧
        requestPartialWithdrawal config s electra index validator request.amount owed = .ok t :=
  (withdrawalRequest_cases_owed ok).imp_right <| Or.imp_right
    fun ⟨index, validator, owed, accepted, _, partialOk⟩ =>
      ⟨index, validator, owed, accepted, partialOk⟩

/-- Consolidation requests either do nothing, switch to compounding, or queue an accepted source. -/
theorem consolidationRequest_cases {fork : Fork} {s t : BeaconState preset fork}
    -- From Electra, a consolidation request.
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    -- The request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t) :
    -- Either the state stays.
    t = s ∨
      -- Or the switch is accepted for a validator, which switches to compounding.
      (∃ index validator, SwitchAccepted s request index validator ∧
        switchToCompoundingValidator s electra index = .ok t) ∨
      -- Or the consolidation is accepted, and queues its source.
      ∃ sourceIndex source targetIndex target,
        ConsolidationAccepted config s electra request sourceIndex source targetIndex target ∧
          queueConsolidation config s electra sourceIndex source targetIndex = .ok t := by
  by_cases same : request.sourcePubkey = request.targetPubkey
  · unfold processConsolidationRequest at ok
    simp only [same, beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals try first
      | (cases ok; exact .inl rfl)
      | (cases ok; done)
    rename_i _ position located _ index checked valid
    have value := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    exact .inr (.inl ⟨index, _, ⟨same, by simp [same, located, value],
      getElem?_toNat_of_ofNatChecked checked, valid⟩, liftAccessor_ok.mp ok⟩)
  · exact (eq_or_queueConsolidation_of_processConsolidationRequest same ok).imp_right .inr

/-- A partial withdrawal leaves the state, or appends one entry for the validator to the queue. -/
theorem requestPartialWithdrawal_cases
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- A validator index and its validator, the amount requested and the amount `owed`.
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    -- The partial withdrawal takes `state` to `after`.
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    -- Either the state stays, or the index reads a balance and an entry `withdrawal` is made.
    after = state ∨ ∃ balance withdrawal, getBalance state index = .ok balance ∧
      -- The validator has compounding credentials.
      hasCompoundingWithdrawalCredential validator = true ∧
      -- Its effective balance is `MIN_ACTIVATION_BALANCE` or more.
      preset.MIN_ACTIVATION_BALANCE ≤ validator.effectiveBalance ∧
      -- Its balance exceeds `MIN_ACTIVATION_BALANCE` plus the amount `owed`.
      preset.MIN_ACTIVATION_BALANCE.toNat + owed.toNat < balance.toNat ∧
      -- The entry is appended to the queue of partial withdrawals.
      (after.pendingPartialWithdrawals electra).data =
        (state.pendingPartialWithdrawals electra).data.push withdrawal ∧
      -- The entry is for the validator index.
      withdrawal.validatorIndex = index ∧
      -- It withdraws min(balance - `MIN_ACTIVATION_BALANCE` - `owed`, `amount`).
      withdrawal.amount.toNat =
        min (balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat - owed.toNat) amount.toNat := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨balance, found, kept, checked, rest⟩ := computed
  have keptNat := (addChecked_ok_iff.mp (mapError_ok_iff.mp checked)).2
  split at rest
  · rename_i eligible
    obtain ⟨⟨churned, exitEpoch⟩, churn, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨withdrawableEpoch, _, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨pending, appended, result⟩ := bind_ok_iff.mp rest
    have resultEq := (Except.ok.inj result).symm
    subst after
    have dataEq := appendWithinLimit_data (liftAccessor_ok.mp appended)
    obtain ⟨run, churnEq⟩ := computeExitEpochAndUpdateChurn_steps (liftAccessor_ok.mp churn)
    have queueEq : (churned.pendingPartialWithdrawals electra).data =
        (state.pendingPartialWithdrawals electra).data := by
      rw [show churned = run.result.1 from congrArg Prod.fst churnEq]
    simp only [Bool.and_eq_true] at eligible
    have keepsLess : kept < balance := of_decide_eq_true eligible.2
    have keepsLessNat : kept.toNat < balance.toNat := keepsLess
    have difference : (balance - kept).toNat = balance.toNat - kept.toNat :=
      UInt64.toNat_sub_of_le balance kept (UInt64.le_iff_toNat_le.mpr (by omega))
    refine .inr ⟨balance, ⟨index, min (balance - kept) amount, withdrawableEpoch⟩,
      found, eligible.1.1, of_decide_eq_true eligible.1.2, by omega, ?_, rfl, ?_⟩
    · change pending.data = _
      rw [dataEq, queueEq]
    · dsimp only
      -- The amount is the lesser of the requested amount and the balance above what is kept.
      by_cases less : balance - kept ≤ amount
      · have lessNat := UInt64.le_iff_toNat_le.mp less
        rw [show min (balance - kept) amount = balance - kept by simp [min, less]]
        omega
      · have lessNat : ¬ (balance - kept).toNat ≤ amount.toNat :=
          fun le => less (UInt64.le_iff_toNat_le.mpr le)
        rw [show min (balance - kept) amount = amount by simp [min, less]]
        omega
  · exact .inl (Except.ok.inj rest).symm

/-- Starting an exit keeps the queue of pending partial withdrawals. -/
theorem pendingPartialWithdrawals_initiateValidatorExit {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    after.pendingPartialWithdrawals electra = state.pendingPartialWithdrawals electra := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

/-- The sum, in natural numbers, of the amounts of the pending partial withdrawals of a validator.

The pending balance to withdraw is this sum, when it is below `2^64`. -/
def pendingPartialWithdrawalTotal (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) : Nat :=
  (((state.pendingPartialWithdrawals electra).data.toList.filter
    (·.validatorIndex = index)).map (·.amount.toNat)).sum

/-- A withdrawal request keeps the balances, and never lowers the pending total of a validator. -/
private theorem processWithdrawalRequest_pendingPartialWithdrawalTotal
    -- From Electra, a withdrawal request, a validator index and its balance.
    {electra : .pectra ≤ fork} {request : WithdrawalRequest} {index : ValidatorIndex}
    {balance : Gwei}
    -- The request takes `state` to `after`.
    (computed : processWithdrawalRequest config state electra request = .ok after)
    -- The index reads the balance `balance`.
    (found : getBalance state index = .ok balance) :
    -- The balances stay.
    after.balances = state.balances ∧
      -- The pending total of the index does not fall.
      pendingPartialWithdrawalTotal state electra index ≤
        pendingPartialWithdrawalTotal after electra index ∧
      -- When it rises, the balance covers the new total and `MIN_ACTIVATION_BALANCE`.
      (pendingPartialWithdrawalTotal state electra index <
          pendingPartialWithdrawalTotal after electra index →
        pendingPartialWithdrawalTotal after electra index + preset.MIN_ACTIVATION_BALANCE.toNat ≤
          balance.toNat) := by
  rcases withdrawalRequest_cases_owed computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨requester, _, owed, _, pending, partialOk⟩
  · exact ⟨rfl, Nat.le_refl _, fun less => absurd less (Nat.lt_irrefl _)⟩
  · have same : pendingPartialWithdrawalTotal after electra index =
        pendingPartialWithdrawalTotal state electra index := by
      unfold pendingPartialWithdrawalTotal
      rw [pendingPartialWithdrawals_initiateValidatorExit exited]
    exact ⟨balances_initiateValidatorExit exited, by omega, fun _ => by omega⟩
  · refine ⟨(requestPartialWithdrawal_kept partialOk).2.1, ?_⟩
    rcases requestPartialWithdrawal_cases partialOk with
      rfl | ⟨requesterBalance, withdrawal, requesterFound, -, -, -, appended, withdrawalIndex,
        amountEq⟩
    · exact ⟨Nat.le_refl _, fun less => absurd less (Nat.lt_irrefl _)⟩
    -- The new total is the old one, plus the new amount when the request names this validator.
    have totalEq : pendingPartialWithdrawalTotal after electra index =
        pendingPartialWithdrawalTotal state electra index +
          (if requester = index then withdrawal.amount.toNat else 0) := by
      unfold pendingPartialWithdrawalTotal
      rw [appended, Array.toList_push, List.filter_append, List.map_append, List.sum_append]
      by_cases same : requester = index <;> simp [withdrawalIndex, same]
    rw [totalEq]
    by_cases same : requester = index
    · subst same
      rw [ite_eq_left rfl]
      have balanceEq : requesterBalance = balance :=
        Except.ok.inj (requesterFound.symm.trans found)
      subst balanceEq
      have owedEq : owed.toNat = pendingPartialWithdrawalTotal state electra requester :=
        (getPendingBalanceToWithdraw_ok_iff.mp pending).2
      exact ⟨Nat.le_add_right _ _, fun _ => by omega⟩
    · rw [ite_eq_right same]
      exact ⟨Nat.le_refl _, fun less => absurd less (Nat.lt_irrefl _)⟩

/-- Withdrawal requests keep the balance of a validator, and never lower its pending total. -/
theorem foldlM_processWithdrawalRequest_pendingPartialWithdrawalTotal
    -- From Electra, withdrawal requests, a validator index and its balance.
    {electra : .pectra ≤ fork} {requests : List WithdrawalRequest} {index : ValidatorIndex}
    {balance : Gwei}
    -- The requests, in turn, take `state` to `after`.
    (computed : requests.foldlM (fun s r => processWithdrawalRequest config s electra r)
      state = .ok after)
    -- The index reads the balance `balance`.
    (found : getBalance state index = .ok balance) :
    -- The index still reads that balance.
    getBalance after index = .ok balance ∧
      -- The pending total of the index does not fall.
      pendingPartialWithdrawalTotal state electra index ≤
        pendingPartialWithdrawalTotal after electra index ∧
      -- When it rises, the balance covers the new total and `MIN_ACTIVATION_BALANCE`.
      (pendingPartialWithdrawalTotal state electra index <
          pendingPartialWithdrawalTotal after electra index →
        pendingPartialWithdrawalTotal after electra index + preset.MIN_ACTIVATION_BALANCE.toNat ≤
          balance.toNat) :=
  -- This bounds the queue when the requests run, not the balance when the withdrawals pay.
  foldlM_ok_invariant
    (fun s => getBalance s index = .ok balance ∧
      pendingPartialWithdrawalTotal state electra index ≤
        pendingPartialWithdrawalTotal s electra index ∧
      (pendingPartialWithdrawalTotal state electra index <
          pendingPartialWithdrawalTotal s electra index →
        pendingPartialWithdrawalTotal s electra index + preset.MIN_ACTIVATION_BALANCE.toNat ≤
          balance.toNat))
    (fun before _ next ⟨read, grown, covered⟩ step => by
      obtain ⟨balances, rises, bound⟩ :=
        processWithdrawalRequest_pendingPartialWithdrawalTotal step read
      refine ⟨?_, Nat.le_trans grown rises, fun less => ?_⟩
      · rw [getBalance_eq_ok_iff] at read ⊢
        rw [balances]
        exact read
      -- A total that this step leaves alone was already covered before it.
      · by_cases raised : pendingPartialWithdrawalTotal before electra index <
            pendingPartialWithdrawalTotal next electra index
        · exact bound raised
        · have := covered (by omega)
          omega)
    ⟨found, Nat.le_refl _, fun less => absurd less (Nat.lt_irrefl _)⟩ computed


/-- Two states with equal registry size and keys find any key at the same index. -/
theorem find_map_val_eq
    -- The preset, fork, states, and lookup key.
    {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}
    -- Both registries have the same size.
    (size : after.validators.data.size = state.validators.data.size)
    -- Every registry position keeps its BLS public key.
    (kept : ∀ (i : Nat) (old : Validator), state.validators.data[i]? = some old →
      ∃ new : Validator, after.validators.data[i]? = some new ∧ new.pubkey = old.pubkey)
    -- The BLS public key being looked up.
    (key : EthLib.Cryptography.Bls.BLSPubkey) :
    -- Both lookups return the same underlying index.
    (findValidatorByPubkey after key).map Fin.val =
      (findValidatorByPubkey state key).map Fin.val := by
  -- The predicate the lookup tests has the same truth value at a position.
  have agree : ∀ i (inside : i < state.validators.data.size),
      (after.validators.data[i]'(size ▸ inside)).pubkey = key ↔
        state.validators.data[i].pubkey = key := by
    intro i inside
    obtain ⟨new, found, pubkey⟩ := kept i _ (Array.getElem?_eq_getElem inside)
    have eq : after.validators.data[i]'(size ▸ inside) = new := by
      rw [Array.getElem?_eq_getElem (size ▸ inside)] at found
      exact Option.some.inj found
    rw [eq, pubkey]
  cases foundState : findValidatorByPubkey state key with
  | none =>
    cases foundAfter : findValidatorByPubkey after key with
    | none => rfl
    | some position =>
      exfalso
      have hit := (Array.findFinIdx?_eq_some_iff.mp foundAfter).1
      have inside : position.val < state.validators.data.size := size ▸ position.isLt
      have keyEq : state.validators.data[position.val].pubkey = key :=
        (agree position.val inside).mp (beq_iff_eq.mp hit)
      have none := Array.findFinIdx?_eq_none_iff.mp foundState
        state.validators.data[position.val] (Array.getElem_mem _)
      exact none (beq_iff_eq.mpr keyEq)
  | some position =>
    cases foundAfter : findValidatorByPubkey after key with
    | none =>
      exfalso
      have hit := (Array.findFinIdx?_eq_some_iff.mp foundState).1
      have inside : position.val < after.validators.data.size := size.symm ▸ position.isLt
      have keyEq : after.validators.data[position.val].pubkey = key := by
        have := (agree position.val position.isLt).mpr (beq_iff_eq.mp hit)
        convert this using 2
      have none := Array.findFinIdx?_eq_none_iff.mp foundAfter
        after.validators.data[position.val] (Array.getElem_mem _)
      exact none (beq_iff_eq.mpr keyEq)
    | some other =>
      -- Each position is at most the other, by firstness on both sides.
      have hitState := Array.findFinIdx?_eq_some_iff.mp foundState
      have hitAfter := Array.findFinIdx?_eq_some_iff.mp foundAfter
      have leOne : other.val ≤ position.val := by
        by_contra gt
        have inside : position.val < after.validators.data.size :=
          size.symm ▸ position.isLt
        have keyEq : after.validators.data[position.val].pubkey = key := by
          have := (agree position.val position.isLt).mpr (beq_iff_eq.mp hitState.1)
          convert this using 2
        exact hitAfter.2 ⟨position.val, inside⟩ (by exact Nat.lt_of_not_le gt)
          (beq_iff_eq.mpr keyEq)
      have leTwo : position.val ≤ other.val := by
        by_contra gt
        have inside : other.val < state.validators.data.size := size ▸ other.isLt
        have keyEq : state.validators.data[other.val].pubkey = key :=
          (agree other.val inside).mp (beq_iff_eq.mp hitAfter.1)
        exact hitState.2 ⟨other.val, inside⟩ (by exact Nat.lt_of_not_le gt)
          (beq_iff_eq.mpr keyEq)
      simp only [Option.map_some]
      exact congrArg some (Nat.le_antisymm leOne leTwo)

/-- Writing one registry record updates that index and keeps every other position. -/
theorem kept_of_data_set
    -- The preset, fork, states, target index, and new record.
    {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {index : Nat} {record : Validator}
    -- The target index is in bounds.
    (inside : index < state.validators.data.size)
    -- The new registry equals the old registry updated at `index`.
    (data : after.validators.data = state.validators.data.set index record inside) :
    -- The registry size is unchanged.
    after.validators.data.size = state.validators.data.size ∧
      -- Position `index` holds `record` and every other position keeps its old record.
      ∀ (i : Nat) (old : Validator), state.validators.data[i]? = some old →
        ∃ new : Validator, after.validators.data[i]? = some new ∧
          (i = index → new = record) ∧ (i ≠ index → new = old) := by
  refine ⟨by rw [data, Array.size_set], fun i old found => ?_⟩
  by_cases same : i = index
  · subst same
    refine ⟨record, ?_, fun _ => rfl, fun ne => absurd rfl ne⟩
    rw [data]
    have inside : i < state.validators.data.size :=
      Array.getElem?_eq_some_iff.mp found |>.1
    simp [inside]
  · refine ⟨old, ?_, fun eq => absurd eq same, fun _ => rfl⟩
    rw [data, Array.getElem?_set_ne _ (Ne.symm same)]
    exact found


/-- Replaying an accepted consolidation request on its post-state is an exact no-op.

An ignored request leaves the state unchanged, and a same-key switch sets compounding credentials.

A queued consolidation sets an exit epoch below `FAR_FUTURE_EPOCH`, failing freshness. -/
theorem processConsolidationRequest_replay_noop {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    (computed : processConsolidationRequest config state electra request =
      .ok after) :
    processConsolidationRequest config after electra request = .ok after := by
  rcases consolidationRequest_cases computed with rfl |
    ⟨index, validator, accepted, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
  · exact computed
  · -- Same-key switch: the successor validator has compounding credentials,
    -- so the switch check fails on a replay.
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨inside, switchedEq⟩ := setValidator_ok run.switchedOk
    have data : run.result.validators.data =
        state.validators.data.set index.toNat
          { run.validator with
            withdrawalCredentials :=
              run.validator.withdrawalCredentials.set 0
                COMPOUNDING_WITHDRAWAL_PREFIX[0] } inside := by
      have validatorsEq : run.result.validators = run.switched.validators :=
        queueExcessActiveBalance_validators run.queuedOk
      rw [validatorsEq, switchedEq]
      rfl
    obtain ⟨size, frame⟩ := kept_of_data_set inside data
    have validatorAt : state.validators.data[index.toNat]? = some run.validator :=
      getValidator_eq_ok_iff.mp run.validatorOk
    have pubkeyKept : ∀ (i : Nat) (old : Validator),
        state.validators.data[i]? = some old →
        ∃ new : Validator, run.result.validators.data[i]? = some new ∧
          new.pubkey = old.pubkey := by
      intro i old found
      obtain ⟨new, foundNew, atIndex, offIndex⟩ := frame i old found
      refine ⟨new, foundNew, ?_⟩
      by_cases same : i = index.toNat
      · rw [atIndex same]
        have oldEq : old = run.validator := by
          rw [same] at found
          exact Option.some.inj (found.symm.trans validatorAt)
        rw [oldEq]
      · rw [offIndex same]
    have findAfter := find_map_val_eq size pubkeyKept request.sourcePubkey
    rw [accepted.first] at findAfter
    obtain ⟨position, foundAfter, positionVal⟩ :
        ∃ position, findValidatorByPubkey run.result request.sourcePubkey =
          some position ∧ position.val = index.toNat := by
      cases found : findValidatorByPubkey run.result request.sourcePubkey with
      | none => simp [found] at findAfter
      | some position =>
        exact ⟨position, rfl, by simpa [found] using findAfter⟩
    have recordAt : run.result.validators.data[position.val]? =
        some { run.validator with
          withdrawalCredentials :=
            run.validator.withdrawalCredentials.set 0
              COMPOUNDING_WITHDRAWAL_PREFIX[0] } := by
      obtain ⟨new, foundNew, atIndex, -⟩ := frame index.toNat validator accepted.found
      rw [positionVal]
      rwa [atIndex rfl] at foundNew
    have checked : ofNatChecked position.val = .ok index :=
      EthLib.Base.Uint64.ofNatChecked_ok_iff.mpr
        ⟨positionVal ▸ index.toNat_lt, positionVal.symm⟩
    have invalid : isValidSwitchToCompoundingRequest run.result request
        run.result.validators.data[position] = false := by
      have recordEq : run.result.validators.data[position] =
          { run.validator with
            withdrawalCredentials :=
              run.validator.withdrawalCredentials.set 0
                COMPOUNDING_WITHDRAWAL_PREFIX[0] } := by
        rw [Array.getElem?_eq_getElem position.isLt] at recordAt
        exact Option.some.inj recordAt
      rw [recordEq]
      simp [isValidSwitchToCompoundingRequest, hasEth1WithdrawalCredential,
        ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
    have sameBeq : (request.sourcePubkey == request.targetPubkey) = true :=
      beq_iff_eq.mpr accepted.same
    unfold processConsolidationRequest
    simp only [sameBeq, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, foundAfter, liftAccessor, liftArith, Except.mapError,
      checked, invalid, Bool.false_eq_true, ↓reduceIte]
  · -- Distinct keys: the source exit epoch is below `FAR_FUTURE_EPOCH`, so replay is a no-op.
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨inside, writtenEq⟩ := setValidator_ok run.writtenOk
    have data : run.result.validators.data =
        state.validators.data.set sourceIndex.toNat
          { source with
            exitEpoch := run.churn.epoch
            withdrawableEpoch := run.withdrawal } inside := by
      have writtenData : run.written.validators.data =
          state.validators.data.set sourceIndex.toNat
            { source with
              exitEpoch := run.churn.epoch
              withdrawableEpoch := run.withdrawal } inside := by
        rw [writtenEq]
        rfl
      exact writtenData
    obtain ⟨size, frame⟩ := kept_of_data_set (state := state) inside data
    have slotEq : run.result.slot = state.slot := by
      show run.written.slot = state.slot
      rw [writtenEq]
      rfl
    have epochEq : getCurrentEpoch run.result = getCurrentEpoch state :=
      congrArg (computeEpochAtSlot preset) slotEq
    -- The churn epoch is after the current epoch and below the far future.
    have churnAfterCurrent : getCurrentEpoch state < run.churn.epoch := by
      have first := (computeConsolidationEpochAndUpdateChurn_first
        run.churned).1
      rw [UInt64.lt_iff_toNat_lt]
      omega
    have churnNotFar : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
      have added := (EthLib.Base.Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
      intro far
      rw [far] at added
      have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
        UInt64.lt_iff_toNat_lt.mp delay
      simp only [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat'] at added
      omega
    -- Every position keeps its key, activation epoch, effective balance, and activity.
    have kept : ∀ (i : Nat) (old : Validator),
        state.validators.data[i]? = some old →
        ∃ new : Validator, run.result.validators.data[i]? = some new ∧
          new.pubkey = old.pubkey ∧
          new.activationEpoch = old.activationEpoch ∧
          new.effectiveBalance = old.effectiveBalance ∧
          isActiveValidator new (getCurrentEpoch state) =
            isActiveValidator old (getCurrentEpoch state) := by
      intro i old found
      obtain ⟨new, foundNew, atIndex, offIndex⟩ := frame i old found
      by_cases same : i = sourceIndex.toNat
      · have oldEq : old = source := by
          rw [same] at found
          exact Option.some.inj (found.symm.trans accepted.sourceAt)
        refine ⟨new, foundNew, ?_, ?_, ?_, ?_⟩
        · rw [atIndex same, oldEq]
        · rw [atIndex same, oldEq]
        · rw [atIndex same, oldEq]
        · rw [atIndex same, oldEq]
          have far : getCurrentEpoch state < FAR_FUTURE_EPOCH := by
            have active := accepted.sourceActive
            simp only [isActiveValidator, accepted.sourceStays, Bool.and_eq_true,
              decide_eq_true_eq] at active
            exact active.2
          simp [isActiveValidator, accepted.sourceStays, churnAfterCurrent, far]
      · refine ⟨new, foundNew, ?_, ?_, ?_, ?_⟩ <;> rw [offIndex same]
    have pubkeyKept : ∀ (i : Nat) (old : Validator),
        state.validators.data[i]? = some old →
        ∃ new : Validator, run.result.validators.data[i]? = some new ∧
          new.pubkey = old.pubkey :=
      fun i old found => by
        obtain ⟨new, foundNew, pubkey, -, -, -⟩ := kept i old found
        exact ⟨new, foundNew, pubkey⟩
    -- The total active balance, and hence the consolidation churn, is the same.
    obtain ⟨churn, churnOk, churnAbove⟩ := accepted.churn
    have totalState : ∃ total, getTotalActiveBalance state = .ok total := by
      cases totalEq : getTotalActiveBalance state with
      | ok total => exact ⟨total, rfl⟩
      | error fault =>
        exfalso
        simp only [getConsolidationChurnLimit, getBalanceChurnLimit, totalEq, bind,
          Except.bind] at churnOk
        split at churnOk <;> cases churnOk
    obtain ⟨total, totalOk⟩ := totalState
    have activeEq : ∀ i, isActiveAt run.result (getCurrentEpoch state) i =
        isActiveAt state (getCurrentEpoch state) i := by
      intro i
      cases found : state.validators.data[i]? with
      | none =>
        have noneAfter : run.result.validators.data[i]? = none := by
          rw [Array.getElem?_eq_none_iff] at found ⊢
          rw [size]
          exact found
        simp [isActiveAt, found, noneAfter]
      | some old =>
        obtain ⟨new, foundNew, -, -, -, active⟩ := kept i old found
        simp [isActiveAt, found, foundNew, active]
    have balanceEq : ∀ i, balanceAt run.result i = balanceAt state i := by
      intro i
      cases found : state.validators.data[i]? with
      | none =>
        have noneAfter : run.result.validators.data[i]? = none := by
          rw [Array.getElem?_eq_none_iff] at found ⊢
          rw [size]
          exact found
        simp [balanceAt, found, noneAfter]
      | some old =>
        obtain ⟨new, foundNew, -, -, effective, -⟩ := kept i old found
        simp [balanceAt, found, foundNew, effective]
    have indicesEq : (getActiveValidatorIndices run.result
          (getCurrentEpoch state)).toFinset =
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
      ext index
      simp only [List.mem_toFinset, mem_getActiveValidatorIndices_iff_isActiveAt,
        activeEq]
    have sumEq : sumMarked run.result.validators.data
          (markIndices run.result.validators.data.size
            (getActiveValidatorIndices run.result (getCurrentEpoch run.result))) =
        sumMarked state.validators.data
          (markIndices state.validators.data.size
            (getActiveValidatorIndices state (getCurrentEpoch state))) := by
      rw [epochEq, sumMarked_markIndices_eq_stake, sumMarked_markIndices_eq_stake,
        indicesEq]
      apply Finset.sum_congr rfl
      intro index _
      exact balanceEq index.toNat
    have totalAfter : getTotalActiveBalance run.result = .ok total := by
      rw [getTotalActiveBalance_eq_ok_iff] at totalOk ⊢
      refine ⟨fun position inside active => ?_, sumEq ▸ totalOk.2.1,
        by rw [sumEq]; exact totalOk.2.2⟩
      apply totalOk.1 position (size ▸ inside)
      have activeAt : isActiveAt run.result (getCurrentEpoch state) position =
          true := by
        rw [epochEq] at active
        exact isActiveAt_eq_true_iff.mpr
          ⟨run.result.validators.data[position],
            Array.getElem?_eq_getElem inside, active⟩
      rw [activeEq] at activeAt
      obtain ⟨validator, found, isActive⟩ := isActiveAt_eq_true_iff.mp activeAt
      have eq : state.validators.data[position]'(size ▸ inside) = validator := by
        rw [Array.getElem?_eq_getElem (size ▸ inside)] at found
        exact Option.some.inj found
      rw [eq]
      exact isActive
    have churnAfter : getConsolidationChurnLimit config run.result = .ok churn := by
      unfold getConsolidationChurnLimit getActivationExitChurnLimit
        getBalanceChurnLimit at churnOk ⊢
      rw [totalOk] at churnOk
      rw [totalAfter]
      exact churnOk
    -- The replay finds the same source and target positions.
    have findSource := find_map_val_eq size pubkeyKept request.sourcePubkey
    rw [accepted.sourceFirst] at findSource
    obtain ⟨sourcePosition, foundSource, sourcePositionVal⟩ :
        ∃ position, findValidatorByPubkey run.result request.sourcePubkey =
          some position ∧ position.val = sourceIndex.toNat := by
      cases found : findValidatorByPubkey run.result request.sourcePubkey with
      | none => simp [found] at findSource
      | some position => exact ⟨position, rfl, by simpa [found] using findSource⟩
    have findTarget := find_map_val_eq size pubkeyKept request.targetPubkey
    rw [accepted.targetFirst] at findTarget
    obtain ⟨targetPosition, foundTarget, targetPositionVal⟩ :
        ∃ position, findValidatorByPubkey run.result request.targetPubkey =
          some position ∧ position.val = targetIndex.toNat := by
      cases found : findValidatorByPubkey run.result request.targetPubkey with
      | none => simp [found] at findTarget
      | some position => exact ⟨position, rfl, by simpa [found] using findTarget⟩
    have sourceChecked : ofNatChecked sourcePosition.val = .ok sourceIndex :=
      EthLib.Base.Uint64.ofNatChecked_ok_iff.mpr
        ⟨sourcePositionVal ▸ sourceIndex.toNat_lt, sourcePositionVal.symm⟩
    have targetChecked : ofNatChecked targetPosition.val = .ok targetIndex :=
      EthLib.Base.Uint64.ofNatChecked_ok_iff.mpr
        ⟨targetPositionVal ▸ targetIndex.toNat_lt, targetPositionVal.symm⟩
    have sourceRecord : run.result.validators.data[sourcePosition] =
        { source with
          exitEpoch := run.churn.epoch
          withdrawableEpoch := run.withdrawal } := by
      obtain ⟨new, foundNew, atIndex, -⟩ :=
        frame sourceIndex.toNat source accepted.sourceAt
      rw [atIndex rfl] at foundNew
      have elem : run.result.validators.data[sourceIndex.toNat]? =
          some run.result.validators.data[sourcePosition] := by
        rw [← sourcePositionVal]
        exact Array.getElem?_eq_getElem sourcePosition.isLt
      exact (Option.some.inj (foundNew.symm.trans elem)).symm
    -- The target is a different position, so its record is unchanged.
    have indicesNe : targetIndex ≠ sourceIndex := by
      intro eq
      apply accepted.different
      have sourceKey : source.pubkey = request.sourcePubkey := by
        obtain ⟨position, found, val⟩ :
            ∃ position, findValidatorByPubkey state request.sourcePubkey =
              some position ∧ position.val = sourceIndex.toNat := by
          cases found : findValidatorByPubkey state request.sourcePubkey with
          | none =>
            have first := accepted.sourceFirst
            simp [found] at first
          | some position =>
            exact ⟨position, rfl, by simpa [found] using accepted.sourceFirst⟩
        have hit := (Array.findFinIdx?_eq_some_iff.mp found).1
        have recordEq : state.validators.data[position] = source := by
          have sourceAt := accepted.sourceAt
          have elem : state.validators.data[sourceIndex.toNat]? =
              some state.validators.data[position] := by
            rw [← val]
            exact Array.getElem?_eq_getElem position.isLt
          exact (Option.some.inj (sourceAt.symm.trans elem)).symm
        rw [recordEq] at hit
        exact beq_iff_eq.mp hit
      have targetKey : target.pubkey = request.targetPubkey := by
        obtain ⟨position, found, val⟩ :
            ∃ position, findValidatorByPubkey state request.targetPubkey =
              some position ∧ position.val = targetIndex.toNat := by
          cases found : findValidatorByPubkey state request.targetPubkey with
          | none =>
            have first := accepted.targetFirst
            simp [found] at first
          | some position =>
            exact ⟨position, rfl, by simpa [found] using accepted.targetFirst⟩
        have hit := (Array.findFinIdx?_eq_some_iff.mp found).1
        have recordEq : state.validators.data[position] = target := by
          have targetAt := accepted.targetAt
          have elem : state.validators.data[targetIndex.toNat]? =
              some state.validators.data[position] := by
            rw [← val]
            exact Array.getElem?_eq_getElem position.isLt
          exact (Option.some.inj (targetAt.symm.trans elem)).symm
        rw [recordEq] at hit
        exact beq_iff_eq.mp hit
      have sameRecord : source = target := by
        have targetAt := accepted.targetAt
        rw [eq] at targetAt
        exact Option.some.inj (accepted.sourceAt.symm.trans targetAt)
      rw [← sourceKey, ← targetKey, sameRecord]
    have targetRecord : run.result.validators.data[targetPosition] = target := by
      obtain ⟨new, foundNew, -, offIndex⟩ :=
        frame targetIndex.toNat target accepted.targetAt
      rw [offIndex (fun eq => indicesNe (UInt64.toNat_inj.mp eq))] at foundNew
      have elem : run.result.validators.data[targetIndex.toNat]? =
          some run.result.validators.data[targetPosition] := by
        rw [← targetPositionVal]
        exact Array.getElem?_eq_getElem targetPosition.isLt
      exact (Option.some.inj (foundNew.symm.trans elem)).symm
    unfold processConsolidationRequest
    by_cases full : (run.result.pendingConsolidations electra).data.size =
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat
    · simp [accepted.different, full, pure, Except.pure]
    · simp [accepted.different, full, churnAfter,
        UInt64.not_le.mpr churnAbove, foundSource, foundTarget,
        sourceChecked, targetChecked, sourceRecord, targetRecord,
        accepted.address, accepted.compounding,
        churnNotFar, liftAccessor, liftArith, Except.mapError, bind, Except.bind,
        pure, Except.pure]

end EthLib.Consensus
