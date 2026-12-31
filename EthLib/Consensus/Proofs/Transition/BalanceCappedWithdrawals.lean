module

public import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# Proofs: the withdrawals keep the capped balance of a validator that may not yet withdraw

The capped balance of a validator is the lesser of its balance and its largest effective balance.

The sweep of a block pays a validator that may not yet withdraw only the part above that cap.

A queued partial withdrawal can take more, so none may name the validator.

From Gloas the withdrawals of builders lower no balance of a validator.

So the withdrawals of a block keep the capped balance of such a validator.

The queue pays a validator at most the amounts of the entries that it reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- A withdrawal appended at the end adds its amount to the total of its validator only. -/
theorem appendWithdrawal_withdrawnFrom_eq {withdrawals after : Array Withdrawal}
    {next next' : WithdrawalIndex} {target : ValidatorIndex} {address : ExecutionAddress}
    {amount : Gwei}
    (computed : appendWithdrawal withdrawals next target address amount = .ok (after, next'))
    (prior : Array Withdrawal) (index : ValidatorIndex) :
    withdrawnFrom (prior ++ after) index = withdrawnFrom (prior ++ withdrawals) index +
      if target = index then amount.toNat else 0 := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at computed
  obtain ⟨_, _, rfl, rfl⟩ := computed
  rw [Array.append_push, withdrawnFrom_push]

/-- The loop of the queued partial withdrawals pays only from the entries that it reads. -/
private theorem getPendingPartialWithdrawals_loop_taken {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} :
    -- The loop runs over any queue, with withdrawals so far.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- It reads `k` more entries.
    ∃ k, result.processedCount = processed + k ∧
      -- Each entry read is withdrawable by the epoch.
      (∀ entry ∈ queue.take k, entry.withdrawableEpoch ≤ epoch) ∧
      -- What it pays each validator does not fall.
      ∀ index, withdrawnFrom withdrawals index ≤ withdrawnFrom result.withdrawals index ∧
        -- It rises by at most the amounts of the entries read that name the validator.
        withdrawnFrom result.withdrawals index ≤ withdrawnFrom withdrawals index +
          (((queue.take k).filter (·.validatorIndex = index)).map (·.amount.toNat)).sum
  | [], _, _, _, _, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, rfl, by simp, by simp⟩
  | pending :: rest, withdrawals, _, processed, result, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, rfl, by simp, by simp⟩
    rename_i reading
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, computed⟩ := computed
    -- The entry read pays at most its amount, and the loop then reads the rest.
    obtain ⟨after, paid, next', ok⟩ : ∃ after : Array Withdrawal,
        (∀ index, withdrawnFrom withdrawals index ≤ withdrawnFrom after index ∧
          withdrawnFrom after index ≤ withdrawnFrom withdrawals index +
            if pending.validatorIndex = index then pending.amount.toNat else 0) ∧
        ∃ next', getPendingPartialWithdrawals.loop state prior epoch limit rest after next'
          (processed + 1) = .ok result := by
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
        refine ⟨appended, fun index => ?_, _, rest'⟩
        have sum := appendWithdrawal_withdrawnFrom_eq appendedOk #[] index
        simp only [Array.empty_append] at sum
        rw [sum]
        exact ⟨Nat.le_add_right _ _, by split <;> simp [UInt64.toNat_min]; omega⟩
      · exact ⟨_, fun _ => ⟨Nat.le_refl _, Nat.le_add_right _ _⟩, _, computed⟩
    obtain ⟨k, counted, taken, sums⟩ := getPendingPartialWithdrawals_loop_taken rest _ _ _ ok
    refine ⟨k + 1, by omega, ?_, fun index => ?_⟩
    · exact List.forall_mem_cons.mpr ⟨UInt64.not_lt.mp fun h => reading (.inl h), taken⟩
    · obtain ⟨low, high⟩ := sums index
      obtain ⟨low', high'⟩ := paid index
      refine ⟨Nat.le_trans low' low, ?_⟩
      rw [List.take_succ_cons, List.filter_cons]
      by_cases same : pending.validatorIndex = index <;> simp [same] at high' ⊢ <;> omega

/-- The loop of the queued partial withdrawals takes nothing from an index that no entry names. -/
theorem getPendingPartialWithdrawals_loop_unnamed {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {index : ValidatorIndex} :
    -- The loop runs over any queue, with withdrawals so far.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- No entry of the queue names `index`.
    (∀ pending ∈ queue, pending.validatorIndex ≠ index) →
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- What the result takes from `index` is what the withdrawals so far take.
    withdrawnFrom (prior ++ result.withdrawals) index =
      withdrawnFrom (prior ++ withdrawals) index := by
  intro queue withdrawals next processed result apart computed
  obtain ⟨k, -, -, sums⟩ := getPendingPartialWithdrawals_loop_taken queue withdrawals next
    processed computed
  obtain ⟨low, high⟩ := sums index
  rw [List.filter_eq_nil_iff.mpr fun pending member => by
    simpa using apart pending (List.mem_of_mem_take member)] at high
  simp only [withdrawnFrom_append, List.map_nil, List.sum_nil] at high ⊢
  omega

/-- The loop of the queued partial withdrawals pays nothing to a validator with an exit epoch. -/
theorem getPendingPartialWithdrawals_loop_exiting {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {index : ValidatorIndex}
    {validator : Validator}
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its exit epoch is set.
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The loop runs over any queue, with withdrawals so far.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- What the result takes from `index` is what the withdrawals so far take.
    withdrawnFrom result.withdrawals index = withdrawnFrom withdrawals index
  | [], _, _, _, _, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | pending :: rest, withdrawals, _, processed, result, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      rfl
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨read, readOk, balance, -, ok⟩ := ok
    split at ok
    · rename_i eligible
      simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨⟨more, _⟩, appended, ok⟩ := ok
      rw [getPendingPartialWithdrawals_loop_exiting found exiting rest _ _ _ ok]
      have sum := appendWithdrawal_withdrawnFrom_eq appended #[] index
      simp only [Array.empty_append] at sum
      rw [sum, ite_eq_right (fun same => ?_), Nat.add_zero]
      -- An eligible validator has no exit epoch, so the entry names another validator.
      subst same
      cases (getValidator_eq_ok_iff.mp readOk).symm.trans found
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq] at eligible
      exact exiting eligible.1.1
    · exact getPendingPartialWithdrawals_loop_exiting found exiting rest _ _ _ ok

/-- From Electra: the queued partial withdrawals read only entries withdrawable by the epoch. -/
theorem getPendingPartialWithdrawals_taken {state : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {start next : WithdrawalIndex}
    {prior partials : Array Withdrawal} {count : Nat}
    -- The pass over the queue pays `partials` and reads `count` entries.
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok { withdrawals := partials, withdrawalIndex := next, processedCount := count }) :
    -- Each entry read is withdrawable by the current epoch.
    (∀ entry ∈ (state.pendingPartialWithdrawals electra).data.toList.take count,
        entry.withdrawableEpoch ≤ getCurrentEpoch state) ∧
      -- What `partials` pays a validator is at most the amounts of its entries read.
      ∀ index, withdrawnFrom partials index ≤
        ((((state.pendingPartialWithdrawals electra).data.toList.take count).filter
          (·.validatorIndex = index)).map (·.amount.toNat)).sum := by
  simp only [getPendingPartialWithdrawals, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  obtain ⟨k, counted, taken, sums⟩ := getPendingPartialWithdrawals_loop_taken _ _ _ _ loopOk
  obtain rfl : count = k := by simpa using counted
  exact ⟨taken, fun index => by simpa [withdrawnFrom] using (sums index).2⟩

/-- The loop of the sweep keeps a validator that may not yet withdraw above a floor. -/
private theorem getValidatorsSweepWithdrawals_loop_floor {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count limit : Nat} {index : ValidatorIndex}
    {validator : Validator} {balance : Gwei} {floor : Nat}
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance)
    -- It is not yet withdrawable at `epoch`.
    (unwithdrawable : epoch < validator.withdrawableEpoch)
    -- The floor is at most its cap.
    (capped : floor ≤ (maxEffectiveBalanceAtFork preset fork validator).toNat) :
    -- The loop starts from any position, with withdrawals so far.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (target : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- What the withdrawals so far take from it, plus the floor, is within its balance.
    withdrawnFrom (prior ++ withdrawals) index + floor ≤ balance.toNat →
    -- The loop gives `result`.
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next target
      processed = .ok result →
    -- What the result takes from it, plus the floor, is still within its balance.
    withdrawnFrom (prior ++ result.withdrawals) index + floor ≤ balance.toNat
  | 0, _, _, _, _, _, bounded, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact bounded
  | visits + 1, withdrawals, _, target, _, _, bounded, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact bounded
    simp only [bind_ok_iff] at computed
    obtain ⟨visited, visitedOk, left, leftOk, computed⟩ := computed
    have leftOk := liftAccessor_ok.mp leftOk
    -- The validator at the target is the tracked one when the target is its index.
    have same : target = index → visited = validator := by
      rintro rfl
      simp only [liftAccessor_ok, getValidator, found] at visitedOk
      exact (Except.ok.inj visitedOk).symm
    split at computed
    · rename_i full
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      refine getValidatorsSweepWithdrawals_loop_floor found held unwithdrawable capped visits
        _ _ _ _ ?_ rest
      rw [appendWithdrawal_withdrawnFrom_eq appendedOk]
      split
      · rename_i named
        rw [same named] at full
        simp only [isFullyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at full
        exact absurd full.1.2 (UInt64.not_le.mpr unwithdrawable)
      · simpa using bounded
    split at computed
    · rename_i excess
      simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq]
        at excess
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      refine getValidatorsSweepWithdrawals_loop_floor found held unwithdrawable capped visits
        _ _ _ _ ?_ rest
      rw [appendWithdrawal_withdrawnFrom_eq appendedOk]
      split
      · rename_i named
        subst named
        have above := excess.2
        rw [same rfl] at above ⊢
        -- The sweep reads the balance left after the withdrawals before it.
        --
        -- So a second visit takes nothing more.
        obtain ⟨read, readAt, sum⟩ := getBalanceAfterWithdrawals_ok leftOk
        rw [held, Option.some.injEq] at readAt
        subst readAt
        have lt := UInt64.lt_iff_toNat_lt.mp above
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
        omega
      · simpa using bounded
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
      obtain ⟨_, _, rest⟩ := computed
      exact getValidatorsSweepWithdrawals_loop_floor found held unwithdrawable capped visits _ _ _ _
        bounded rest

/-- The loop of the sweep leaves a validator that may not yet withdraw its capped balance. -/
theorem getValidatorsSweepWithdrawals_loop_capped {state : BeaconState preset fork}
    {prior : Array Withdrawal} {count limit : Nat} {index : ValidatorIndex}
    {validator : Validator} {balance : Gwei}
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance)
    -- It is not yet withdrawable.
    (unwithdrawable : getCurrentEpoch state < validator.withdrawableEpoch) :
    -- The loop starts from any position, with withdrawals so far.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (target : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- What the withdrawals so far take from it, plus its capped balance, is within its balance.
    withdrawnFrom (prior ++ withdrawals) index +
        min balance.toNat (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
      balance.toNat →
    -- The loop gives `result`.
    getValidatorsSweepWithdrawals.loop state prior (getCurrentEpoch state) count limit visits
      withdrawals next target processed = .ok result →
    -- What the result takes from it, plus its capped balance, is still within its balance.
    withdrawnFrom (prior ++ result.withdrawals) index +
        min balance.toNat (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
      balance.toNat :=
  getValidatorsSweepWithdrawals_loop_floor found held unwithdrawable (Nat.min_le_right _ _)

/-- Before Gloas, the sweep leaves a validator that is not yet withdrawable at least a floor. -/
theorem getExpectedWithdrawals_sweep_floor {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected) {index : ValidatorIndex}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- It is not yet withdrawable.
    (alive : getCurrentEpoch state < validator.withdrawableEpoch) {balance : Gwei}
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance) :
    -- The queue, none before Electra, pays `partials` and reads the entries that `expected` counts.
    ∃ partials next,
      (if electra : .pectra ≤ fork then
        getPendingPartialWithdrawals state electra (state.nextWithdrawalIndex capella) #[]
      else .ok
        { withdrawals := #[]
          withdrawalIndex := state.nextWithdrawalIndex capella
          processedCount := 0 }) =
        .ok
          { withdrawals := partials
            withdrawalIndex := next
            processedCount := expected.processedPartialWithdrawalsCount.toNat } ∧
      -- The floor is the lesser of its balance less what `partials` pays it, and its cap.
      min (balance.toNat - withdrawnFrom partials index)
          (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
        -- The floor is at most its balance less what all expected withdrawals pay it.
        balance.toNat - withdrawnFrom expected.withdrawals index := by
  have total := getExpectedWithdrawals_withdrawnFrom (.inl before) computed held
  simp only [getExpectedWithdrawals, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    liftCount_ok_iff] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, -, _, ⟨-, rfl⟩, _, -, _, -, rfl⟩ := computed
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [noGloas, ↓reduceDIte, Except.ok.injEq] at buildersOk buildersSweepOk
  obtain ⟨rfl, rfl, _⟩ := buildersOk
  obtain ⟨rfl, rfl, _⟩ := buildersSweepOk
  refine ⟨partials, index2, partialsOk, ?_⟩
  simp only [getValidatorsSweepWithdrawals, bind_ok_iff, ensure_ok_iff] at sweepOk
  obtain ⟨_, _, loopOk⟩ := sweepOk
  simp only [Array.empty_append, Array.append_empty, withdrawnFrom_append] at total ⊢
  have floor := getValidatorsSweepWithdrawals_loop_floor found held alive
    (floor := min (balance.toNat - withdrawnFrom partials index) _) (Nat.min_le_right _ _)
    _ _ _ _ _ (by simp only [Array.empty_append, Array.append_empty]; omega) loopOk
  simp only [Array.empty_append, Array.append_empty, withdrawnFrom_append] at floor
  omega

/-- The expected withdrawals leave a validator that may not yet withdraw its capped balance. -/
theorem getExpectedWithdrawals_capped {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} {index : ValidatorIndex}
    -- The fork is before Gloas, or the index names no builder.
    (named : fork < .glamsterdam ∨ isBuilderIndex index = false)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected)
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- Its balance is `balance`.
    {balance : Gwei} (held : state.balances.data[index.toNat]? = some balance)
    -- It is not yet withdrawable.
    (unwithdrawable : getCurrentEpoch state < validator.withdrawableEpoch)
    -- It has an exit epoch, or from Electra no queued partial withdrawal names it.
    (unqueued : validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∨ ∀ electra : .pectra ≤ fork,
      ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex ≠ index) :
    -- What the withdrawals take from it, plus its capped balance, is within its balance.
    withdrawnFrom expected.withdrawals index +
        min balance.toNat (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
      balance.toNat := by
  unfold getExpectedWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
  -- The withdrawals before the sweep take nothing from the validator.
  have quiet : ∀ {first : Array Withdrawal}, withdrawnFrom first index = 0 →
      ∀ {start : WithdrawalIndex} {result : WithdrawalsPart},
      (if electra : .pectra ≤ fork then
          getPendingPartialWithdrawals state electra start first
        else pure { withdrawals := #[], withdrawalIndex := start, processedCount := 0 }) =
          .ok result →
      withdrawnFrom (first ++ result.withdrawals) index = 0 := by
    intro first zero start result ok
    split at ok
    · rename_i electra
      unfold getPendingPartialWithdrawals at ok
      simp only [bind_ok_iff, ensure_ok_iff] at ok
      obtain ⟨_, _, _, _, loopOk⟩ := ok
      rcases unqueued with exiting | unqueued
      · rw [withdrawnFrom_append, getPendingPartialWithdrawals_loop_exiting found exiting _ _ _ _
          loopOk, zero]
        simp [withdrawnFrom]
      rw [getPendingPartialWithdrawals_loop_unnamed _ _ _ _
        (fun pending member => unqueued electra pending (Array.mem_toList_iff.mp member)) loopOk]
      simpa using zero
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      simpa using zero
  have sweepFrom {first : Array Withdrawal} (zero : withdrawnFrom first index = 0)
      (sweepOk : getValidatorsSweepWithdrawals state capella index3 first =
        .ok { withdrawals := sweep, withdrawalIndex := index4, processedCount := ‹_› }) :
      withdrawnFrom (first ++ sweep) index +
          min balance.toNat (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
        balance.toNat := by
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    exact getValidatorsSweepWithdrawals_loop_capped found held unwithdrawable _ _ _ _ _
      (by simpa [zero] using Nat.min_le_left _ _) loopOk
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the withdrawals of builders take nothing from the validator.
    have notBuilder : isBuilderIndex index = false :=
      named.resolve_left (Nat.not_lt_of_le gloas)
    simp only [gloas, ↓reduceDIte] at buildersOk buildersSweepOk
    have one : AllBuilders builders := fun withdrawal member => by
      obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    have three : AllBuilders buildersSweep := fun withdrawal member => by
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
      rw [named]
      exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
    have two := quiet (withdrawnFrom_of_allBuilders one notBuilder) partialsOk
    exact sweepFrom (by
      rw [withdrawnFrom_append, two, withdrawnFrom_of_allBuilders three notBuilder]) sweepOk
  · simp only [gloas, ↓reduceDIte, Except.ok.injEq] at buildersOk buildersSweepOk
    obtain ⟨rfl, rfl, _⟩ := buildersOk
    obtain ⟨rfl, rfl, _⟩ := buildersSweepOk
    have two := quiet (first := #[]) (by simp [withdrawnFrom]) partialsOk
    exact sweepFrom (by rw [withdrawnFrom_append, two]; simp [withdrawnFrom]) sweepOk

/-- Withdrawals keep the balance at a position when each one that names it pays a builder. -/
theorem applyWithdrawals_unnamed {index : Nat} :
    ∀ (withdrawals : List Withdrawal) (state after : BeaconState preset fork),
    withdrawals.foldlM applyWithdrawal state = .ok after →
    (∀ withdrawal ∈ withdrawals, withdrawal.validatorIndex.toNat = index →
      .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) →
    after.balances.data[index]? = state.balances.data[index]?
  | [], state, after, computed, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | withdrawal :: rest, state, after, computed, builders => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, computed⟩ := computed
    rw [applyWithdrawals_unnamed rest middle after computed
      fun other member => builders other (List.mem_cons_of_mem _ member)]
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨plain, lowered⟩⟩ := applyWithdrawal_cases step
    · rfl
    · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      have apart : withdrawal.validatorIndex.toNat ≠ index :=
        fun same => plain (builders withdrawal List.mem_cons_self same)
      simp [BeaconState.putBalance, apart]

/-- The withdrawals of a block keep the capped balance of a validator that may not yet withdraw. -/
theorem processWithdrawals_capped {state after : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The withdrawals of the block take `state` to `after`.
    (computed : processWithdrawals state capella payload = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- It is not yet withdrawable.
    (unwithdrawable : getCurrentEpoch state < validator.withdrawableEpoch)
    -- From Electra, no queued partial withdrawal names it.
    (unqueued : ∀ electra : .pectra ≤ fork,
      ∀ pending ∈ (state.pendingPartialWithdrawals electra).data,
        pending.validatorIndex.toNat ≠ index) :
    -- Its balance before is `earlier`.
    ∀ earlier, state.balances.data[index]? = some earlier →
      -- Its balance after is `later`.
      ∃ later, after.balances.data[index]? = some later ∧
        -- The lesser of the balance and its largest effective balance does not fall.
        min earlier (maxEffectiveBalanceAtFork preset fork validator) ≤
          min later (maxEffectiveBalanceAtFork preset fork validator) := by
  intro earlier atEarlier
  -- A balance that the withdrawals lower to no less than its capped value keeps it.
  have kept : ∀ applied : BeaconState preset fork, after.balances = applied.balances →
      ∀ later, applied.balances.data[index]? = some later →
      min earlier.toNat (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
        later.toNat →
      ∃ later, after.balances.data[index]? = some later ∧
        min earlier (maxEffectiveBalanceAtFork preset fork validator) ≤
          min later (maxEffectiveBalanceAtFork preset fork validator) := by
    intro applied balances later atLater low
    refine ⟨later, by rw [balances]; exact atLater, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_min, UInt64.toNat_min]
    omega
  -- The withdrawals that the step applies are the expected ones, or there are none.
  have applies : ∀ expected, getExpectedWithdrawals state capella = .ok expected →
      applyExpectedWithdrawals state capella expected = .ok after →
      ∃ later, after.balances.data[index]? = some later ∧
        min earlier (maxEffectiveBalanceAtFork preset fork validator) ≤
          min later (maxEffectiveBalanceAtFork preset fork validator) := by
    intro expected expectedOk appliedOk
    obtain ⟨applied, appliedOk, balances, -⟩ := applyExpectedWithdrawals_balances appliedOk
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    by_cases plain : index < 2 ^ 64 ∧
        ¬ (.glamsterdam ≤ fork ∧ isBuilderIndex index.toUInt64 = true)
    · -- The index names the validator, and only the sweep pays it.
      have same : index.toUInt64.toNat = index := UInt64.toNat_ofNat_of_lt' plain.1
      have named : fork < .glamsterdam ∨ isBuilderIndex index.toUInt64 = false := by
        by_cases gloas : .glamsterdam ≤ fork
        · exact .inr (Bool.eq_false_iff.mpr fun builder => plain.2 ⟨gloas, builder⟩)
        · exact .inl (Nat.lt_of_not_le gloas)
      rw [← same] at found atEarlier
      have bound := getExpectedWithdrawals_capped named expectedOk found atEarlier
        unwithdrawable (.inr fun electra pending member equal =>
          unqueued electra pending member (by rw [equal, same]))
      have lowered := applyWithdrawals_balance named _ _ _ _ appliedOk atEarlier
        (by simp only [Array.toArray_toList]; omega)
      rw [same] at lowered
      cases atLater : applied.balances.data[index]? with
      | none => simp [atLater] at lowered
      | some later =>
        simp only [atLater, Option.map_some, Option.some.injEq, Array.toArray_toList] at lowered
        exact kept applied balances later atLater (by omega)
    · -- No withdrawal lowers the balance at the index.
      have unchanged := applyWithdrawals_unnamed (index := index) _ _ _ appliedOk
        fun withdrawal _ atIndex => by
          have small : index < 2 ^ 64 := by
            have := UInt64.toNat_lt_size withdrawal.validatorIndex
            simp only [UInt64.size] at this
            omega
          have equal : withdrawal.validatorIndex = index.toUInt64 :=
            UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat_of_lt' small, atIndex])
          rw [equal]
          exact Classical.not_not.mp fun builder => plain ⟨small, builder⟩
      exact kept applied balances earlier (unchanged.trans atEarlier) (Nat.min_le_left _ _)
  exact processWithdrawals_of
    (fun _ t => ∃ later, t.balances.data[index]? = some later ∧
      min earlier (maxEffectiveBalanceAtFork preset fork validator) ≤
        min later (maxEffectiveBalanceAtFork preset fork validator))
    ⟨earlier, atEarlier, UInt64.le_refl _⟩ (applies _) computed

/-- The balance left depends only on what the withdrawals take from the index. -/
private theorem getBalanceAfterWithdrawals_congr {state : BeaconState preset fork}
    {index : ValidatorIndex} {withdrawals other : Array Withdrawal} {left : Gwei}
    (same : withdrawnFrom other index = withdrawnFrom withdrawals index)
    (computed : getBalanceAfterWithdrawals state index withdrawals = .ok left) :
    getBalanceAfterWithdrawals state index other = .ok left := by
  obtain ⟨balance, found, sum⟩ := getBalanceAfterWithdrawals_ok computed
  obtain ⟨left', ok'⟩ := getBalanceAfterWithdrawals_exists (withdrawals := other) found
    (by omega)
  obtain ⟨balance', found', sum'⟩ := getBalanceAfterWithdrawals_ok ok'
  rw [found, Option.some.injEq] at found'
  subst found'
  rw [ok', UInt64.toNat_inj.mp (by omega : left'.toNat = left.toNat)]

/-- The loop of the queued partial withdrawals passes while the balances cover the withdrawals. -/
private theorem getPendingPartialWithdrawals_loop_ok_mono {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {target : ValidatorIndex}
    -- The balances and the registry have one length.
    (matched : state.balances.data.size = state.validators.data.size) :
    -- The loop runs over any queue, with withdrawals so far.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat),
    -- Each queued entry names a validator of the registry.
    (∀ pending ∈ queue, pending.validatorIndex.toNat < state.validators.data.size) →
    -- The withdrawal indices have room below `2^64`.
    next.toNat + limit < 2 ^ 64 + prior.size + withdrawals.size →
    -- The balances cover what the withdrawals so far take.
    (∀ (index : ValidatorIndex) (balance : Gwei),
      state.balances.data[index.toNat]? = some balance →
      withdrawnFrom (prior ++ withdrawals) index ≤ balance.toNat) →
    -- The loop passes with `result`.
    ∃ result, getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next
      processed = .ok result ∧
      -- What it takes from the target validator only grows.
      withdrawnFrom withdrawals target ≤ withdrawnFrom result.withdrawals target
  | [], _, _, _, _, _, _ => ⟨_, rfl, Nat.le_refl _⟩
  | pending :: rest, withdrawals, next, processed, inside, room, covered => by
    simp only [getPendingPartialWithdrawals.loop]
    split
    · exact ⟨_, rfl, Nat.le_refl _⟩
    have here := inside pending List.mem_cons_self
    have later := fun other member => inside other (List.mem_cons_of_mem pending member)
    have validatorOk := getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem here)
    have found := Array.getElem?_eq_getElem (matched ▸ here)
    obtain ⟨left, leftOk⟩ := getBalanceAfterWithdrawals_exists found (covered _ _ found)
    rw [liftAccessor_ok.mpr validatorOk, ok_bind, liftAccessor_ok.mpr leftOk, ok_bind]
    split
    · rename_i eligible
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
        at eligible
      have appended := appendWithdrawal_eq (withdrawals := withdrawals) (next := next)
        (index := pending.validatorIndex) (address := credentialAddress
          state.validators.data[pending.validatorIndex.toNat].withdrawalCredentials)
        (amount := min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount) (by omega)
      rw [liftAccessor_ok.mpr appended, ok_bind]
      obtain ⟨result, ok, grows⟩ := getPendingPartialWithdrawals_loop_ok_mono
        (prior := prior) (epoch := epoch) (limit := limit) (target := target) matched rest _
        (next + 1) (processed + 1) later (by simp; omega)
        fun index balance read => appendWithdrawal_withdrawnFrom read (covered index balance read)
          leftOk (toNat_min_sub_le_self eligible.2) appended
      refine ⟨result, ok, Nat.le_trans ?_ grows⟩
      rw [withdrawnFrom_push]
      exact Nat.le_add_right _ _
    · exact getPendingPartialWithdrawals_loop_ok_mono matched rest _ _ _ later room covered

/-- The loop of the queued partial withdrawals after builder withdrawals, and with none before. -/
private theorem getPendingPartialWithdrawals_loop_mirror {state : BeaconState preset fork}
    {first : Array Withdrawal} {epoch : Epoch} {limitA limitB most room : Nat}
    {target : ValidatorIndex}
    -- The balances and the registry have one length.
    (matched : state.balances.data.size = state.validators.data.size)
    -- The registry holds at most `2^40` entries.
    (small : state.validators.data.size ≤ 2 ^ 40)
    -- Each withdrawal of `first` names a builder.
    (builders : AllBuilders first)
    -- The run after `first` has the limit `first.size + most`, capped at `room`.
    (limitAEq : limitA = min (first.size + most) room)
    -- The run with none before has the limit `most`, capped at `room`.
    (limitBEq : limitB = min most room) :
    -- The two runs read one queue, each with its withdrawals so far.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawalsA withdrawalsB : Array Withdrawal)
      (nextA nextB : WithdrawalIndex) (processedA processedB : Nat)
      {resultA : WithdrawalsPart},
    -- Each queued entry names a validator of the registry.
    (∀ pending ∈ queue, pending.validatorIndex.toNat < state.validators.data.size) →
    -- The withdrawals so far of both runs take the same from each validator.
    (∀ index, withdrawnFrom withdrawalsA index = withdrawnFrom withdrawalsB index) →
    -- They have one size.
    withdrawalsA.size = withdrawalsB.size →
    -- The next withdrawal index of the run after `first` is ahead by the size of `first`.
    nextA.toNat = nextB.toNat + first.size →
    -- The balances cover what the withdrawals so far of the run with none before take.
    (∀ (index : ValidatorIndex) (balance : Gwei),
      state.balances.data[index.toNat]? = some balance →
      withdrawnFrom (#[] ++ withdrawalsB) index ≤ balance.toNat) →
    -- The run after `first` passes with `resultA`.
    getPendingPartialWithdrawals.loop state first epoch limitA queue withdrawalsA nextA
      processedA = .ok resultA →
    -- The run with none before passes with `resultB`.
    ∃ resultB, getPendingPartialWithdrawals.loop state #[] epoch limitB queue withdrawalsB nextB
      processedB = .ok resultB ∧
      -- The run after `first` takes no more from the target validator.
      withdrawnFrom resultA.withdrawals target ≤ withdrawnFrom resultB.withdrawals target
  | [], _, _, _, _, _, _, _, _, same, _, _, _, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨_, rfl, Nat.le_of_eq (same target)⟩
  | pending :: rest, withdrawalsA, withdrawalsB, nextA, nextB, processedA, processedB, _, inside,
      same, sized, offset, covered, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    by_cases early : epoch < pending.withdrawableEpoch
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (.inl early))] at computed
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      refine ⟨⟨withdrawalsB, nextB, processedB⟩, ?_, Nat.le_of_eq (same target)⟩
      simp only [getPendingPartialWithdrawals.loop]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (.inl early))]
      rfl
    by_cases full : limitA ≤ first.size + withdrawalsA.size
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (.inr full))] at computed
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      have bound := UInt64.toNat_lt nextA
      obtain ⟨result, ok, grows⟩ := getPendingPartialWithdrawals_loop_ok_mono
        (prior := #[]) (epoch := epoch) (limit := limitB) (target := target) matched
        (pending :: rest) withdrawalsB nextB processedB inside
        (by simp only [Array.size_empty]; simp at bound; omega) covered
      exact ⟨result, ok, by rw [same target]; exact grows⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨early, full⟩))] at computed
    have continues : ¬ (epoch < pending.withdrawableEpoch ∨
        limitB ≤ (#[] : Array Withdrawal).size + withdrawalsB.size) := by
      refine not_or.mpr ⟨early, ?_⟩
      simp only [Array.size_empty]
      omega
    simp only [bind_ok_iff] at computed
    obtain ⟨validator, validatorOk, left, leftOk, computed⟩ := computed
    have here := inside pending List.mem_cons_self
    have later := fun other member => inside other (List.mem_cons_of_mem pending member)
    have leftOkB : getBalanceAfterWithdrawals state pending.validatorIndex
        (#[] ++ withdrawalsB) = .ok left := by
      refine getBalanceAfterWithdrawals_congr ?_ (liftAccessor_ok.mp leftOk)
      rw [withdrawnFrom_append, withdrawnFrom_append,
        withdrawnFrom_of_allBuilders builders (isBuilderIndex_eq_false_of_lt (by omega)),
        same]
      simp [withdrawnFrom]
    simp only [getPendingPartialWithdrawals.loop]
    rw [ite_eq_right_of_eq_false _ _ (eq_false continues), validatorOk, ok_bind,
      liftAccessor_ok.mpr leftOkB, ok_bind]
    split at computed
    · rename_i eligible
      rw [ite_eq_left_of_eq_true _ _ (eq_true eligible)]
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
        at eligible
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, computed⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, liftArith, mapError_ok_iff,
        Uint64.addChecked_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at appendedOk
      obtain ⟨following', ⟨fits, followingNat⟩, rfl, rfl⟩ := appendedOk
      have one : (1 : UInt64).toNat = 1 := rfl
      have appendedB := appendWithdrawal_eq (withdrawals := withdrawalsB)
        (next := nextB) (index := pending.validatorIndex)
        (address := credentialAddress validator.withdrawalCredentials)
        (amount := min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount) (by omega)
      rw [liftAccessor_ok.mpr appendedB, ok_bind]
      refine getPendingPartialWithdrawals_loop_mirror matched small builders limitAEq limitBEq
        rest _ _ _ _ _ _ later (fun index => ?_) (by simp [sized]) ?_ ?_ computed
      · rw [withdrawnFrom_push, withdrawnFrom_push, same]
      · have : (nextB + 1).toNat = nextB.toNat + 1 := by
          rw [UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
        show following'.toNat = (nextB + 1).toNat + first.size
        rw [this]
        rw [one] at followingNat
        omega
      · exact fun index balance read => appendWithdrawal_withdrawnFrom read
          (covered index balance read) leftOkB (toNat_min_sub_le_self eligible.2) appendedB
    · rename_i ineligible
      rw [ite_eq_right_of_eq_false _ _ (eq_false ineligible)]
      exact getPendingPartialWithdrawals_loop_mirror matched small builders limitAEq limitBEq
        rest _ _ _ _ _ _ later same sized offset covered computed

/-- From Gloas, the sweep leaves a validator that is not yet withdrawable at least a floor. -/
theorem getExpectedWithdrawals_sweep_floor_gloas {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected)
    -- The balances and the registry have one length.
    (matched : state.balances.data.size = state.validators.data.size)
    -- Each queued partial withdrawal names a validator of the registry.
    (inside : ∀ electra : .pectra ≤ fork, ∀ entry ∈ (state.pendingPartialWithdrawals electra).data,
      entry.validatorIndex.toNat < state.validators.data.size)
    -- The registry holds at most `2^40` entries.
    (small : state.validators.data.size ≤ 2 ^ 40) {index : ValidatorIndex}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- It is not yet withdrawable.
    (alive : getCurrentEpoch state < validator.withdrawableEpoch) {balance : Gwei}
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance) :
    -- The queued partial withdrawals, read with no prior withdrawals, pay `partials`.
    ∃ partials next count,
      getPendingPartialWithdrawals state (Nat.le_trans (by decide) gloas)
          (state.nextWithdrawalIndex capella) #[] =
            .ok { withdrawals := partials, withdrawalIndex := next, processedCount := count } ∧
      -- The floor is the lesser of its balance less what `partials` pays it, and its cap.
      min (balance.toNat - withdrawnFrom partials index)
          (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
        -- The floor is at most its balance less what all expected withdrawals pay it.
        balance.toNat - withdrawnFrom expected.withdrawals index := by
  -- No builder withdrawal names a validator of a registry of at most `2^40` entries.
  have notBuilder : isBuilderIndex index = false := isBuilderIndex_eq_false_of_lt (by
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega)
  have total := getExpectedWithdrawals_withdrawnFrom (.inr notBuilder) computed held
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold getExpectedWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
  simp only [gloas, electra, ↓reduceDIte] at buildersOk partialsOk buildersSweepOk
  -- The withdrawals of builders name no validator.
  have one : AllBuilders builders := fun withdrawal member => by
    obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  have three : AllBuilders buildersSweep := fun withdrawal member => by
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  -- The queue after the builders starts as many indices later as there are builder withdrawals.
  have offset := (getBuilderWithdrawals_run buildersOk).2.2
  unfold getPendingPartialWithdrawals at partialsOk
  simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
  obtain ⟨room, roomOk, _, _, loopOk⟩ := partialsOk
  -- The builder withdrawals only leave less room to the queue, so it pays the validator no more.
  --
  -- The queue read with no prior withdrawals passes, and pays the validator no less.
  obtain ⟨resultB, okB, le⟩ := getPendingPartialWithdrawals_loop_mirror (target := index)
    (limitB := min preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat room.toNat)
    (processedB := 0) (nextB := state.nextWithdrawalIndex capella) (withdrawalsB := #[])
    matched small one rfl rfl _ _ _ _
    (fun pending member => inside electra pending (Array.mem_toList_iff.mp member))
    (fun _ => rfl) rfl offset (fun _ _ _ => by simp [withdrawnFrom]) loopOk
  refine ⟨resultB.withdrawals, resultB.withdrawalIndex, resultB.processedCount, ?_, ?_⟩
  · unfold getPendingPartialWithdrawals
    rw [roomOk, ok_bind]
    simp only [Array.size_empty, Nat.zero_add, bind_ok_iff, ensure_ok_iff]
    exact ⟨(), Nat.zero_le _, okB⟩
  · unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, sweepLoopOk⟩ := sweepOk
    have floor := getValidatorsSweepWithdrawals_loop_floor found held alive
      (floor := min (balance.toNat - withdrawnFrom partials index) _) (Nat.min_le_right _ _)
      _ _ _ _ _ ?_ sweepLoopOk
    · simp only [withdrawnFrom_append, withdrawnFrom_of_allBuilders one notBuilder,
        withdrawnFrom_of_allBuilders three notBuilder] at total floor le ⊢
      omega
    · simp only [Array.append_empty, withdrawnFrom_append,
        withdrawnFrom_of_allBuilders one notBuilder,
        withdrawnFrom_of_allBuilders three notBuilder] at total ⊢
      omega

/-- From Gloas, the sweep leaves a validator that is not yet withdrawable at least a floor. -/
theorem getExpectedWithdrawals_sweep_floor_builders {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected)
    -- The registry holds at most `2^40` entries.
    (small : state.validators.data.size ≤ 2 ^ 40) {index : ValidatorIndex}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- It is not yet withdrawable.
    (alive : getCurrentEpoch state < validator.withdrawableEpoch) {balance : Gwei}
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance) :
    -- The withdrawals of builders come first, from the next withdrawal index.
    ∃ builders next count partials next' count',
      getBuilderWithdrawals state gloas (state.nextWithdrawalIndex capella) #[] =
        .ok { withdrawals := builders, withdrawalIndex := next, processedCount := count } ∧
      -- The queued partial withdrawals are read after them, as the payload reads them.
      getPendingPartialWithdrawals state (Nat.le_trans (by decide) gloas) next builders =
        .ok { withdrawals := partials, withdrawalIndex := next', processedCount := count' } ∧
      -- The floor is the lesser of its balance less what `partials` pays it, and its cap.
      min (balance.toNat - withdrawnFrom partials index)
          (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
        -- The floor is at most its balance less what all expected withdrawals pay it.
        balance.toNat - withdrawnFrom expected.withdrawals index := by
  -- No builder withdrawal names a validator of a registry of at most `2^40` entries.
  have notBuilder : isBuilderIndex index = false := isBuilderIndex_eq_false_of_lt (by
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega)
  have total := getExpectedWithdrawals_withdrawnFrom (.inr notBuilder) computed held
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold getExpectedWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
  simp only [gloas, electra, ↓reduceDIte] at buildersOk partialsOk buildersSweepOk
  -- The withdrawals of builders name no validator.
  have one : AllBuilders builders := fun withdrawal member => by
    obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  have three : AllBuilders buildersSweep := fun withdrawal member => by
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  refine ⟨builders, index1, _, partials, index2, _, buildersOk, partialsOk, ?_⟩
  unfold getValidatorsSweepWithdrawals at sweepOk
  simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
  obtain ⟨_, _, sweepLoopOk⟩ := sweepOk
  have floor := getValidatorsSweepWithdrawals_loop_floor found held alive
    (floor := min (balance.toNat - withdrawnFrom partials index) _) (Nat.min_le_right _ _)
    _ _ _ _ _ ?_ sweepLoopOk
  · simp only [withdrawnFrom_append, withdrawnFrom_of_allBuilders one notBuilder,
      withdrawnFrom_of_allBuilders three notBuilder] at total floor ⊢
    omega
  · simp only [Array.append_empty, withdrawnFrom_append,
      withdrawnFrom_of_allBuilders one notBuilder,
      withdrawnFrom_of_allBuilders three notBuilder] at total ⊢
    omega

end EthLib.Consensus
