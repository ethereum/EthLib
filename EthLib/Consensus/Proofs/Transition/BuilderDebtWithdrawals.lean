module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
public import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts

/-!
# Proofs: the withdrawals of a block keep each builder's debt covered

[EIP-7732] adds the withdrawals of builders.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-! ## Totals of withdrawals -/

/-- What queued builder withdrawals pay under one withdrawal index. -/
def paidUnder (named : ValidatorIndex) (queue : List BuilderPendingWithdrawal) : Nat :=
  (queue.map fun pending => if convertBuilderIndexToValidatorIndex pending.builderIndex = named
    then pending.amount.toNat else 0).sum

/-- What is paid under the index of a builder is what it owes, without aliases that pay. -/
theorem paidUnder_eq_owedBy {index : BuilderIndex} :
    ∀ {queue : List BuilderPendingWithdrawal}, (∀ pending ∈ queue,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0) →
    paidUnder (convertBuilderIndexToValidatorIndex index) queue = owedBy index queue
  | [], _ => rfl
  | pending :: rest, alias => by
    have := paidUnder_eq_owedBy (queue := rest) fun other member =>
      alias other (List.mem_cons_of_mem _ member)
    simp only [paidUnder, owedBy, List.map_cons, List.sum_cons] at this ⊢
    rw [this]
    congr 1
    by_cases same : pending.builderIndex = index
    · simp [same]
    · by_cases named : convertBuilderIndexToValidatorIndex pending.builderIndex =
          convertBuilderIndexToValidatorIndex index
      · rcases alias pending List.mem_cons_self named with equal | zero
        · exact absurd equal same
        · simp [zero]
      · simp [same, named]

/-- A queued withdrawal whose index aliases that of a builder is its own or pays nothing. -/
theorem BuilderDebtSettled.alias
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The form inside a block holds at `state`.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- The builder index is below 2^40.
    (small : index.toNat < 2 ^ 40) :
    -- The claim is on each queued builder withdrawal under the withdrawal index of the builder.
    ∀ pending ∈ (state.builderPendingWithdrawals gloas).data.toList,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        -- The withdrawal is of that builder, or has no amount.
        pending.builderIndex = index ∨ pending.amount = 0 := by
  intro pending member same
  -- A withdrawal names a builder by its index with a flag at bit 40.
  --
  -- So an index must stay below 2^40 to name one builder alone, for builders and for validators.
  --
  -- The flag `2^40`: Gloas beacon chain specification, §Constants, Index flags.
  by_cases inside : pending.builderIndex.toNat < 2 ^ 40
  · exact .inl ((convertBuilderIndexToValidatorIndex_inj inside small).mp same)
  · right
    have none : builderBalance state gloas pending.builderIndex = 0 :=
      Nat.eq_zero_of_not_pos fun positive => by
        have := builderIndex_lt_of_balance_pos positive
        omega
    have covered := holds.covered pending.builderIndex
    have := amount_le_owedBy member
    unfold pendingBuilderTotal at covered
    exact UInt64.toNat_inj.mp (by simp; omega)

/-! ## The parts of the expected withdrawals -/

/-- The loop of the queued builder withdrawals pays the first entries that it reads. -/
theorem getBuilderWithdrawals_loop_paid {prior : Array Withdrawal} {limit : UInt64} :
    -- The rest `queue`, the `withdrawals` so far, the `next` index and the count `processed`.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The loop over the queued builder withdrawals gives `result`.
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    -- The loop reads some number `read` of entries, at most the length of the queue.
    ∃ read ≤ queue.length,
      -- The count of the result grows by `read`.
      result.processedCount = processed + read ∧
      -- The result holds `read` more withdrawals.
      result.withdrawals.size = withdrawals.size + read ∧
      -- Under each withdrawal index, the result pays the first `read` entries on top.
      ∀ named,
      withdrawnFrom result.withdrawals named = withdrawnFrom withdrawals named +
        paidUnder named (queue.take read)
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, Nat.le_refl _, rfl, rfl, fun _ => by simp [paidUnder]⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, Nat.zero_le _, rfl, rfl, fun _ => by simp [paidUnder]⟩
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨read, le, count, size, paid⟩ := getBuilderWithdrawals_loop_paid rest _ _ _ loopOk
      refine ⟨read + 1, by simpa using le, by omega, by rw [size, Array.size_push]; omega,
        fun named => ?_⟩
      rw [paid, withdrawnFrom_push]
      simp only [paidUnder, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

/-- The loop of the queued builder withdrawals reads the whole queue, or fills the payload. -/
private theorem getBuilderWithdrawals_loop_stops {prior : Array Withdrawal} {limit : UInt64} :
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    result.processedCount = processed + queue.length ∨
      limit.toNat ≤ prior.size + result.withdrawals.size
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .inl rfl
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · rename_i full
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .inr full
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, -, loopOk⟩ := computed
      rcases getBuilderWithdrawals_loop_stops rest _ _ _ loopOk with all | full
      · exact .inl (by rw [all, List.length_cons]; omega)
      · exact .inr full

/-- From Gloas, the queued builder withdrawals of a payload are the whole queue, or fill it.

A full payload holds `MAX_WITHDRAWALS_PER_PAYLOAD - 1` withdrawals. -/
private theorem getBuilderWithdrawals_stops {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {result : WithdrawalsPart}
    (computed : getBuilderWithdrawals state gloas start #[] = .ok result) :
    result.processedCount = (state.builderPendingWithdrawals gloas).data.toList.length ∨
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 ≤ result.withdrawals.size := by
  unfold getBuilderWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨limit, limitOk, _, _, loopOk⟩ := computed
  simp only [liftAccessor_ok, liftArith, mapError_ok_iff, Uint64.subChecked_ok_iff] at limitOk
  rcases getBuilderWithdrawals_loop_stops _ _ _ _ loopOk with all | full
  · exact .inl (by rw [all]; simp)
  · right
    simp only [Array.size_empty, Nat.zero_add] at full
    simp only [UInt64.toNat_one] at limitOk
    omega

/-- From Gloas, the sweep of builders pays nothing once the withdrawals before it fill the payload.
-/
private theorem getBuildersSweepWithdrawals_of_full {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    (full : preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 ≤ prior.size) : swept = #[] := by
  unfold getBuildersSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨limit, limitOk, _, _, loopOk⟩ := computed
  simp only [liftAccessor_ok, liftArith, mapError_ok_iff, Uint64.subChecked_ok_iff,
    UInt64.toNat_one] at limitOk
  generalize (min (state.builders gloas).data.size
    preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat : Nat) = visits at loopOk
  cases visits with
  | zero =>
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq,
      WithdrawalsPart.mk.injEq] at loopOk
    exact loopOk.1.symm
  | succ visits =>
    simp only [getBuildersSweepWithdrawals.loop] at loopOk
    split at loopOk
    · simp only [pure, Except.pure, Except.ok.injEq, WithdrawalsPart.mk.injEq] at loopOk
      exact loopOk.1.symm
    · rename_i room
      simp only [Array.size_empty, Nat.add_zero] at room
      omega

/-- Each withdrawal of the loop of the sweep of validators names a validator of the registry. -/
private theorem getValidatorsSweepWithdrawals_loop_registry {prior : Array Withdrawal}
    {epoch : Epoch} {count limit : Nat} :
    -- The `visits` left, the `withdrawals` so far, `next`, `index` and the count `processed`.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- Each withdrawal so far names a position of the registry.
    (∀ withdrawal ∈ withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size) →
    -- The loop of the sweep of validators gives `result`.
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
      processed = .ok result →
    -- Each withdrawal of the result names a position of the registry.
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size
  | 0, _, _, _, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact inside
  | visits + 1, withdrawals, next, index, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact inside
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, validatorOk, _, _, computed⟩ := computed
    have member : index.toNat < state.validators.data.size :=
      (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
    -- A withdrawal appended for this validator names the registry.
    have append : ∀ {appended : Array Withdrawal} {following : WithdrawalIndex}
        {address : ExecutionAddress} {amount : Gwei},
        appendWithdrawal withdrawals next index address amount = .ok (appended, following) →
        ∀ withdrawal ∈ appended.toList,
          withdrawal.validatorIndex.toNat < state.validators.data.size := by
      intro appended following address amount appendedOk withdrawal listed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at listed
      rcases listed with listed | rfl
      · exact inside _ listed
      · exact member
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
    · split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
          at computed
        obtain ⟨_, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ inside rest

/-- From Electra, each queued partial withdrawal names a validator, never a builder. -/
theorem getPendingPartialWithdrawals_ne_builder {electra : .pectra ≤ fork}
    {start : WithdrawalIndex} {prior : Array Withdrawal} {result : WithdrawalsPart}
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The queued partial withdrawals after `prior` give `result`.
    (computed : getPendingPartialWithdrawals state electra start prior = .ok result)
    (index : BuilderIndex) :
    -- No withdrawal of `result` names the builder `index`.
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex ≠ convertBuilderIndexToValidatorIndex index := by
  intro withdrawal listed
  obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp listed)
  obtain ⟨pending, -, validator, -, -, same, validatorOk, -⟩ :=
    getPendingPartialWithdrawals_pays computed k inside
  refine ne_convertBuilderIndexToValidatorIndex_of_lt ?_ index
  rw [same]
  have := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
  omega

/-- Each withdrawal of the sweep of validators names a validator, never a builder. -/
theorem getValidatorsSweepWithdrawals_ne_builder {capella : .shapella ≤ fork}
    {start : WithdrawalIndex} {prior : Array Withdrawal} {result : WithdrawalsPart}
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The sweep of validators after `prior` gives `result`.
    (computed : getValidatorsSweepWithdrawals state capella start prior = .ok result)
    (index : BuilderIndex) :
    -- No withdrawal of `result` names the builder `index`.
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex ≠ convertBuilderIndexToValidatorIndex index := by
  unfold getValidatorsSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, loopOk⟩ := computed
  have registry := getValidatorsSweepWithdrawals_loop_registry _ _ _ _ _
    (fun _ absent => absurd absent (by simp)) loopOk
  exact fun withdrawal listed => ne_convertBuilderIndexToValidatorIndex_of_lt
    (by have := registry withdrawal listed; omega) index

/-- The balance of a builder left after some withdrawals is its balance less their total for it.
-/
theorem getBuilderBalanceAfterWithdrawals_ok {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {withdrawals : Array Withdrawal} {left : Gwei}
    (computed : getBuilderBalanceAfterWithdrawals state gloas index withdrawals = .ok left) :
    ∃ builder, getBuilder state gloas index = .ok builder ∧
      left.toNat = builder.balance.toNat -
        withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) := by
  unfold getBuilderBalanceAfterWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨withdrawn, folded, builder, found, rfl⟩ := computed
  rw [← Array.foldlM_toList] at folded
  have total := foldlM_withdrawnFrom _ _ _ folded
  refine ⟨builder, found, ?_⟩
  rw [Uint64.toNat_saturatingSub, total]
  simp [withdrawnFrom]

/-! ## The sweep of builders -/

/-- The sweep of builders pays nothing to a builder that has not started to exit. -/
private theorem getBuildersSweepWithdrawals_withdrawnFrom_zero
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    -- The sweep of builders, after the withdrawals `prior`, gives the withdrawals `swept`.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- The builder at `index` is `builder`.
    {builder : Builder} (found : getBuilder state gloas index = .ok builder)
    -- The builder has not started to exit.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    -- The current epoch is not the far future epoch.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH) :
    -- The withdrawals `swept` pay nothing under the withdrawal index of the builder.
    withdrawnFrom swept (convertBuilderIndexToValidatorIndex index) = 0 := by
  -- The sweep of builders pays only withdrawable builders, which have started to exit.
  --
  -- Such builders owe nothing.
  refine withdrawnFrom_eq_zero fun withdrawal member same => ?_
  obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  obtain ⟨other, paid, _, named, paidOk, -, ready, -⟩ :=
    getBuildersSweepWithdrawals_pays computed k inside
  have equal : other = index := (convertBuilderIndexToValidatorIndex_inj
    (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp paidOk)).1; omega)
    (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1; omega)).mp
    (named.symm.trans same)
  subst equal
  rw [found, Except.ok.injEq] at paidOk
  subst paidOk
  rw [far] at ready
  exact early (Uint64.eq_of_le_max ready)

/-- The sweep of builders keeps the total of a builder within its balance. -/
private theorem getBuildersSweepWithdrawals_withdrawnFrom_le
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    -- The sweep of builders, after the withdrawals `prior`, gives the withdrawals `swept`.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- The builder at `index` is `builder`.
    {builder : Builder} (found : getBuilder state gloas index = .ok builder)
    -- The withdrawals `prior` pay the builder at most its balance.
    (bounded : withdrawnFrom prior (convertBuilderIndexToValidatorIndex index) ≤
      builder.balance.toNat) :
    -- The withdrawals `prior`, then `swept`, pay the builder at most its balance.
    withdrawnFrom (prior ++ swept) (convertBuilderIndexToValidatorIndex index) ≤
      builder.balance.toNat := by
  have step : ∀ k, k ≤ swept.size → withdrawnFrom (prior ++ swept.extract 0 k)
      (convertBuilderIndexToValidatorIndex index) ≤ builder.balance.toNat := by
    intro k
    induction k with
    | zero => intro _; simpa using bounded
    | succ k ih =>
      intro le
      have inside : k < swept.size := by omega
      have before := ih (by omega)
      rw [Array.extract_succ_right (by omega) inside, Array.append_push, withdrawnFrom_push]
      split
      · rename_i same
        obtain ⟨other, paid, left, named, paidOk, leftOk, -, -, amount⟩ :=
          getBuildersSweepWithdrawals_pays computed k inside
        have equal : other = index := (convertBuilderIndexToValidatorIndex_inj
          (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp paidOk)).1; omega)
          (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1; omega)).mp
          (named.symm.trans same)
        subst equal
        obtain ⟨read, readOk, leftValue⟩ := getBuilderBalanceAfterWithdrawals_ok leftOk
        rw [found, Except.ok.injEq] at readOk
        subst readOk
        rw [amount, leftValue]
        omega
      · simpa using before
  simpa using step swept.size (Nat.le_refl _)

/-! ## What the expected withdrawals take from a builder -/

/-- From Gloas, what the expected withdrawals take from a builder of the registry. -/
private theorem getExpectedWithdrawals_builder
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The form inside a block holds at `state`.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The state expects the withdrawals `expected`.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected) {index : BuilderIndex}
    -- The builder index is a position of the registry of builders.
    (member : index.toNat < (state.builders gloas).data.size) :
    -- Some withdrawals `before` the sweep of builders, and those `swept` by it.
    ∃ (before swept : Array Withdrawal) (start next : WithdrawalIndex) (processed : Nat),
      -- The sweep of builders, after the withdrawals `before`, gives `swept`.
      getBuildersSweepWithdrawals state gloas start before =
        .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed } ∧
      -- The withdrawals `before` take from the builder what it owes in the read queued withdrawals.
      withdrawnFrom before (convertBuilderIndexToValidatorIndex index) =
        owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
          expected.processedBuilderWithdrawalsCount.toNat) ∧
      -- The expected withdrawals take from it what `before`, then `swept`, take.
      withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
        withdrawnFrom (before ++ swept) (convertBuilderIndexToValidatorIndex index) ∧
      (swept = #[] ∨ (state.builderPendingWithdrawals gloas).data.toList.length ≤
        expected.processedBuilderWithdrawalsCount.toNat) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨builders, partials, swept, sweep, _, index2, index3, _, builderCount, _, sweptCount, _,
    whole, counted, -, buildersOk, -, partialsOk, -, sweptOk, -, sweepOk⟩ :=
    getExpectedWithdrawals_parts expectedOk
  replace buildersOk := buildersOk gloas
  replace partialsOk := partialsOk electra
  replace sweptOk := sweptOk gloas
  have stops := getBuilderWithdrawals_stops buildersOk
  refine ⟨builders ++ partials, swept, index2, index3, sweptCount, sweptOk, ?_, ?_, ?_⟩
  · -- The queued builder withdrawals come first.
    --
    -- They pay what the builder owes in those that are read.
    unfold getBuilderWithdrawals at buildersOk
    simp only [bind_ok_iff, ensure_ok_iff] at buildersOk
    obtain ⟨_, _, _, _, loopOk⟩ := buildersOk
    obtain ⟨read, -, count, -, paid⟩ := getBuilderWithdrawals_loop_paid _ _ _ _ loopOk
    simp only at count paid
    subst count
    rw [counted]
    -- The queued partial withdrawals pay validators of the registry, never a builder.
    have none : withdrawnFrom partials (convertBuilderIndexToValidatorIndex index) = 0 :=
      withdrawnFrom_eq_zero (getPendingPartialWithdrawals_ne_builder validatorsFit partialsOk index)
    have empty : withdrawnFrom #[] (convertBuilderIndexToValidatorIndex index) = 0 := rfl
    rw [withdrawnFrom_append, none, paid, empty, Nat.zero_add, Nat.add_zero]
    simp only [Nat.zero_add]
    have small : index.toNat < 2 ^ 40 := by omega
    refine paidUnder_eq_owedBy fun pending listed => ?_
    exact holds.alias buildersFit small pending (List.mem_of_mem_take listed)
  · -- The sweep of validators pays validators of the registry, never a builder.
    have none : withdrawnFrom sweep (convertBuilderIndexToValidatorIndex index) = 0 :=
      withdrawnFrom_eq_zero (getValidatorsSweepWithdrawals_ne_builder validatorsFit sweepOk index)
    rw [whole, withdrawnFrom_append, none, Nat.add_zero]
  · -- The sweep of builders runs only once the queue is read.
    rcases stops with all | full
    · exact .inr (by rw [counted]; simp only at all; omega)
    · refine .inl (getBuildersSweepWithdrawals_of_full sweptOk ?_)
      simp only [Array.size_append] at full ⊢
      omega

/-! ## What the step keeps -/

/-- What a step keeps of the builders: all of each but its balance. -/
private def BuildersKept (gloas : .glamsterdam ≤ fork) (state after : BeaconState preset fork) :
    Prop :=
  (after.builders gloas).data.map (fun builder => { builder with balance := 0 }) =
    (state.builders gloas).data.map (fun builder => { builder with balance := 0 })

/-- A step that keeps the builders keeps what is kept of them. -/
private theorem BuildersKept.of_eq {gloas : .glamsterdam ≤ fork}
    (builders : after.builders = state.builders) : BuildersKept gloas state after := by
  rw [BuildersKept, builders]

/-- A withdrawal keeps all of each builder but its balance. -/
private theorem applyWithdrawal_kept (gloas : .glamsterdam ≤ fork) {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : BuildersKept gloas state after := by
  obtain ⟨run, ⟨named, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · have read := getBuilder_eq_ok_iff.mp (run.builderOk named)
    simp only [BuildersKept, BeaconState.putBuilder]
    grind
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    exact BuildersKept.of_eq rfl

/-- From Gloas, the expected withdrawals keep all of each builder but its balance. -/
private theorem applyExpectedWithdrawals_kept (gloas : .glamsterdam ≤ fork)
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    BuildersKept gloas state after := by
  obtain ⟨applied, appliedOk, -, builders⟩ := applyExpectedWithdrawals_balances computed
  unfold applyWithdrawals at appliedOk
  rw [← Array.foldlM_toList] at appliedOk
  exact (BuildersKept.of_eq builders).trans (foldlM_ok_rel (BuildersKept gloas) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ _ _ ok => applyWithdrawal_kept gloas ok) appliedOk)

/-- From Gloas, the withdrawals of a block keep each builder's debt covered. -/
theorem BuilderDebtSettled.processWithdrawals
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The form inside a block holds at `state`.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of validators holds at most 2^40 entries, a bound no transition step enforces.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries, which is assumed for the same reason.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The epoch is not the far future one, which holds when an epoch has two slots or more.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    -- The withdrawals take `state` to `after`.
    (computed : processWithdrawals state capella payload = .ok after) :
    -- The form inside a block holds at `after`.
    BuilderDebtSettled after gloas := by
  cases full : isParentBlockFull state gloas
  · rw [processWithdrawals_of_parentEmpty payload gloas full, Except.ok.injEq] at computed
    rw [← computed]
    exact holds
  -- From Gloas, after a full parent, a block pays the withdrawals that the state expects.
  obtain ⟨expected, expectedOk, appliedOk, -⟩ := processWithdrawals_recorded gloas full computed
  have kept := applyExpectedWithdrawals_kept gloas appliedOk
  have payments := processWithdrawals_payments gloas computed
  have queue := (applyExpectedWithdrawals_builderQueues gloas appliedOk).2
  have slot := (payloadInputs_processWithdrawals computed).slot
  -- The step drops from what each builder owes the queued withdrawals that it pays.
  have total : ∀ index, pendingBuilderTotal after gloas index +
      owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat) =
        pendingBuilderTotal state gloas index := by
    intro index
    have parts := owedBy_append (index := index)
      ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat)
      ((state.builderPendingWithdrawals gloas).data.toList.drop
        expected.processedBuilderWithdrawalsCount.toNat)
    rw [List.take_append_drop] at parts
    unfold pendingBuilderTotal
    rw [payments, queue]
    omega
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun position later => ?_⟩
  · have before := total index
    cases read : (state.builders gloas).data[index.toNat]? with
    | none =>
      -- A builder past the registry owes nothing.
      have covered := holds.covered index
      simp only [builderBalance, read] at covered
      omega
    | some builder =>
      have member : index.toNat < (state.builders gloas).data.size :=
        (Array.getElem?_eq_some_iff.mp read).1
      have lowered := processWithdrawals_builder gloas full computed expectedOk
        (index := index) (by omega)
      rw [read] at lowered
      have balance : builderBalance after gloas index = builder.balance.toNat -
          withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) := by
        unfold builderBalance
        cases readAfter : (after.builders gloas).data[index.toNat]? with
        | none => rw [readAfter] at lowered; cases lowered
        | some kept =>
          rw [readAfter, Option.map_some, Option.map_some, Option.some.injEq] at lowered
          exact lowered
      rw [balance]
      by_cases far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH
      · -- A builder that has not started to exit withdraws only what it owes.
        have found : getBuilder state gloas index = .ok builder := by simp [getBuilder, read]
        obtain ⟨prior, swept, _, _, _, sweptOk, owed, whole, -⟩ :=
          getExpectedWithdrawals_builder gloas holds validatorsFit buildersFit expectedOk member
        -- A builder that has not started to exit is then not yet withdrawable.
        have none := getBuildersSweepWithdrawals_withdrawnFrom_zero sweptOk buildersFit found far
          early
        rw [whole, withdrawnFrom_append, none, owed]
        have covered := holds.covered index
        simp only [builderBalance, read] at covered
        omega
      · -- A builder that has started to exit owes no pending payment.
        -- The sweep pays it only once the payload has read the whole queue.
        have clear := (holds.exitedClear index builder read far).2
        obtain ⟨prior, swept, _, _, _, -, owed, whole, drained⟩ :=
          getExpectedWithdrawals_builder gloas holds validatorsFit buildersFit expectedOk member
        have afterTotal : pendingBuilderTotal after gloas index =
            owedBy index ((state.builderPendingWithdrawals gloas).data.toList.drop
              expected.processedBuilderWithdrawalsCount.toNat) +
              pendingPaymentsOwed state gloas index := by
          unfold pendingBuilderTotal pendingPaymentsOwed
          rw [payments, queue]
        rcases drained with rfl | all
        · -- With no sweep, the step pays only queued withdrawals.
          rw [whole, Array.append_empty, owed]
          have covered := holds.covered index
          simp only [builderBalance, read] at covered
          omega
        · -- The whole queue is paid, so the builder owes nothing after the step.
          rw [afterTotal, List.drop_eq_nil_of_le all, clear]
          simp [owedBy]
  · -- The exit epoch of each builder is kept.
    have epoch := congrArg (fun builders => (builders[index.toNat]?).map (·.withdrawableEpoch)) kept
    simp only [Array.getElem?_map, Option.map_map, Function.comp_def, found] at epoch
    cases read : (state.builders gloas).data[index.toNat]? with
    | none => rw [read] at epoch; cases epoch
    | some old =>
      rw [read, Option.map_some, Option.map_some, Option.some.injEq] at epoch
      refine (holds.exitedClear index old read (epoch ▸ exited)).mono
        (by have := total index; omega) (Nat.le_of_eq ?_)
      unfold pendingPaymentsOwed
      rw [payments]
  · rw [slot] at later
    simpa only [paymentAt, payments] using holds.laterEmpty position later

/-- From Gloas, the withdrawals of a block keep all of each builder but its balance. -/
theorem processWithdrawals_builders_balanceOnly {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    (after.builders gloas).data.map (fun builder => { builder with balance := 0 }) =
      (state.builders gloas).data.map (fun builder => { builder with balance := 0 }) :=
  processWithdrawals_of (BuildersKept gloas) rfl
    (fun _ applied => applyExpectedWithdrawals_kept gloas applied) computed

/-- From Gloas, the withdrawals of a block change each builder only in its balance. -/
theorem getBuilder_processWithdrawals {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) {index : BuilderIndex}
    {builder : Builder} (found : getBuilder state gloas index = .ok builder) :
    ∃ current, getBuilder after gloas index = .ok current ∧
      { current with balance := 0 } = { builder with balance := 0 } := by
  have kept := congrArg (·[index.toNat]?)
    (processWithdrawals_builders_balanceOnly (gloas := gloas) computed)
  simp only [Array.getElem?_map, getBuilder_eq_ok_iff.mp found, Option.map_some] at kept
  obtain ⟨current, read, same⟩ := Option.map_eq_some_iff.mp kept
  exact ⟨current, getBuilder_eq_ok_iff.mpr read, same⟩

/-- From Gloas, the withdrawals of a block keep the number of builders. -/
theorem processWithdrawals_builders_size {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    (after.builders gloas).data.size = (state.builders gloas).data.size := by
  simpa using
    congrArg Array.size (processWithdrawals_builders_balanceOnly (gloas := gloas) computed)

/-- From Gloas, the withdrawals of a block keep the key of each builder. -/
theorem processWithdrawals_builderKeys {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) (i : Nat) :
    ((after.builders gloas).data[i]?).map (·.pubkey) =
      ((state.builders gloas).data[i]?).map (·.pubkey) := by
  simpa [Function.comp_def] using congrArg (fun builders => (builders[i]?).map (·.pubkey))
    (processWithdrawals_builders_balanceOnly (gloas := gloas) computed)

/-- From Gloas, the expected withdrawals take from each registered builder at most its balance. -/
theorem BuilderDebtSettled.withdrawnFrom_le
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The debt of each builder is covered, in the form inside a block.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The state expects the withdrawals `expected`.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected) {index : BuilderIndex}
    -- The builder index is a position of the registry of builders.
    (member : index.toNat < (state.builders gloas).data.size) :
    -- The expected withdrawals take from the builder at most its balance.
    withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) ≤
      builderBalance state gloas index := by
  obtain ⟨builder, read⟩ : ∃ builder, (state.builders gloas).data[index.toNat]? = some builder :=
    ⟨_, Array.getElem?_eq_getElem member⟩
  have found : getBuilder state gloas index = .ok builder := by simp [getBuilder, read]
  have balance : builderBalance state gloas index = builder.balance.toNat := by
    simp [builderBalance, read]
  obtain ⟨before, swept, _, _, _, sweptOk, prior, total, -⟩ :=
    getExpectedWithdrawals_builder gloas holds validatorsFit buildersFit expectedOk member
  rw [total, balance]
  refine getBuildersSweepWithdrawals_withdrawnFrom_le sweptOk buildersFit found ?_
  -- Before the sweep, the builder withdraws part of what it owes.
  have covered := holds.covered index
  unfold pendingBuilderTotal at covered
  have parts := owedBy_append (index := index)
    ((state.builderPendingWithdrawals gloas).data.toList.take
      expected.processedBuilderWithdrawalsCount.toNat)
    ((state.builderPendingWithdrawals gloas).data.toList.drop
      expected.processedBuilderWithdrawalsCount.toNat)
  rw [List.take_append_drop] at parts
  omega

/-- From Gloas, after a full parent, the withdrawals lower a builder's balance by what they take. -/
theorem BuilderDebtSettled.processWithdrawals_builderBalance
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    {expected : ExpectedWithdrawals}
    -- The debt of each builder is covered, in the form inside a block.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The parent block has its payload.
    (full : isParentBlockFull state gloas = true)
    -- The state expects the withdrawals `expected`.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    -- The withdrawals take `state` to `after`.
    (computed : Consensus.processWithdrawals state capella payload = .ok after)
    -- The builder index is a position of the registry of builders.
    {index : BuilderIndex} (member : index.toNat < (state.builders gloas).data.size) :
    -- The balance after, plus what the withdrawals take, is the balance before.
    builderBalance after gloas index +
        withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
      builderBalance state gloas index := by
  have bounded := holds.withdrawnFrom_le validatorsFit buildersFit expectedOk member
  have lowered := processWithdrawals_builder gloas full computed expectedOk
    (index := index) (by omega)
  rw [Array.getElem?_eq_getElem member, Option.map_some] at lowered
  have balance : builderBalance state gloas index =
      ((state.builders gloas).data[index.toNat]'member).balance.toNat := by
    simp [builderBalance, Array.getElem?_eq_getElem member]
  rw [balance] at bounded ⊢
  unfold builderBalance
  cases readAfter : (after.builders gloas).data[index.toNat]? with
  | none => rw [readAfter] at lowered; cases lowered
  | some kept =>
    rw [readAfter, Option.map_some, Option.some.injEq] at lowered
    dsimp only
    omega

/-- From Gloas, the withdrawals take from a builder that has not started to exit only its queue.

What they take is exactly what it owes in the queued withdrawals that they read. -/
theorem BuilderDebtSettled.processWithdrawals_builderBalance_of_notExiting
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The withdrawals read the payload `payload`, which they ignore from Gloas.
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The debt of each builder is covered, in the form inside a block.
    (holds : BuilderDebtSettled state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The epoch is not the far future one, which holds when an epoch has two slots or more.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    -- The withdrawals take `state` to `after`.
    (computed : Consensus.processWithdrawals state capella payload = .ok after)
    -- The builder at `index` is `builder`.
    {index : BuilderIndex} {builder : Builder} (found : getBuilder state gloas index = .ok builder)
    -- The builder has not started to exit.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- The withdrawals read the first `read` queued withdrawals and drop them from the queue.
    ∃ read, (after.builderPendingWithdrawals gloas).data.toList =
        (state.builderPendingWithdrawals gloas).data.toList.drop read ∧
      -- The balance after, plus what the builder owes in those, is the balance before.
      builderBalance after gloas index +
          owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take read) =
        builderBalance state gloas index := by
  cases full : isParentBlockFull state gloas
  · rw [processWithdrawals_of_parentEmpty payload gloas full, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, by simp, by simp [owedBy]⟩
  obtain ⟨expected, expectedOk, appliedOk, -⟩ := processWithdrawals_recorded gloas full computed
  have member := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1
  have paid := holds.processWithdrawals_builderBalance validatorsFit buildersFit full expectedOk
    computed member
  obtain ⟨before, swept, _, _, _, sweptOk, owed, whole, -⟩ :=
    getExpectedWithdrawals_builder gloas holds validatorsFit buildersFit expectedOk member
  -- The sweep of builders pays only builders that have started to exit.
  rw [whole, withdrawnFrom_append, owed,
    getBuildersSweepWithdrawals_withdrawnFrom_zero sweptOk buildersFit found far early,
    Nat.add_zero] at paid
  exact ⟨_, (applyExpectedWithdrawals_builderQueues gloas appliedOk).2, paid⟩

end EthLib.Consensus
