module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock

/-!
# Proofs: from Gloas, the withdrawals of a block pass

From Gloas the withdrawal step of a block runs on the state after the parent payload and the header.

Its checked arithmetic, index reads and loops all pass under conditions on the state.

* The registry is not empty, each registry has at most 2^40 entries, and the balances match it.
* Each sweep starts inside its registry, and each queued withdrawal names an entry of its registry.
* What the queue owes each builder is within its balance.
* The next withdrawal index leaves room for one payload of withdrawals.
* The queue of partial withdrawals has fewer than 2^64 entries.

Before a block, the invariant of the transition gives four of them and the builder debt one.

The registry is not empty, since it holds the proposer of the block.

The sizes of the registries and of the queue of partial withdrawals are assumptions.

So are the room of the withdrawal index and a positive amount for each queued builder withdrawal.

The step does work only after a full parent, so the conditions are needed only then.

From them the assumption of the honest block on its withdrawals follows.

[EIP-7732] adds the withdrawals of builders.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset fork}

/-- The bounds of a preset that the withdrawals need.

A payload has room for one withdrawal.

A sweep from an index below 2^40 stays below 2^64. -/
structure Preset.WithdrawalsFit (preset : Preset) : Prop where
  payloadRoom : 0 < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat
  sweepFits : 2 ^ 40 + preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat < 2 ^ 64

/-- The mainnet preset meets the bounds of the withdrawals. -/
theorem Preset.mainnet_withdrawalsFit : Preset.mainnet.WithdrawalsFit :=
  ⟨by decide, by decide⟩

/-- The minimal preset meets the bounds of the withdrawals. -/
theorem Preset.minimal_withdrawalsFit : Preset.minimal.WithdrawalsFit :=
  ⟨by decide, by decide⟩

/-- From Gloas: the conditions on a state under which its withdrawal step passes. -/
structure WithdrawalsPass (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop where
  -- The registry is not empty, so the next sweep has a start.
  nonempty : 0 < state.validators.data.size
  -- Each registry has at most 2^40 entries, so that a withdrawal index names one entry.
  --
  -- The flag `2^40`: Gloas beacon chain specification, §Constants, Index flags.
  validatorsFit : state.validators.data.size ≤ 2 ^ 40
  buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40
  balancesMatch : BalancesMatch state
  sweepStartInside : SweepStartInside state
  builderSweepStartInside : BuilderSweepStartInside state
  partialWithdrawalsInside : PartialWithdrawalsInside state
  queuedInside : BuilderWithdrawalsInside state gloas
  -- What the queue owes each builder is within its balance.
  queuedCovered : ∀ index,
    owedBy index (state.builderPendingWithdrawals gloas).data.toList ≤
      builderBalance state gloas index
  -- The indices of one payload of withdrawals fit 64 bits.
  indexRoom : (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat +
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64
  -- The queue of partial withdrawals has fewer than 2^64 entries, since each read one is counted.
  --
  -- From Gloas its type has no limit.
  partialsFit :
    (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 64

/-! ## Each step of the withdrawals passes -/

/-- The balance of a builder left after withdrawals below 2^64 is its balance less their total. -/
private theorem getBuilderBalanceAfterWithdrawals_exists {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {withdrawals : Array Withdrawal} {builder : Builder}
    (found : getBuilder state gloas index = .ok builder)
    (fits : withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) < 2 ^ 64) :
    ∃ left, getBuilderBalanceAfterWithdrawals state gloas index withdrawals = .ok left ∧
      left.toNat = builder.balance.toNat -
        withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) := by
  obtain ⟨total, folded⟩ := foldlM_withdrawnFrom_ok
    (index := convertBuilderIndexToValidatorIndex index) withdrawals.toList 0
    (by simp only [Array.toArray_toList, UInt64.toNat_zero]; omega)
  have value := foldlM_withdrawnFrom _ _ _ folded
  simp only [Array.toArray_toList, UInt64.toNat_zero, Nat.zero_add] at value
  refine ⟨_, ?_, (Uint64.toNat_saturatingSub builder.balance total).trans (by rw [value])⟩
  unfold getBuilderBalanceAfterWithdrawals
  dsimp only
  rw [← Array.foldlM_toList, folded, ok_bind, found, ok_bind]
  rfl

/-- Withdrawals that take from each validator at most its balance. -/
private def ValidatorsCovered (state : BeaconState preset fork) (withdrawals : Array Withdrawal) :
    Prop :=
  ∀ (index : ValidatorIndex) (balance : Gwei), state.balances.data[index.toNat]? = some balance →
    withdrawnFrom withdrawals index ≤ balance.toNat

/-- The loop of the queued builder withdrawals passes while the indices have room. -/
private theorem getBuilderWithdrawals_loop_ok {prior : Array Withdrawal} {limit : UInt64} :
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat),
    next.toNat + limit.toNat < 2 ^ 64 + prior.size + withdrawals.size →
    ∃ result, getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result
  | [], _, _, _, _ => ⟨_, rfl⟩
  | pending :: rest, withdrawals, next, processed, room => by
    simp only [getBuilderWithdrawals.loop]
    split
    · exact ⟨_, rfl⟩
    rw [liftAccessor_ok.mpr (appendWithdrawal_eq (by omega)), ok_bind]
    exact getBuilderWithdrawals_loop_ok rest _ _ _ (by simp; omega)

/-- The loop of the queued partial withdrawals passes while the balances cover the withdrawals. -/
private theorem getPendingPartialWithdrawals_loop_ok
    -- The prior withdrawals, the epoch and the limit of the loop.
    {prior : Array Withdrawal} {epoch : Epoch}
    {limit : Nat}
    -- The registry and the balances have one entry for each validator.
    (balancesMatch : BalancesMatch state) :
    -- The rest of the queue, the withdrawals so far, the next withdrawal index and the count.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat),
    -- Each entry of the rest names a validator of the registry.
    (∀ pending ∈ queue, pending.validatorIndex.toNat < state.validators.data.size) →
    -- The withdrawal indices left up to the limit stay below `2^64`.
    next.toNat + limit < 2 ^ 64 + prior.size + withdrawals.size →
    -- The withdrawals so far take from each validator at most its balance.
    ValidatorsCovered state (prior ++ withdrawals) →
    -- The loop succeeds.
    ∃ result, getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next
      processed = .ok result
  | [], _, _, _, _, _, _ => ⟨_, rfl⟩
  | pending :: rest, withdrawals, next, processed, inside, room, covered => by
    simp only [getPendingPartialWithdrawals.loop]
    split
    · exact ⟨_, rfl⟩
    rename_i stop
    have below : ¬ limit ≤ prior.size + withdrawals.size := fun h => stop (.inr h)
    have here := inside pending List.mem_cons_self
    have later := fun other member => inside other (List.mem_cons_of_mem pending member)
    have validatorOk := getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem here)
    have found := Array.getElem?_eq_getElem (balancesMatch ▸ here)
    obtain ⟨left, leftOk⟩ := getBalanceAfterWithdrawals_exists found (covered _ _ found)
    rw [liftAccessor_ok.mpr validatorOk, ok_bind, liftAccessor_ok.mpr leftOk, ok_bind]
    split
    · rename_i eligible
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
        at eligible
      have appended := appendWithdrawal_eq (withdrawals := withdrawals) (next := next) (index :=
        pending.validatorIndex) (address := credentialAddress
          state.validators.data[pending.validatorIndex.toNat].withdrawalCredentials)
        (amount := min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount) (by omega)
      rw [liftAccessor_ok.mpr appended, ok_bind]
      exact getPendingPartialWithdrawals_loop_ok balancesMatch rest _ _ _ later (by simp; omega)
        fun index balance read => appendWithdrawal_withdrawnFrom read (covered index balance read)
          leftOk (toNat_min_sub_le_self eligible.2) appended
    · exact getPendingPartialWithdrawals_loop_ok balancesMatch rest _ _ _ later room covered

/-- Withdrawals that take from each builder at most its balance. -/
private def BuildersCovered (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (withdrawals : Array Withdrawal) : Prop :=
  ∀ (index : BuilderIndex) (builder : Builder),
    (state.builders gloas).data[index.toNat]? = some builder →
    withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) ≤ builder.balance.toNat

/-- An index taken modulo a registry of at most 2^40 entries is inside it. -/
private theorem toNat_mod_toUInt64 {n count : Nat} (positive : 0 < count)
    (fits : count ≤ 2 ^ 40) : (n % count).toUInt64.toNat < count := by
  have := Nat.mod_lt n positive
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]
  exact this

/-- The next index after one below the last passes, as an accessor step. -/
private theorem addChecked_one_ok' {index : UInt64} (room : index.toNat + 1 < 2 ^ 64) :
    liftArith (Uint64.addChecked index 1) = .ok (index + 1) := by
  rw [Uint64.addChecked_of_lt (by simpa using room)]
  rfl

/-- A withdrawal of at most what a builder has left keeps each builder covered. -/
private theorem BuildersCovered.push
    -- From Gloas, some withdrawals, a builder index and a builder.
    {gloas : .glamsterdam ≤ fork}
    {withdrawals : Array Withdrawal} {index : BuilderIndex} {builder : Builder}
    -- The registry of builders has at most `2^40` entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The withdrawals take from each builder at most its balance.
    (covered : BuildersCovered state gloas withdrawals)
    -- The registry holds `builder` at `index`.
    (found : (state.builders gloas).data[index.toNat]? = some builder)
    -- A withdrawal index, an address and an amount.
    {next : WithdrawalIndex}
    {address : ExecutionAddress} {amount : Gwei}
    -- The amount is at most the balance of the builder less what the withdrawals take from it.
    (small : amount.toNat ≤
      builder.balance.toNat - withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index))
    -- With a withdrawal of the amount to that builder appended, each builder stays covered.
    : BuildersCovered state gloas
      (withdrawals.push
        { index := next
          validatorIndex := convertBuilderIndexToValidatorIndex index
          address
          amount }) := by
  intro other otherBuilder otherFound
  rw [withdrawnFrom_push]
  have before := covered other otherBuilder otherFound
  have one := (Array.getElem?_eq_some_iff.mp found).1
  have two := (Array.getElem?_eq_some_iff.mp otherFound).1
  split
  · rename_i same
    obtain rfl : index = other :=
      (convertBuilderIndexToValidatorIndex_inj (by omega) (by omega)).mp same
    rw [found, Option.some.injEq] at otherFound
    subst otherFound
    have := covered index builder found
    dsimp only
    omega
  · omega

/-- The loop of the sweep of builders passes while the balances cover the withdrawals. -/
private theorem getBuildersSweepWithdrawals_loop_ok
    -- From Gloas, the prior withdrawals, the epoch and the limit of the loop.
    {gloas : .glamsterdam ≤ fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : UInt64}
    -- The registry of builders has at most `2^40` entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) :
    -- The visits left, the withdrawals so far, the next withdrawal index, the builder, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat),
    -- No visit is left, or the current builder is inside the registry.
    (visits = 0 ∨ index.toNat < (state.builders gloas).data.size) →
    -- The withdrawal indices left up to the limit stay below `2^64`.
    next.toNat + limit.toNat < 2 ^ 64 + prior.size + withdrawals.size →
    -- The withdrawals so far take from each builder at most its balance.
    BuildersCovered state gloas (prior ++ withdrawals) →
    -- The loop succeeds.
    ∃ result, getBuildersSweepWithdrawals.loop state gloas prior epoch
      (state.builders gloas).data.size limit visits withdrawals next index processed = .ok result
  | 0, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | visits + 1, withdrawals, next, index, processed, inside, room, covered => by
    have inside := inside.resolve_left (Nat.succ_ne_zero _)
    simp only [getBuildersSweepWithdrawals.loop]
    split
    · exact ⟨_, rfl⟩
    obtain ⟨builder, found⟩ : ∃ builder, (state.builders gloas).data[index.toNat]? = some builder :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    have builderOk := getBuilder_eq_ok_iff.mpr found
    obtain ⟨left, leftOk, leftValue⟩ := getBuilderBalanceAfterWithdrawals_exists builderOk
      (Nat.lt_of_le_of_lt (covered _ _ found) (UInt64.toNat_lt _))
    rw [liftAccessor_ok.mpr builderOk, ok_bind, liftAccessor_ok.mpr leftOk, ok_bind]
    have wrapped := toNat_mod_toUInt64 (n := (index + 1).toNat) (by omega) buildersFit
    by_cases paid : builder.withdrawableEpoch ≤ epoch ∧ 0 < left
    · rw [ite_eq_left paid]
      have appended := appendWithdrawal_eq (withdrawals := withdrawals) (next := next)
        (index := convertBuilderIndexToValidatorIndex index) (address := builder.executionAddress)
        (amount := left) (by omega)
      rw [liftAccessor_ok.mpr appended, ok_bind,
        liftAccessor_liftArith_addChecked_one_ok (by omega), ok_bind]
      refine getBuildersSweepWithdrawals_loop_ok buildersFit visits _ _ _ _ (.inr wrapped)
        (by simp; omega) ?_
      rw [Array.append_push]
      exact covered.push buildersFit found (Nat.le_of_eq leftValue)
    · rw [ite_eq_right paid]
      simp only [pure, Except.pure]
      rw [ok_bind, liftAccessor_liftArith_addChecked_one_ok (by omega), ok_bind]
      exact getBuildersSweepWithdrawals_loop_ok buildersFit visits _ _ _ _ (.inr wrapped) room
        covered

/-- An appended withdrawal inside a registry keeps each withdrawal inside it. -/
private theorem push_inside {withdrawals : Array Withdrawal} {count : Nat} {withdrawal : Withdrawal}
    (named : ∀ other ∈ withdrawals.toList, other.validatorIndex.toNat < count)
    (here : withdrawal.validatorIndex.toNat < count) :
    ∀ other ∈ (withdrawals.push withdrawal).toList, other.validatorIndex.toNat < count := by
  intro other member
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact named other member
  · exact here

/-- The loop of the sweep of validators passes while the balances cover the withdrawals. -/
private theorem getValidatorsSweepWithdrawals_loop_ok
    -- The prior withdrawals, the epoch and the limit of the loop.
    {prior : Array Withdrawal} {epoch : Epoch}
    {limit : Nat}
    -- The registry and the balances have one entry for each validator.
    (balancesMatch : BalancesMatch state)
    -- The registry has at most `2^40` entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40) :
    -- The visits left, the withdrawals so far, the next withdrawal index, the validator, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat),
    -- No visit is left, or the current validator is inside the registry.
    (visits = 0 ∨ index.toNat < state.validators.data.size) →
    -- The withdrawal indices left up to the limit stay below `2^64`.
    next.toNat + limit < 2 ^ 64 + prior.size + withdrawals.size →
    -- The withdrawals so far take from each validator at most its balance.
    ValidatorsCovered state (prior ++ withdrawals) →
    -- Each withdrawal of the loop so far names a validator of the registry.
    (∀ other ∈ withdrawals.toList, other.validatorIndex.toNat < state.validators.data.size) →
    -- The loop succeeds.
    ∃ result, getValidatorsSweepWithdrawals.loop state prior epoch state.validators.data.size
      limit visits withdrawals next index processed = .ok result ∧
      -- Each withdrawal of the result names a validator of the registry.
      ∀ other ∈ result.withdrawals.toList, other.validatorIndex.toNat < state.validators.data.size
  | 0, _, _, _, _, _, _, _, named => ⟨_, rfl, named⟩
  | visits + 1, withdrawals, next, index, processed, inside, room, covered, named => by
    have inside := inside.resolve_left (Nat.succ_ne_zero _)
    simp only [getValidatorsSweepWithdrawals.loop]
    split
    · exact ⟨_, rfl, named⟩
    obtain ⟨validator, read⟩ : ∃ validator, state.validators.data[index.toNat]? = some validator :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    have validatorOk := getValidator_eq_ok_iff.mpr read
    have found := Array.getElem?_eq_getElem (balancesMatch ▸ inside)
    obtain ⟨left, leftOk⟩ := getBalanceAfterWithdrawals_exists found (covered _ _ found)
    rw [liftAccessor_ok.mpr validatorOk, ok_bind, liftAccessor_ok.mpr leftOk, ok_bind]
    have wrapped := toNat_mod_toUInt64 (n := (index + 1).toNat) (by omega) validatorsFit
    by_cases full : isFullyWithdrawableValidator fork validator left epoch = true
    · rw [ite_eq_left full]
      have appended := appendWithdrawal_eq (withdrawals := withdrawals) (next := next)
        (index := index) (address := credentialAddress validator.withdrawalCredentials)
        (amount := left) (by omega)
      rw [liftAccessor_ok.mpr appended, ok_bind,
        liftAccessor_liftArith_addChecked_one_ok (by omega), ok_bind]
      exact getValidatorsSweepWithdrawals_loop_ok balancesMatch validatorsFit visits _ _ _ _
        (.inr wrapped) (by simp; omega) (fun other balance otherFound =>
          appendWithdrawal_withdrawnFrom otherFound (covered other balance otherFound) leftOk
            (Nat.le_refl _) appended) (push_inside named inside)
    rw [ite_eq_right full]
    by_cases excess : isPartiallyWithdrawableValidator preset fork validator left = true
    · rw [ite_eq_left excess]
      simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at excess
      have appended := appendWithdrawal_eq (withdrawals := withdrawals) (next := next)
        (index := index) (address := credentialAddress validator.withdrawalCredentials)
        (amount := left - maxEffectiveBalanceAtFork preset fork validator) (by omega)
      rw [liftAccessor_ok.mpr appended, ok_bind,
        liftAccessor_liftArith_addChecked_one_ok (by omega), ok_bind]
      exact getValidatorsSweepWithdrawals_loop_ok balancesMatch validatorsFit visits _ _ _ _
        (.inr wrapped) (by simp; omega) (fun other balance otherFound =>
          appendWithdrawal_withdrawnFrom otherFound (covered other balance otherFound) leftOk
            (toNat_sub_le_self (UInt64.le_of_lt excess.2)) appended) (push_inside named inside)
    rw [ite_eq_right excess]
    simp only [pure, Except.pure]
    rw [ok_bind, liftAccessor_liftArith_addChecked_one_ok (by omega), ok_bind]
    exact getValidatorsSweepWithdrawals_loop_ok balancesMatch validatorsFit visits _ _ _ _
      (.inr wrapped) room covered named

/-- A check that holds passes. -/
private theorem ensure_of {ε : Type} {condition : Prop} [Decidable condition] {error : ε}
    (holds : condition) : ensure condition error = .ok () := by
  simp [ensure, holds]

/-- With room for one withdrawal, the limit of the prior withdrawals is one less than the most. -/
private theorem subChecked_one_ok (payloadRoom : 0 < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) :
    liftAccessor (liftArith (Uint64.subChecked preset.MAX_WITHDRAWALS_PER_PAYLOAD 1)) =
      .ok (preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1) := by
  have le : (1 : UInt64) ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD :=
    UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega)
  simp only [liftAccessor, liftArith, Uint64.subChecked, le, ↓reduceIte, Except.mapError]

/-- The queued builder withdrawals pass when the indices have room for one payload.

They then leave a place in the payload, and their indices count up from the start. -/
private theorem getBuilderWithdrawals_ok {gloas : .glamsterdam ≤ fork}
    (payloadRoom : 0 < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) {start : WithdrawalIndex}
    (room : start.toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64) :
    ∃ result, getBuilderWithdrawals state gloas start #[] = .ok result ∧
      LoopRun (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) #[] start.toNat result.withdrawals
        result.withdrawalIndex := by
  have limit := room_of_subChecked (subChecked_one_ok payloadRoom)
  unfold getBuilderWithdrawals
  rw [subChecked_one_ok payloadRoom, ok_bind, ensure_of (by simp), ok_bind]
  obtain ⟨result, loopOk⟩ := getBuilderWithdrawals_loop_ok (prior := #[])
    (limit := preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    (state.builderPendingWithdrawals gloas).data.toList #[] start 0 (by simp; omega)
  refine ⟨result, loopOk, ?_⟩
  have run := getBuilderWithdrawals_loop_run _ _ _ _ (loopRun_start (by simp)) loopOk
  rwa [show (preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1).toNat =
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 by omega] at run

/-- The queued partial withdrawals pass after prior withdrawals within the balances. -/
private theorem getPendingPartialWithdrawals_ok
    -- From Electra.
    {electra : .pectra ≤ fork}
    -- A payload has room for at least one withdrawal.
    (payloadRoom : 0 < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The registry and the balances have one entry for each validator.
    (balancesMatch : BalancesMatch state)
    -- Each queued partial withdrawal names a validator of the registry.
    (partialsInside : PartialWithdrawalsInside state)
    -- A first withdrawal index and the prior withdrawals.
    {start : WithdrawalIndex} {prior : Array Withdrawal}
    -- The prior withdrawals leave a place in the payload.
    (within : prior.size < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The withdrawal indices left up to the limit, one below the payload size, stay below `2^64`.
    (room : start.toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64 + prior.size + 1)
    -- The prior withdrawals take from each validator at most its balance.
    (covered : ValidatorsCovered state prior) :
    -- The queued partial withdrawals succeed with `result`.
    ∃ result, getPendingPartialWithdrawals state electra start prior = .ok result ∧
      -- They leave a place in the payload and count up from the start.
      LoopRun (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) prior start.toNat result.withdrawals
        result.withdrawalIndex ∧
      -- With them, the withdrawals stay within the balances.
      ValidatorsCovered state (prior ++ result.withdrawals) := by
  have limit := room_of_subChecked (subChecked_one_ok payloadRoom)
  unfold getPendingPartialWithdrawals
  rw [subChecked_one_ok payloadRoom, ok_bind]
  dsimp only
  rw [ensure_of (by omega), ok_bind]
  obtain ⟨result, loopOk⟩ := getPendingPartialWithdrawals_loop_ok (prior := prior)
    (epoch := getCurrentEpoch state) (limit := min
      (prior.size + preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat)
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1).toNat) balancesMatch _ #[] start 0
    (fun pending member => partialsInside electra pending (Array.mem_toList_iff.mp member))
    (by simp; omega) (by simpa using covered)
  refine ⟨result, loopOk, ?_, fun index balance found =>
    getPendingPartialWithdrawals_loop_withdrawnFrom found _ _ _ _
      (by simpa using covered index balance found) loopOk⟩
  exact (getPendingPartialWithdrawals_loop_run _ _ _ _ (loopRun_start (by omega)) loopOk).weaken
    (by omega)

/-- The sweep of builders passes after prior withdrawals within the balances of builders. -/
private theorem getBuildersSweepWithdrawals_ok
    -- From Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- A payload has room for at least one withdrawal.
    (payloadRoom : 0 < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The registry of builders has at most `2^40` entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The next sweep of builders starts at a builder of the registry, or at zero.
    (builderSweepStartInside : BuilderSweepStartInside state)
    -- A first withdrawal index and the prior withdrawals.
    {start : WithdrawalIndex}
    {prior : Array Withdrawal}
    -- The prior withdrawals leave a place in the payload.
    (within : prior.size < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The withdrawal indices left up to the limit, one below the payload size, stay below `2^64`.
    (room : start.toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64 + prior.size + 1)
    -- The prior withdrawals take from each builder at most its balance.
    (covered : BuildersCovered state gloas prior) :
    -- The sweep of builders succeeds with `result`.
    ∃ result, getBuildersSweepWithdrawals state gloas start prior = .ok result ∧
      -- It leaves a place in the payload, and its indices count up from the start.
      LoopRun (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) prior start.toNat result.withdrawals
        result.withdrawalIndex := by
  have limit := room_of_subChecked (subChecked_one_ok payloadRoom)
  unfold getBuildersSweepWithdrawals
  dsimp only
  rw [subChecked_one_ok payloadRoom, ok_bind, ensure_of (by omega), ok_bind]
  -- An empty registry of builders gives no visit, and any other has the start inside.
  have first : min (state.builders gloas).data.size
      preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat = 0 ∨
      (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size := by
    by_cases empty : (state.builders gloas).data.size = 0
    · left
      simp [empty]
    · exact .inr (builderSweepStartInside.lt gloas (Nat.pos_of_ne_zero empty))
  obtain ⟨result, loopOk⟩ := getBuildersSweepWithdrawals_loop_ok (prior := prior)
    (epoch := getCurrentEpoch state) (limit := preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    buildersFit _ #[] start _ 0 first (by simp; omega) (by simpa using covered)
  refine ⟨result, loopOk, ?_⟩
  have run := getBuildersSweepWithdrawals_loop_run _ _ _ _ _ (loopRun_start (by omega)) loopOk
  rwa [show (preset.MAX_WITHDRAWALS_PER_PAYLOAD - 1).toNat =
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 by omega] at run

/-- The sweep of validators passes after prior withdrawals within the balances. -/
private theorem getValidatorsSweepWithdrawals_ok
    -- From Capella.
    {capella : .shapella ≤ fork}
    -- The registry is not empty.
    (nonempty : 0 < state.validators.data.size)
    -- The registry has at most `2^40` entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry and the balances have one entry for each validator.
    (balancesMatch : BalancesMatch state)
    -- The next sweep starts at a validator of the registry, or at zero.
    (sweepStartInside : SweepStartInside state)
    -- A first withdrawal index and the prior withdrawals.
    {start : WithdrawalIndex}
    {prior : Array Withdrawal}
    -- The prior withdrawals leave a place in the payload.
    (within : prior.size < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- The withdrawal indices left up to the payload size stay below `2^64`.
    (room : start.toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64 + prior.size)
    -- The prior withdrawals take from each validator at most its balance.
    (covered : ValidatorsCovered state prior) :
    -- The sweep succeeds with `result`.
    ∃ result, getValidatorsSweepWithdrawals state capella start prior = .ok result ∧
      -- Its withdrawals fit the payload and count up from the start.
      LoopRun preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat prior start.toNat result.withdrawals
        result.withdrawalIndex ∧
      -- Each of them names a validator of the registry.
      ∀ other ∈ result.withdrawals.toList,
        other.validatorIndex.toNat < state.validators.data.size := by
  unfold getValidatorsSweepWithdrawals
  dsimp only
  rw [ensure_of within, ok_bind]
  obtain ⟨result, loopOk, named⟩ := getValidatorsSweepWithdrawals_loop_ok (prior := prior)
    (epoch := getCurrentEpoch state) (limit := preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    balancesMatch validatorsFit _ #[] start _ 0 (.inr (sweepStartInside.lt capella nonempty))
    (by simp; omega) (by simpa using covered) (by simp)
  exact ⟨result, loopOk,
    getValidatorsSweepWithdrawals_loop_run _ _ _ _ _ (loopRun_start (by omega)) loopOk, named⟩

/-- The loop of the queued builder withdrawals takes from a builder at most what the queue owes. -/
private theorem getBuilderWithdrawals_loop_owed
    -- The prior withdrawals and the limit of the loop.
    {prior : Array Withdrawal} {limit : UInt64}
    -- The builder has an index below `2^40`.
    {index : BuilderIndex} (small : index.toNat < 2 ^ 40) :
    -- The rest of the queue, the withdrawals so far, the next withdrawal index and the count.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- Each entry of the rest names a builder index below `2^40`.
    (∀ pending ∈ queue, pending.builderIndex.toNat < 2 ^ 40) →
    -- The loop gives `result`.
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    -- The result takes from the builder at most the withdrawals so far plus what the rest owes.
    withdrawnFrom result.withdrawals (convertBuilderIndexToValidatorIndex index) ≤
      withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) + owedBy index queue
  | [], _, _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | pending :: rest, withdrawals, _, _, _, inside, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact Nat.le_add_right _ _
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
    simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at appendedOk
    obtain ⟨_, _, rfl, rfl⟩ := appendedOk
    have bound := getBuilderWithdrawals_loop_owed small rest _ _ _
      (fun other member => inside other (List.mem_cons_of_mem _ member)) loopOk
    rw [withdrawnFrom_push] at bound
    simp only [owedBy, List.map_cons, List.sum_cons] at bound ⊢
    by_cases same : pending.builderIndex = index
    · subst same
      simp only [↓reduceIte] at bound ⊢
      omega
    · have apart : convertBuilderIndexToValidatorIndex pending.builderIndex ≠
          convertBuilderIndexToValidatorIndex index := fun equal =>
        same ((convertBuilderIndexToValidatorIndex_inj (inside pending List.mem_cons_self)
          small).mp equal)
      simp only [same, apart, ↓reduceIte] at bound ⊢
      omega

/-- The loop of the queued builder withdrawals reads one entry for each withdrawal it appends. -/
private theorem getBuilderWithdrawals_loop_count {prior : Array Withdrawal} {limit : UInt64} :
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    result.processedCount + withdrawals.size = processed + result.withdrawals.size
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | _ :: rest, withdrawals, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
    simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at appendedOk
    obtain ⟨_, _, rfl, rfl⟩ := appendedOk
    have := getBuilderWithdrawals_loop_count rest _ _ _ loopOk
    simp only [Array.size_push] at this
    omega

/-- A withdrawal that the apply step can apply: to a builder or a validator of the registries. -/
private def NamesInside (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (withdrawal : Withdrawal) : Prop :=
  (isBuilderIndex withdrawal.validatorIndex = true ∧
      (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat <
        (state.builders gloas).data.size) ∨
    (isBuilderIndex withdrawal.validatorIndex = false ∧
      withdrawal.validatorIndex.toNat < state.balances.data.size)

/-- A withdrawal of a builder of the registry can be applied. -/
private theorem namesInside_builder {gloas : .glamsterdam ≤ fork} {withdrawal : Withdrawal}
    {index : BuilderIndex} (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    (named : withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index)
    (inside : index.toNat < (state.builders gloas).data.size) :
    NamesInside state gloas withdrawal := by
  refine .inl ⟨by rw [named]; exact isBuilderIndex_convertBuilderIndexToValidatorIndex _, ?_⟩
  rw [named, convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex (by omega)]
  exact inside

/-- A withdrawal of a validator of the registry can be applied. -/
private theorem namesInside_validator {gloas : .glamsterdam ≤ fork} {withdrawal : Withdrawal}
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40) (balancesMatch : BalancesMatch state)
    (inside : withdrawal.validatorIndex.toNat < state.validators.data.size) :
    NamesInside state gloas withdrawal :=
  .inr ⟨isBuilderIndex_eq_false_of_lt (by omega), by rw [balancesMatch]; exact inside⟩

/-- From Gloas, the expected withdrawals pass under the conditions, with few queued partials.

Each of them can then be applied. -/
private theorem getExpectedWithdrawals_ok (fits : preset.WithdrawalsFit)
    {gloas : .glamsterdam ≤ fork} (pass : WithdrawalsPass state gloas)
    (capella : .shapella ≤ fork)
    (partialsFit :
      (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 64) :
    ∃ expected, getExpectedWithdrawals state capella = .ok expected ∧
      ∀ withdrawal ∈ expected.withdrawals.toList, NamesInside state gloas withdrawal := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have payloadRoom := fits.payloadRoom
  have registry : state.balances.data.size ≤ 2 ^ 40 := by
    have := pass.balancesMatch
    have := pass.validatorsFit
    unfold BalancesMatch at *
    omega
  have indexRoom : (state.nextWithdrawalIndex capella).toNat +
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64 := pass.indexRoom
  -- The queued builder withdrawals come first, and they name builders.
  obtain ⟨⟨builders, index1, count1⟩, buildersOk, run1⟩ :=
    getBuilderWithdrawals_ok (state := state) (gloas := gloas) payloadRoom indexRoom
  dsimp only at run1
  have flagged1 : AllBuilders builders := fun withdrawal member => by
    obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  have covered1 : ValidatorsCovered state builders := fun index balance found => by
    have := (Array.getElem?_eq_some_iff.mp found).1
    rw [withdrawnFrom_of_allBuilders flagged1 (isBuilderIndex_eq_false_of_lt (by omega))]
    exact Nat.zero_le _
  -- The queued partial withdrawals follow, and they name validators.
  obtain ⟨⟨partials, index2, count2⟩, partialsOk, run2, covered2⟩ :=
    getPendingPartialWithdrawals_ok (electra := electra) payloadRoom pass.balancesMatch
      pass.partialWithdrawalsInside (start := index1) (prior := builders)
      (by have := run1.1; simp only [Array.size_empty] at this; omega)
      (by have := run1.2.2; omega) covered1
  dsimp only at run2
  have partialsInside : ∀ withdrawal ∈ partials.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size := fun withdrawal member => by
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨pending, queued, _, _, _, named, _⟩ := getPendingPartialWithdrawals_pays partialsOk k
      inside
    rw [named]
    exact pass.partialWithdrawalsInside electra pending (Array.mem_toList_iff.mp queued)
  -- The sweep of builders follows, after withdrawals within the balances of builders.
  have buildersCovered : BuildersCovered state gloas (builders ++ partials) := by
    intro index builder found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have computed := buildersOk
    unfold getBuilderWithdrawals at computed
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, _, _, loopOk⟩ := computed
    -- The queued builder withdrawals take at most what the queue owes the builder.
    have owed := getBuilderWithdrawals_loop_owed (index := index)
      (by have := pass.buildersFit; omega) _ _ _ _ (fun pending queued =>
        Nat.lt_of_lt_of_le (pass.queuedInside pending queued) pass.buildersFit) loopOk
    have covered := pass.queuedCovered index
    have balance : builderBalance state gloas index = builder.balance.toNat := by
      simp [builderBalance, found]
    -- The queued partial withdrawals name validators, which no builder index aliases.
    have apart : withdrawnFrom partials (convertBuilderIndexToValidatorIndex index) = 0 :=
      withdrawnFrom_eq_zero fun withdrawal member same =>
        ne_convertBuilderIndexToValidatorIndex_of_lt
          (by have := partialsInside withdrawal member; have := pass.validatorsFit; omega)
          index same
    have empty : withdrawnFrom #[] (convertBuilderIndexToValidatorIndex index) = 0 := rfl
    rw [withdrawnFrom_append, apart]
    dsimp only at owed
    omega
  obtain ⟨⟨buildersSweep, index3, count3⟩, buildersSweepOk, run3⟩ :=
    getBuildersSweepWithdrawals_ok payloadRoom pass.buildersFit pass.builderSweepStartInside
      (start := index2) (prior := builders ++ partials)
      (by have := run2.1; simp only [Array.size_append] at this ⊢; omega)
      (by have := run2.2.2; have := run1.2.2; simp only [Array.size_append]; omega)
      buildersCovered
  dsimp only at run3
  have flagged3 : AllBuilders buildersSweep := fun withdrawal member => by
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨_, _, _, named, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  have covered3 : ValidatorsCovered state (builders ++ partials ++ buildersSweep) :=
    fun index balance found => by
      have := (Array.getElem?_eq_some_iff.mp found).1
      rw [withdrawnFrom_append,
        withdrawnFrom_of_allBuilders flagged3 (isBuilderIndex_eq_false_of_lt (by omega)),
        Nat.add_zero]
      exact covered2 index balance found
  -- The sweep of validators comes last.
  obtain ⟨⟨sweep, index4, count4⟩, sweepOk, run4, named4⟩ :=
    getValidatorsSweepWithdrawals_ok (capella := capella) pass.nonempty pass.validatorsFit
      pass.balancesMatch pass.sweepStartInside (start := index3)
      (prior := builders ++ partials ++ buildersSweep)
      (by have := run3.1; simp only [Array.size_append] at this ⊢; omega)
      (by have := run3.2.2; have := run2.2.2; have := run1.2.2; simp only [Array.size_append];
          omega)
      covered3
  dsimp only at run4
  -- Each count is below 2^64: a size within the payload, the queue, or a preset bound.
  have small1 : count1 < 2 ^ 64 := by
    have computed := buildersOk
    unfold getBuilderWithdrawals at computed
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, _, _, loopOk⟩ := computed
    have := getBuilderWithdrawals_loop_count _ _ _ _ loopOk
    have := run1.1
    have := preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat_lt
    simp only [Array.size_empty] at *
    omega
  have small2 : count2 < 2 ^ 64 := by
    have computed := partialsOk
    unfold getPendingPartialWithdrawals at computed
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, _, _, loopOk⟩ := computed
    have := getPendingPartialWithdrawals_loop_processed _ _ _ _ loopOk
    simp only [Array.length_toList] at this
    omega
  have small3 : count3 < 2 ^ 64 := by
    have computed := buildersSweepOk
    unfold getBuildersSweepWithdrawals at computed
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, _, _, loopOk⟩ := computed
    have processed := getBuildersSweepWithdrawals_loop_processed _ _ _ _ _ loopOk
    dsimp only at processed
    have := preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat_lt
    omega
  have small4 : count4 < 2 ^ 64 := by
    have computed := sweepOk
    unfold getValidatorsSweepWithdrawals at computed
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, loopOk⟩ := computed
    have processed := getValidatorsSweepWithdrawals_loop_processed _ _ _ _ _ loopOk
    dsimp only at processed
    have := preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat_lt
    omega
  refine ⟨⟨builders ++ partials ++ buildersSweep ++ sweep, UInt64.ofNatLT count1 small1,
    UInt64.ofNatLT count2 small2, UInt64.ofNatLT count3 small3, UInt64.ofNatLT count4 small4⟩,
    ?_, ?_⟩
  · have lift1 := (liftCount_ok_iff (count := UInt64.ofNatLT count1 small1)).mpr
      ⟨small1, rfl⟩
    have lift2 := (liftCount_ok_iff (count := UInt64.ofNatLT count2 small2)).mpr
      ⟨small2, rfl⟩
    have lift3 := (liftCount_ok_iff (count := UInt64.ofNatLT count3 small3)).mpr
      ⟨small3, rfl⟩
    have lift4 := (liftCount_ok_iff (count := UInt64.ofNatLT count4 small4)).mpr
      ⟨small4, rfl⟩
    unfold getExpectedWithdrawals
    simp only [gloas, electra, ↓reduceDIte, buildersOk, partialsOk, buildersSweepOk, sweepOk,
      ok_bind, lift1, lift2, lift3, lift4]
    rfl
  · intro withdrawal member
    simp only [Array.toList_append, List.mem_append] at member
    rcases member with ((member | member) | member) | member
    · obtain ⟨pending, queued, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
      exact namesInside_builder pass.buildersFit named (pass.queuedInside pending queued)
    · exact namesInside_validator pass.validatorsFit pass.balancesMatch
        (partialsInside withdrawal member)
    · obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      obtain ⟨index, builder, _, named, builderOk, -⟩ :=
        getBuildersSweepWithdrawals_pays buildersSweepOk k inside
      exact namesInside_builder pass.buildersFit named
        (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp builderOk)).1
    · exact namesInside_validator pass.validatorsFit pass.balancesMatch (named4 withdrawal member)

/-- A withdrawal that names an entry of the registries applies. -/
private theorem applyWithdrawal_exists {gloas : .glamsterdam ≤ fork} {withdrawal : Withdrawal}
    (named : NamesInside state gloas withdrawal) :
    ∃ after, applyWithdrawal state withdrawal = .ok after := by
  rcases named with ⟨flag, inside⟩ | ⟨flag, inside⟩
  · have builder : .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true :=
      ⟨gloas, flag⟩
    exact ⟨_, applyWithdrawal_eq_result ⟨_, fun _ =>
      getBuilder_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside), state,
      fun other => absurd builder other⟩⟩
  · have other : ¬(.glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true) :=
      fun builder => by rw [flag] at builder; cases builder.2
    refine ⟨state.putBalance withdrawal.validatorIndex.toNat inside
      (Uint64.saturatingSub state.balances.data[withdrawal.validatorIndex.toNat] withdrawal.amount),
      ?_⟩
    rw [applyWithdrawal, dite_eq_right other]
    exact decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩

/-- A withdrawal keeps the size of the registry of builders. -/
private theorem applyWithdrawal_buildersSize {gloas : .glamsterdam ≤ fork}
    {withdrawal : Withdrawal} {after : BeaconState preset fork}
    (computed : applyWithdrawal state withdrawal = .ok after) :
    (after.builders gloas).data.size = (state.builders gloas).data.size := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · simp [BeaconState.putBuilder]
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    rfl

/-- A withdrawal keeps the starts of both sweeps. -/
private theorem applyWithdrawal_starts {withdrawal : Withdrawal} {after : BeaconState preset fork}
    (computed : applyWithdrawal state withdrawal = .ok after) :
    after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex ∧
      after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    exact ⟨rfl, rfl⟩

/-- Withdrawals that each name an entry of the registries apply. -/
private theorem foldlM_applyWithdrawal_ok
    -- From Gloas.
    {gloas : .glamsterdam ≤ fork} :
    -- Some withdrawals and a state.
    ∀ (withdrawals : List Withdrawal) (state : BeaconState preset fork),
    -- Each withdrawal names a builder or a validator of the registries of `state`.
    (∀ withdrawal ∈ withdrawals, NamesInside state gloas withdrawal) →
    -- The withdrawals, one after the other, take `state` to a state `after`.
    ∃ after, withdrawals.foldlM applyWithdrawal state = .ok after ∧
      -- The registry of builders keeps its size.
      (after.builders gloas).data.size = (state.builders gloas).data.size ∧
      -- The registry and the balances keep their sizes.
      SameSizes state after ∧
      -- The start of the sweep of validators stays.
      after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex ∧
      -- The start of the sweep of builders stays.
      after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex
  | [], state, _ => ⟨state, rfl, rfl, SameSizes.refl state, rfl, rfl⟩
  | withdrawal :: rest, state, named => by
    obtain ⟨middle, step⟩ := applyWithdrawal_exists (named withdrawal List.mem_cons_self)
    have builders := applyWithdrawal_buildersSize (gloas := gloas) step
    have sizes := sameSizes_applyWithdrawal step
    have starts := applyWithdrawal_starts step
    -- The later withdrawals still name entries, since the sizes are kept.
    have later : ∀ other ∈ rest, NamesInside middle gloas other := by
      intro other member
      rcases named other (List.mem_cons_of_mem _ member) with ⟨flag, inside⟩ | ⟨flag, inside⟩
      · exact .inl ⟨flag, by rw [builders]; exact inside⟩
      · exact .inr ⟨flag, by rw [sizes.2]; exact inside⟩
    obtain ⟨after, restOk, restBuilders, restSizes, restSweep, restBuilderSweep⟩ :=
      foldlM_applyWithdrawal_ok rest middle later
    refine ⟨after, ?_, restBuilders.trans builders, sizes.trans restSizes,
      restSweep.trans starts.1, restBuilderSweep.trans starts.2⟩
    rw [List.foldlM_cons, step, ok_bind]
    exact restOk

/-- A withdrawal that can be applied names an index below 2^41.

The Gloas beacon chain specification sets the builder flag `2^40`, §Constants, Index flags. -/
private theorem NamesInside.small {gloas : .glamsterdam ≤ fork} {withdrawal : Withdrawal}
    (named : NamesInside state gloas withdrawal)
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    (registry : state.balances.data.size ≤ 2 ^ 40) :
    withdrawal.validatorIndex.toNat < 2 ^ 41 := by
  rcases named with ⟨flag, inside⟩ | ⟨-, inside⟩
  · rw [← convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex flag]
    simp only [convertBuilderIndexToValidatorIndex, UInt64.toNat_or]
    have flagValue : BUILDER_INDEX_FLAG.toNat = 2 ^ 40 := rfl
    exact Nat.or_lt_two_pow (by omega) (by omega)
  · omega

/-- The next withdrawal index passes when the last index has room. -/
private theorem updateNextWithdrawalIndex_exists {withdrawals : Array Withdrawal}
    (room : ∀ withdrawal ∈ withdrawals, withdrawal.index.toNat + 1 < 2 ^ 64) :
    ∃ after, updateNextWithdrawalIndex state withdrawals = .ok after ∧
      after.validators = state.validators ∧ after.builders = state.builders ∧
      after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex ∧
      after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex := by
  unfold updateNextWithdrawalIndex
  split
  · rename_i last final
    rw [addChecked_one_ok' (room last (Array.mem_of_back? final)), ok_bind]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The start of the next sweep of builders passes from a start inside the registry. -/
private theorem updateNextWithdrawalBuilderIndex_exists
    -- From Gloas, the count of builders visited.
    {gloas : .glamsterdam ≤ fork}
    {count : UInt64}
    -- The next sweep of builders starts at a builder of the registry, or at zero.
    (inside : (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size ∨
      state.nextWithdrawalBuilderIndex gloas = 0)
    -- The count of builders visited stays within the registry.
    (fits : count.toNat ≤ (state.builders gloas).data.size)
    -- The registry of builders has at most `2^40` entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) :
    -- Moving the start of the sweep of builders succeeds with a state `after`.
    ∃ after, updateNextWithdrawalBuilderIndex state gloas count = .ok after ∧
      -- The registry of validators stays.
      after.validators = state.validators ∧
      -- The start of the sweep of validators stays.
      after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex := by
  unfold updateNextWithdrawalBuilderIndex
  dsimp only
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  have room : (state.nextWithdrawalBuilderIndex gloas).toNat + count.toNat < 2 ^ 64 := by
    rcases inside with inside | zero
    · omega
    · rw [zero, UInt64.toNat_zero]
      omega
  simp only [liftArith, Uint64.addChecked, room, ↓reduceIte, Except.mapError, ok_bind]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The start of the next sweep passes from a start below 2^40.

Each withdrawal must name an index below 2^41.

The Gloas beacon chain specification sets the builder flag `2^40`, §Constants, Index flags. -/
private theorem nextSweepStart_exists (fits : preset.WithdrawalsFit) {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    (start : (state.nextWithdrawalValidatorIndex capella).toNat < 2 ^ 40)
    (small : ∀ withdrawal ∈ withdrawals, withdrawal.validatorIndex.toNat < 2 ^ 41) :
    ∃ next, nextSweepStart state capella withdrawals = .ok next := by
  have far : (state.nextWithdrawalValidatorIndex capella).toNat +
      preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat < 2 ^ 64 := by
    have := fits.sweepFits
    omega
  have swept : liftArith (Uint64.addChecked (state.nextWithdrawalValidatorIndex capella)
      preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP) =
      .ok (state.nextWithdrawalValidatorIndex capella +
        preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP) := by
    simp only [liftArith, Uint64.addChecked, far, ↓reduceIte, Except.mapError]
  unfold nextSweepStart
  split
  · rename_i last final
    split
    · exact ⟨_, addChecked_one_ok' (by have := small last (Array.mem_of_back? final); omega)⟩
    · exact ⟨_, swept⟩
  · exact ⟨_, swept⟩

/-- The start of the next sweep wraps around a registry that is not empty. -/
private theorem updateNextWithdrawalValidatorIndex_exists {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal} (nonempty : 0 < state.validators.data.size)
    {next : ValidatorIndex} (started : nextSweepStart state capella withdrawals = .ok next) :
    ∃ after, updateNextWithdrawalValidatorIndex state capella withdrawals = .ok after := by
  unfold updateNextWithdrawalValidatorIndex
  rw [started, ok_bind]
  dsimp only
  rw [ite_eq_right (by omega)]
  exact ⟨_, rfl⟩

/-- From Gloas, the expected withdrawals apply when each names an entry of the registries. -/
private theorem applyExpectedWithdrawals_ok (fits : preset.WithdrawalsFit)
    {gloas : .glamsterdam ≤ fork} (pass : WithdrawalsPass state gloas)
    (capella : .shapella ≤ fork) {expected : ExpectedWithdrawals}
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    (named : ∀ withdrawal ∈ expected.withdrawals.toList, NamesInside state gloas withdrawal) :
    ∃ after, applyExpectedWithdrawals state capella expected = .ok after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have registry : state.balances.data.size ≤ 2 ^ 40 := by
    have := pass.balancesMatch
    have := pass.validatorsFit
    unfold BalancesMatch at *
    omega
  have indexRoom : (state.nextWithdrawalIndex capella).toNat +
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64 := pass.indexRoom
  have size := getExpectedWithdrawals_size expectedOk
  have counts := getExpectedWithdrawals_bounds expectedOk
  -- The withdrawals apply, and keep the sizes and the starts of both sweeps.
  obtain ⟨applied, appliedOk, builders, sizes, sweep, builderSweep⟩ :=
    foldlM_applyWithdrawal_ok expected.withdrawals.toList state named
  have appliedOk : applyWithdrawals state expected.withdrawals = .ok applied := by
    unfold applyWithdrawals
    rw [← Array.foldlM_toList]
    exact appliedOk
  -- The last withdrawal index is below the start plus the most per payload.
  obtain ⟨indexed, indexedOk, validators, builders', sweep', builderSweep'⟩ :=
    updateNextWithdrawalIndex_exists (state := applied) (withdrawals := expected.withdrawals)
      fun withdrawal member => by
        obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
        have := getExpectedWithdrawals_index expectedOk i inside
        omega
  unfold applyExpectedWithdrawals
  rw [appliedOk, ok_bind, indexedOk, ok_bind]
  simp only [gloas, electra, ↓reduceDIte]
  -- The state records the expected withdrawals, which are within their limit.
  rw [updatePayloadExpectedWithdrawals_of_le size, ok_bind]
  simp only [pure, Except.pure, ok_bind]
  -- The sweep of builders moves on from a start inside their registry.
  obtain ⟨swept, sweptOk, sweptValidators, sweptStart⟩ :=
    updateNextWithdrawalBuilderIndex_exists (gloas := gloas)
      (state := updatePendingPartialWithdrawals (updateBuilderPendingWithdrawals { indexed with
          payloadExpectedWithdrawals := fun _ =>
            .ofSszList ⟨expected.withdrawals, size⟩ } gloas
        expected.processedBuilderWithdrawalsCount) electra
        expected.processedPartialWithdrawalsCount)
      (count := expected.processedBuildersSweepCount)
      (by
        show (indexed.nextWithdrawalBuilderIndex gloas).toNat < (indexed.builders gloas).data.size ∨
          indexed.nextWithdrawalBuilderIndex gloas = 0
        rw [builderSweep', builderSweep, builders', builders]
        exact pass.builderSweepStartInside gloas)
      (by
        show _ ≤ (indexed.builders gloas).data.size
        rw [builders', builders]
        have := counts.2.1 gloas
        omega)
      (by
        show (indexed.builders gloas).data.size ≤ _
        rw [builders', builders]
        exact pass.buildersFit)
  rw [sweptOk, ok_bind]
  -- The sweep of validators moves on from a start inside the registry.
  have start : (swept.nextWithdrawalValidatorIndex capella).toNat < 2 ^ 40 := by
    rw [sweptStart]
    show (indexed.nextWithdrawalValidatorIndex capella).toNat < _
    rw [sweep', sweep]
    have := pass.sweepStartInside.lt capella pass.nonempty
    have := pass.validatorsFit
    omega
  obtain ⟨next, started⟩ := nextSweepStart_exists (state := swept) fits start
    fun withdrawal member =>
      (named withdrawal (Array.mem_toList_iff.mpr member)).small pass.buildersFit registry
  refine updateNextWithdrawalValidatorIndex_exists ?_ started
  rw [sweptValidators]
  show 0 < indexed.validators.data.size
  rw [validators, sizes.1]
  exact pass.nonempty

/-- From Gloas, the withdrawal step passes under the conditions, with few queued partials. -/
private theorem processWithdrawals_ok_of_partialsFit (fits : preset.WithdrawalsFit)
    {gloas : .glamsterdam ≤ fork} (pass : WithdrawalsPass state gloas)
    (partialsFit :
      (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 64)
    (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork)) :
    ∃ after, processWithdrawals state capella payload = .ok after := by
  cases full : isParentBlockFull state gloas
  · exact ⟨_, processWithdrawals_of_parentEmpty payload gloas full⟩
  obtain ⟨expected, expectedOk, named⟩ := getExpectedWithdrawals_ok fits pass capella partialsFit
  obtain ⟨after, appliedOk⟩ := applyExpectedWithdrawals_ok fits pass capella expectedOk named
  refine ⟨after, ?_⟩
  unfold processWithdrawals
  rw [dite_eq_left gloas, ite_eq_left full, expectedOk, ok_bind, liftAccessor_ok.mpr appliedOk]

/-- From Gloas, the withdrawal step passes on a state that meets the conditions. -/
theorem WithdrawalsPass.processWithdrawals_ok (fits : preset.WithdrawalsFit)
    {gloas : .glamsterdam ≤ fork} (pass : WithdrawalsPass state gloas)
    (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork)) :
    ∃ after, processWithdrawals state capella payload = .ok after :=
  processWithdrawals_ok_of_partialsFit fits pass pass.partialsFit capella payload

/-- From Gloas: the conditions on the state before a block under which its withdrawals pass.

The invariant of the transition gives four of them, and the builder debt gives another. -/
structure WithdrawalsReady (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop where
  validatorsFit : state.validators.data.size ≤ 2 ^ 40
  buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40
  balancesMatch : BalancesMatch state
  sweepStartInside : SweepStartInside state
  builderSweepStartInside : BuilderSweepStartInside state
  partialWithdrawalsInside : PartialWithdrawalsInside state
  queuedInside : BuilderWithdrawalsInside state gloas
  debtCovered : BuilderDebtCovered state gloas
  indexRoom : (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat +
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64
  partialsFit :
    (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 64

/-- The invariant of the transition gives the conditions before a block, with six more. -/
theorem Invariant.withdrawalsReady
    -- From Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- The state meets the invariant of the transition.
    (holds : Invariant state)
    -- The registry has at most `2^40` entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders has at most `2^40` entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Each queued builder withdrawal has a positive amount.
    (queued : QueuedWithdrawalsFunded state gloas)
    -- The balance of each builder covers what it owes and what the late path may add.
    (debtCovered : BuilderDebtCovered state gloas)
    -- The next withdrawal index leaves room for one payload of withdrawals below `2^64`.
    (indexRoom : (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat +
      preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The queue of partial withdrawals has fewer than `2^64` entries.
    (partialsFit :
      (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size < 2 ^ 64) :
    -- The state meets the conditions before a block.
    WithdrawalsReady state gloas :=
  ⟨validatorsFit, buildersFit, holds.balancesMatch, holds.sweepStartInside,
    holds.builderSweepStartInside, holds.partialWithdrawalsInside,
    -- A queued withdrawal has a positive amount, which the balance of its builder covers.
    --
    -- An index past the registry has no balance, so the withdrawal names a builder.
    debtCovered.builderWithdrawalsInside queued, debtCovered, indexRoom, partialsFit⟩

/-- The payment of the parent's builder queues only withdrawals of positive amounts. -/
private theorem settleParentPayment_queue {gloas : .glamsterdam ≤ fork}
    {after : BeaconState preset fork} (computed : settleParentPayment state gloas = .ok after) :
    ∀ entry ∈ (after.builderPendingWithdrawals gloas).data.toList,
      entry ∈ (state.builderPendingWithdrawals gloas).data.toList ∨ 0 < entry.amount := by
  intro entry member
  unfold settleParentPayment at computed
  split at computed
  · obtain ⟨_, -, queue⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp computed)
    rw [queue, List.mem_append] at member
    rcases member with old | pushed
    · exact .inl old
    · right
      dsimp only at pushed
      split at pushed
      · rename_i positive
        rw [List.mem_singleton.mp pushed]
        exact positive
      · cases pushed
  · dsimp only at computed
    split at computed
    · rename_i positive
      cases computed
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact .inl old
      · exact .inr positive
    · cases computed
      exact .inl member

/-- With no request, the parent payload keeps the fields that the withdrawals read. -/
private theorem processParentExecutionPayload_fields
    -- From Gloas, a block body and the state after the parent payload.
    {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {after : BeaconState preset fork}
    -- The parent payload carries no request.
    (empty : (body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- The parent payload takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The registry stays.
    after.validators = state.validators ∧
      -- The balances stay.
      after.balances = state.balances ∧
      -- The builders stay.
      after.builders = state.builders ∧
      -- The next withdrawal index stays.
      after.nextWithdrawalIndex = state.nextWithdrawalIndex ∧
      -- The start of the sweep of validators stays.
      after.nextWithdrawalValidatorIndex = state.nextWithdrawalValidatorIndex ∧
      -- The start of the sweep of builders stays.
      after.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex ∧
      -- The queue of partial withdrawals stays.
      after.pendingPartialWithdrawals = state.pendingPartialWithdrawals ∧
      -- Each queued builder withdrawal was queued before, or has a positive amount.
      ∀ entry ∈ (after.builderPendingWithdrawals gloas).data.toList,
        entry ∈ (state.builderPendingWithdrawals gloas).data.toList ∨ 0 < entry.amount := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, requested, _, settledOk, one, two, three, four,
      five, -, six, -, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ member => .inl member⟩
  -- Each list of requests is empty, so each fold returns its start.
  --
  -- The PQ registrations change only their own records.
  simp only [ExecutionRequests.isEmpty, ExecutionRequests.voluntaryExitRequestCount,
    Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at empty
  obtain ⟨⟨⟨⟨⟨⟨deposits, withdrawals⟩, consolidations⟩, builderDeposits⟩, exits⟩, -⟩, others⟩ :=
    empty
  simp only [deposits, withdrawals, consolidations, builderDeposits, exits, Array.toList_empty,
    List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at one two three four five
  subst one two three four five
  -- From PQ the list of voluntary exits is empty too, so their fold returns its start.
  unfold processParentVoluntaryExits at six
  split at six
  · rename_i pq
    simp only [pq, ↓reduceDIte] at others
    have none : ((body.parentExecutionRequests gloas).voluntaryExits pq).data = #[] :=
      Array.eq_empty_of_size_eq_zero (by omega)
    simp only [none, Array.foldlM_empty, pure, Except.pure, Except.ok.injEq] at six
    subst six
    have queue := settleParentPayment_queue settledOk
    rw [settleParentPayment_eq settledOk] at queue ⊢
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, queue⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at six
    subst six
    have queue := settleParentPayment_queue settledOk
    rw [settleParentPayment_eq settledOk] at queue ⊢
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, queue⟩

/-- From Gloas, the conditions before a block hold after its parent payload and its header. -/
theorem WithdrawalsReady.headed
    -- From Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- The state meets the conditions before a block.
    (ready : WithdrawalsReady state gloas)
    -- The registry is not empty.
    (nonempty : 0 < state.validators.data.size)
    -- A block, and the states after its parent payload and after its header.
    {block : BeaconBlock preset fork}
    {parented headed : BeaconState preset fork}
    -- The parent payload carries no request, a restriction of the model of an honest block.
    (empty : (block.body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- The parent payload takes `state` to `parented`.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed) :
    -- The state `headed` meets the conditions under which its withdrawal step passes.
    WithdrawalsPass headed gloas := by
  obtain ⟨settled, -, -⟩ := ready.debtCovered.headed parentOk headedOk
  obtain ⟨validators, balances, builders, index, sweep, builderSweep, partials, queue⟩ :=
    processParentExecutionPayload_fields empty parentOk
  -- The header changes only the latest block header.
  obtain ⟨_, _, stored⟩ := processBlockHeader_eq headedOk
  have keptValidators : headed.validators = state.validators := by rw [stored]; exact validators
  have keptBuilders : headed.builders = state.builders := by rw [stored]; exact builders
  have keptQueue : headed.builderPendingWithdrawals = parented.builderPendingWithdrawals := by
    rw [stored]
  refine ⟨by rw [keptValidators]; exact nonempty, by rw [keptValidators]; exact ready.validatorsFit,
    by rw [keptBuilders]; exact ready.buildersFit, ?_, fun capella => ?_, fun gloas' => ?_,
    fun electra entry member => ?_, fun pending member => ?_,
    fun index => Nat.le_trans (Nat.le_add_right _ _) (settled.covered index), ?_, ?_⟩
  · unfold BalancesMatch
    rw [keptValidators, stored]
    show parented.balances.data.size = _
    rw [balances]
    exact ready.balancesMatch
  · rw [keptValidators, stored]
    show (parented.nextWithdrawalValidatorIndex capella).toNat < _ ∨
      parented.nextWithdrawalValidatorIndex capella = 0
    rw [sweep]
    exact ready.sweepStartInside capella
  · rw [keptBuilders, stored]
    show (parented.nextWithdrawalBuilderIndex gloas').toNat < _ ∨
      parented.nextWithdrawalBuilderIndex gloas' = 0
    rw [builderSweep]
    exact ready.builderSweepStartInside gloas'
  · rw [keptValidators]
    rw [stored] at member
    change entry ∈ (parented.pendingPartialWithdrawals electra).data at member
    rw [partials] at member
    exact ready.partialWithdrawalsInside electra entry member
  · rw [keptQueue] at member
    rcases queue pending member with old | positive
    · rw [keptBuilders]
      exact ready.queuedInside pending old
    · -- A withdrawal of a positive amount names a builder with a positive balance.
      exact withdrawal_builderIndex_lt_of_covered settled.covered (keptQueue ▸ member) positive
  · rw [stored]
    show (parented.nextWithdrawalIndex _).toNat + _ < _
    rw [index]
    exact ready.indexRoom
  · rw [stored]
    change (parented.pendingPartialWithdrawals _).data.size < _
    rw [partials]
    exact ready.partialsFit

/-- From Gloas, the withdrawals after the parent payload and header do work only in two cases. -/
theorem isParentBlockFull_of_headed
    -- From Gloas, a block, and the states after its parent payload and after its header.
    {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    -- The parent payload takes `state` to `parented`.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed)
    -- The state `headed` reads its parent as full, so the withdrawals do work.
    (full : isParentBlockFull headed gloas = true) :
    -- The bid of the block builds on the block hash of the latest bid of `state`.
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∨
      -- Or `state` already reads its parent as full.
      isParentBlockFull state gloas = true := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
  rcases processParentExecutionPayload_ok parentOk with ⟨-, -, rfl⟩ | ⟨same, -⟩
  · exact .inr full
  · exact .inl same

/-- From Gloas, conditions on the state discharge the honest block's assumption on withdrawals. -/
theorem withdraws_of_ready
    -- The preset meets the bounds of the withdrawals.
    (fits : preset.WithdrawalsFit)
    -- A block.
    {block : BeaconBlock preset fork}
    -- The registry is not empty.
    (nonempty : 0 < state.validators.data.size)
    -- From Gloas, the parent payload carries no request.
    (empty : ∀ gloas : .glamsterdam ≤ fork,
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- From Gloas, after a full parent, the state meets the conditions before a block.
    (ready : ∀ gloas : .glamsterdam ≤ fork,
      -- The parent is full: the bid builds on the latest bid, or the state reads it as full.
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (state.latestExecutionPayloadBid gloas).blockHash ∨
        isParentBlockFull state gloas = true →
      WithdrawalsReady state gloas) :
    -- From Gloas, for the states after the parent payload and after the header.
    ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      -- The parent payload takes `state` to `parented`.
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed →
        -- The withdrawal step on `headed` succeeds.
        ∃ withdrawn, processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn := by
  intro gloas parented headed parentOk headedOk
  cases full : isParentBlockFull headed gloas
  · exact ⟨_, processWithdrawals_of_parentEmpty _ gloas full⟩
  · exact ((ready gloas (isParentBlockFull_of_headed parentOk headedOk full)).headed nonempty
      (empty gloas) parentOk headedOk).processWithdrawals_ok fits _ _

end EthLib.Consensus
