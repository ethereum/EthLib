module

public import EthLib.Consensus.Proofs.Transition.BuilderDebt
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import Mathlib.Data.List.Forall2

/-!
# Proofs: the sweep pays an exited builder its balance

[EIP-7732] adds the sweep of builders.

From Gloas, a block on a full parent resumes the sweep if the earlier withdrawals leave room.

It pays each withdrawable builder that it visits the balance left after the earlier withdrawals.

So a round of visits records a withdrawal for each builder funded and withdrawable at its start.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The sweep of one block -/

/-- An appended withdrawal goes at the end. -/
private theorem appendWithdrawal_push {withdrawals appended : Array Withdrawal}
    {next following : WithdrawalIndex} {index : ValidatorIndex} {address : ExecutionAddress}
    {amount : Gwei}
    (computed : appendWithdrawal withdrawals next index address amount =
      .ok (appended, following)) :
    appended = withdrawals.push { index := next, validatorIndex := index, address, amount } := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at computed
  obtain ⟨_, _, rfl, -⟩ := computed
  rfl

/-- A withdrawable builder that the loop visits and does not pay had no balance left. -/
private theorem getBuildersSweepWithdrawals_loop_visits {gloas : .glamsterdam ≤ fork}
    {prior : Array Withdrawal} {epoch : Epoch} {count : Nat} {limit : UInt64}
    -- The registry has a builder, and indices around it fit in 64 bits.
    (positive : 0 < count) (small : count < 2 ^ 63) {target : BuilderIndex} :
    -- The visits left, the withdrawals so far, the next withdrawal index, the builder, the count.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The loop is at a builder of the registry.
    index.toNat < count →
    -- The loop of the sweep of builders gives `result`.
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    -- The withdrawals so far stay in front.
    (∃ new : Array Withdrawal, result.withdrawals = withdrawals ++ new) ∧
    -- Take a withdrawable builder at a position that the loop visits.
    --
    -- If no withdrawal of the result names it, the prior ones take its whole balance.
    ∀ k < result.processedCount - processed, (index.toNat + k) % count = target.toNat →
      ∀ builder, getBuilder state gloas target = .ok builder →
        builder.withdrawableEpoch ≤ epoch →
        (∀ withdrawal ∈ result.withdrawals,
          withdrawal.validatorIndex ≠ convertBuilderIndexToValidatorIndex target) →
        builder.balance.toNat ≤
          withdrawnFrom prior (convertBuilderIndexToValidatorIndex target)
  | 0, withdrawals, _, _, _, _, _, computed => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨⟨#[], by simp⟩, fun k inside => by simp at inside⟩
  | visits + 1, withdrawals, next, index, processed, result, indexed, computed => by
    simp only [getBuildersSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨⟨#[], by simp⟩, fun k inside => by simp at inside⟩
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨builder, builderOk, left, leftOk, computed⟩ := computed
    -- Both cases go on from the next index, with the withdrawals so far kept in front.
    have goesOn : ∃ (more : Array Withdrawal) (following : WithdrawalIndex) (after : BuilderIndex),
        (∃ new : Array Withdrawal, more = withdrawals ++ new) ∧
        (builder.withdrawableEpoch ≤ epoch → 0 < left → ∃ withdrawal ∈ more,
          withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index) ∧
        after.toNat = (index.toNat + 1) % count ∧
        getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits more following
          after (processed + 1) = .ok result := by
      have wraps : ∀ after : BuilderIndex, liftArith (Uint64.addChecked index 1) = .ok after →
          (after.toNat % count).toUInt64.toNat = (index.toNat + 1) % count := by
        intro after ok
        simp only [liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at ok
        have below := Nat.mod_lt (index.toNat + 1) positive
        rw [ok.2]
        simp only [UInt64.toNat_one, Nat.toUInt64_eq, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, after, afterOk, rest⟩ := computed
        have pushed := appendWithdrawal_push appendedOk
        exact ⟨_, _, _, ⟨_, pushed.trans Array.push_eq_append⟩,
          fun _ _ => ⟨_, pushed ▸ Array.mem_push_self, rfl⟩, wraps _ afterOk, rest⟩
      · rename_i unpaid
        simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left',
          liftAccessor_ok] at computed
        obtain ⟨after, afterOk, rest⟩ := computed
        exact ⟨_, _, _, ⟨#[], by simp⟩, fun ready funded => absurd ⟨ready, funded⟩ unpaid,
          wraps _ afterOk, rest⟩
    obtain ⟨more, following, after, ⟨new, rfl⟩, pays, afterValue, rest⟩ := goesOn
    obtain ⟨⟨later, laterEq⟩, visited⟩ :=
      getBuildersSweepWithdrawals_loop_visits positive small visits _ _ _ _
        (by rw [afterValue]; exact Nat.mod_lt _ positive) rest
    refine ⟨⟨new ++ later, by rw [laterEq, Array.append_assoc]⟩, ?_⟩
    intro k inside at_ holder holderOk ready unnamed
    rcases Nat.eq_zero_or_pos k with rfl | later'
    · -- The loop visits the target now, and pays it unless no balance is left.
      rw [Nat.add_zero, Nat.mod_eq_of_lt indexed] at at_
      obtain rfl := UInt64.toNat_inj.mp at_
      obtain rfl := Except.ok.inj (builderOk.symm.trans holderOk)
      obtain ⟨read, readOk, leftValue⟩ := getBuilderBalanceAfterWithdrawals_ok leftOk
      obtain rfl := Except.ok.inj (builderOk.symm.trans readOk)
      have none : ¬ 0 < left := fun funded => by
        obtain ⟨withdrawal, member, named⟩ := pays ready funded
        exact unnamed withdrawal (by rw [laterEq]; exact Array.mem_append_left _ member) named
      have zero : left.toNat = 0 := by
        rw [UInt64.lt_iff_toNat_lt] at none
        simpa using none
      have own : withdrawnFrom withdrawals (convertBuilderIndexToValidatorIndex index) = 0 :=
        withdrawnFrom_eq_zero fun withdrawal member => unnamed withdrawal (by
          rw [laterEq]
          exact Array.mem_append_left _
            (Array.mem_append_left _ (Array.mem_toList_iff.mp member)))
      have parts := withdrawnFrom_append prior withdrawals
        (convertBuilderIndexToValidatorIndex index)
      omega
    · -- The loop visits the target later.
      refine visited (k - 1) (by omega) ?_ holder holderOk ready unnamed
      rw [afterValue, Nat.mod_add_mod, ← at_]
      congr 1
      omega

/-- A sweep that visits a builder starts at a builder of the registry. -/
private theorem getBuildersSweepWithdrawals_start {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior : Array Withdrawal} {result : WithdrawalsPart}
    (computed : getBuildersSweepWithdrawals state gloas start prior = .ok result)
    (visited : 0 < result.processedCount) :
    (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size := by
  unfold getBuildersSweepWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, -, loopOk⟩ := computed
  -- A loop that returns at once counts no visit, and any other reads the builder at the start.
  generalize min (state.builders gloas).data.size
    preset.MAX_BUILDERS_PER_WITHDRAWALS_SWEEP.toNat = visits at loopOk
  cases visits with
  | zero =>
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at loopOk
    subst loopOk
    exact absurd visited (Nat.lt_irrefl _)
  | succ visits =>
    simp only [getBuildersSweepWithdrawals.loop] at loopOk
    split at loopOk
    · simp only [pure, Except.pure, Except.ok.injEq] at loopOk
      subst loopOk
      exact absurd visited (Nat.lt_irrefl _)
    simp only [bind_ok_iff, liftAccessor_ok] at loopOk
    obtain ⟨_, builderOk, -⟩ := loopOk
    exact (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp builderOk)).1

/-- From Gloas, a sweep names each visited builder that is funded, withdrawable and uncharged. -/
private theorem getBuildersSweepWithdrawals_pays_visited {gloas : .glamsterdam ≤ fork}
    {start next : WithdrawalIndex} {prior swept : Array Withdrawal} {processed : Nat}
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The sweep of builders after `prior` gives `swept`, the next index and its count.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- The registry holds the builder at the index.
    {index : BuilderIndex} {builder : Builder}
    -- The builder index names `builder` in the registry.
    (found : getBuilder state gloas index = .ok builder)
    -- The builder is withdrawable, and it has a balance.
    (ready : builder.withdrawableEpoch ≤ getCurrentEpoch state) (funded : 0 < builder.balance)
    -- The withdrawals before the sweep take nothing from it.
    (untouched : withdrawnFrom prior (convertBuilderIndexToValidatorIndex index) = 0)
    -- The visit number `k` of the sweep is to that builder.
    {k : Nat} (visited : k < processed)
    -- That visit is at the position of the builder.
    (at_ : ((state.nextWithdrawalBuilderIndex gloas).toNat + k) %
      (state.builders gloas).data.size = index.toNat) :
    -- Some withdrawal of the sweep names the builder.
    ∃ withdrawal ∈ swept,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index := by
  refine Classical.byContradiction fun none => ?_
  have inside := getBuildersSweepWithdrawals_start computed
    (Nat.lt_of_le_of_lt (Nat.zero_le _) visited)
  have loopOk := computed
  unfold getBuildersSweepWithdrawals at loopOk
  simp only [bind_ok_iff, ensure_ok_iff] at loopOk
  obtain ⟨_, _, _, -, loopOk⟩ := loopOk
  obtain ⟨-, visits⟩ := getBuildersSweepWithdrawals_loop_visits (target := index)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) inside) (by omega) _ _ _ _ _ inside loopOk
  have spent := visits k (by simpa using visited) at_ builder found ready
    fun withdrawal member named => none ⟨withdrawal, member, named⟩
  rw [UInt64.lt_iff_toNat_lt] at funded
  simp at funded
  omega

/-- From Gloas, a sweep that names an uncharged builder pays its whole balance to its address. -/
private theorem getBuildersSweepWithdrawals_pays_named {gloas : .glamsterdam ≤ fork}
    {start next : WithdrawalIndex} {prior swept : Array Withdrawal} {processed : Nat}
    -- The registry of builders holds at most 2^40 entries.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The sweep of builders after `prior` gives `swept`, the next index and its count.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- The registry holds the builder at the index.
    {index : BuilderIndex} {builder : Builder}
    -- The builder index names `builder` in the registry.
    (found : getBuilder state gloas index = .ok builder)
    -- The withdrawals before the sweep take nothing from it.
    (untouched : withdrawnFrom prior (convertBuilderIndexToValidatorIndex index) = 0)
    -- Some withdrawal of the sweep names the builder.
    (named : ∃ withdrawal ∈ swept,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index) :
    -- One of them pays the whole balance of the builder to its address.
    ∃ withdrawal ∈ swept, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      withdrawal.address = builder.executionAddress ∧ withdrawal.amount = builder.balance := by
  -- Take the first withdrawal of the sweep that names the builder.
  obtain ⟨k, first⟩ : ∃ k, swept.findIdx?
      (·.validatorIndex == convertBuilderIndexToValidatorIndex index) = some k := by
    obtain ⟨withdrawal, member, same⟩ := named
    cases position : swept.findIdx?
        (·.validatorIndex == convertBuilderIndexToValidatorIndex index) with
    | some k => exact ⟨k, rfl⟩
    | none => simpa [same] using Array.findIdx?_eq_none_iff.mp position withdrawal member
  obtain ⟨inside, same, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  replace same := beq_iff_eq.mp same
  have small : ∀ {other : BuilderIndex} {held : Builder},
      getBuilder state gloas other = .ok held → other.toNat < 2 ^ 40 := fun read => by
    have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp read)).1
    omega
  obtain ⟨other, paid, left, namedOther, paidOk, leftOk, -, -, amount⟩ :=
    getBuildersSweepWithdrawals_pays computed k inside
  obtain rfl := (convertBuilderIndexToValidatorIndex_inj (small paidOk) (small found)).mp
    (namedOther.symm.trans same)
  obtain rfl := Except.ok.inj (found.symm.trans paidOk)
  obtain ⟨another, holder, namedAgain, holderOk, address⟩ :=
    getBuildersSweepWithdrawals_address computed _ (Array.getElem_mem inside)
  obtain rfl := (convertBuilderIndexToValidatorIndex_inj (small holderOk) (small found)).mp
    (namedAgain.symm.trans same)
  obtain rfl := Except.ok.inj (found.symm.trans holderOk)
  refine ⟨_, Array.getElem_mem inside, same, address, ?_⟩
  -- Nothing before it takes from the builder, so the whole balance is left.
  obtain ⟨read, readOk, leftValue⟩ := getBuilderBalanceAfterWithdrawals_ok leftOk
  obtain rfl := Except.ok.inj (found.symm.trans readOk)
  have own : withdrawnFrom (swept.extract 0 k) (convertBuilderIndexToValidatorIndex another) = 0 :=
    withdrawnFrom_eq_zero fun withdrawal member equal => by
      obtain ⟨m, less, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      simp only [Array.size_extract] at less
      exact before m (by omega) (by simpa using equal)
  rw [amount]
  apply UInt64.toNat_inj.mp
  rw [leftValue, withdrawnFrom_append, untouched, own]
  omega

/-! ## The requests before the sweep -/

/-- Position `i` holds the builder, with the same fields and perhaps a larger balance. -/
private def HoldsAtLeast (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) (i : Nat)
    (builder : Builder) : Prop :=
  ∃ balance, builder.balance ≤ balance ∧
    (state.builders gloas).data[i]? = some { builder with balance }

/-- A builder deposit keeps a funded builder, or raises its balance. -/
private theorem HoldsAtLeast.processBuilderDepositRequest {gloas : .glamsterdam ≤ fork} {i : Nat}
    {builder : Builder} {request : BuilderDepositRequest} (funded : 0 < builder.balance)
    (holds : HoldsAtLeast state gloas i builder)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    HoldsAtLeast after gloas i builder := by
  obtain ⟨balance, atLeast, found⟩ := holds
  have positive : 0 < balance := UInt64.lt_of_lt_of_le funded atLeast
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have holder := (Array.getElem?_eq_some_iff.mp found).2
  unfold Consensus.processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact ⟨balance, atLeast, found⟩
  split at computed
  · obtain ⟨accepted, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · simp only [addBuilderToRegistry, bind_ok_iff] at computed
      obtain ⟨_, -, computed⟩ := computed
      split at computed
      · -- A new builder takes only the position of a builder with no balance.
        rename_i reused
        have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt reused
        cases computed
        refine ⟨balance, atLeast, ?_⟩
        have other : getIndexForNewBuilder state gloas ≠ i := by
          rintro rfl
          rw [holder] at reusable
          simp only [isReusableBuilder, Bool.and_eq_true, beq_iff_eq] at reusable
          rw [reusable.2] at positive
          exact absurd positive (UInt64.lt_irrefl _)
        simpa [BeaconState.putBuilder, Array.getElem?_set, other] using found
      · cases computed
        refine ⟨balance, atLeast, ?_⟩
        simpa [Array.getElem?_push, Nat.ne_of_lt inside] using found
    · cases computed
      exact ⟨balance, atLeast, found⟩
  · rename_i index _
    dsimp only at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    by_cases here : index.val = i
    · -- A top-up of a funded builder raises its balance alone.
      have read : (state.builders gloas).data[index] = { builder with balance } := by
        subst here
        exact holder
      have unspent : ¬ (balance = 0) := fun zero => by
        rw [zero] at positive
        exact absurd positive (UInt64.lt_irrefl _)
      simp only [read, unspent, and_false, ↓reduceIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq, exists_eq_left', liftAccessor_ok, liftArith, mapError_ok_iff,
        Uint64.addChecked_ok_iff] at computed
      obtain ⟨raised, ⟨_, raisedEq⟩, rfl⟩ := computed
      refine ⟨raised, ?_, ?_⟩
      · rw [UInt64.le_iff_toNat_le] at atLeast ⊢
        omega
      · subst here
        simp [BeaconState.putBuilder]
    · split at computed
      all_goals
        obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
        obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
        cases computed
        exact ⟨balance, atLeast, by
          simpa [BeaconState.putBuilder, Array.getElem?_set, here] using found⟩

/-- A builder exit request keeps a builder that has started to exit. -/
private theorem HoldsAtLeast.processBuilderExitRequest {gloas : .glamsterdam ≤ fork} {i : Nat}
    {builder : Builder} {request : BuilderExitRequest}
    (exited : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH)
    (holds : HoldsAtLeast state gloas i builder)
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    HoldsAtLeast after gloas i builder := by
  obtain ⟨balance, atLeast, found⟩ := holds
  rcases processBuilderExitRequest_cases computed with rfl | ⟨index, -, active, -, -, started⟩
  · exact ⟨balance, atLeast, found⟩
  obtain ⟨inside, -, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp started
  refine ⟨balance, atLeast, ?_⟩
  have other : index.val.toUInt64.toNat ≠ i := by
    rintro rfl
    simp only [isActiveBuilder, getBuilder, found, bind_ok_iff, Except.ok.injEq,
      exists_eq_left', pure, Except.pure, Bool.and_eq_true, beq_iff_eq] at active
    exact exited active.2
  simp only [BeaconState.putBuilder]
  rw [Array.getElem?_set_ne _ other]
  exact found

/-- The payload of the parent keeps a funded builder that has started to exit. -/
private theorem HoldsAtLeast.processParentExecutionPayload {gloas : .glamsterdam ≤ fork} {i : Nat}
    {builder : Builder} {body : BeaconBlockBody preset fork} (funded : 0 < builder.balance)
    (exited : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH)
    (holds : HoldsAtLeast state gloas i builder)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    HoldsAtLeast after gloas i builder := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · exact holds
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have kept : HoldsAtLeast settled gloas i builder := by
    rw [settleParentPayment_eq settledOk]
    exact holds
  have before := foldlM_ok_invariant (HoldsAtLeast · gloas i builder)
    (fun _ _ _ held ok => held.processBuilderDepositRequest funded ok)
    (by unfold HoldsAtLeast; rw [frame.builders]; exact kept) buildersOk
  have last := foldlM_ok_invariant (HoldsAtLeast · gloas i builder)
    (fun _ _ _ held ok => held.processBuilderExitRequest exited ok) before exitsOk
  exact last

/-! ## The start of the next sweep -/

/-- From Gloas, the next sweep of builders starts after the builders that this one visits. -/
private theorem nextWithdrawalBuilderIndex_processWithdrawals {gloas : .glamsterdam ≤ fork}
    -- The payload of the block matters only before Gloas.
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    {expected : ExpectedWithdrawals}
    -- The parent has its payload.
    (full : isParentBlockFull state gloas = true)
    -- The registry of builders holds at most 2^40 entries.
    (small : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- The registry has a builder.
    (nonempty : 0 < (state.builders gloas).data.size)
    -- The state expects the withdrawals `expected`.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    -- The withdrawals take `state` to `after`.
    (computed : processWithdrawals state capella payload = .ok after) :
    -- The start moves on by the count, around the registry.
    (after.nextWithdrawalBuilderIndex gloas).toNat =
      ((state.nextWithdrawalBuilderIndex gloas).toNat +
        expected.processedBuildersSweepCount.toNat) % (state.builders gloas).data.size := by
  obtain ⟨read, readOk, applied, -⟩ := processWithdrawals_recorded gloas full computed
  obtain rfl := Except.ok.inj (expectedOk.symm.trans readOk)
  have size := processWithdrawals_builders_size (gloas := gloas) computed
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  unfold applyExpectedWithdrawals at applied
  simp only [bind_ok_iff] at applied
  obtain ⟨lowered, loweredOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
    applied
  -- Every step but one keeps the start of the sweep of builders.
  have one : lowered.nextWithdrawalBuilderIndex = state.nextWithdrawalBuilderIndex := by
    unfold applyWithdrawals at loweredOk
    rw [← Array.foldlM_toList] at loweredOk
    exact foldlM_ok_rel
      (fun a b => b.nextWithdrawalBuilderIndex = a.nextWithdrawalBuilderIndex) (fun _ => rfl)
      (by intro _ _ _ one two; exact two.trans one)
      (fun _ _ _ ok => by rw [applyWithdrawal_eq ok]) loweredOk
  have two : indexed.nextWithdrawalBuilderIndex = lowered.nextWithdrawalBuilderIndex := by
    unfold updateNextWithdrawalIndex at indexedOk
    split at indexedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨_, _, rfl⟩ := indexedOk
      rfl
    · cases indexedOk
      rfl
  have three : recorded.nextWithdrawalBuilderIndex = indexed.nextWithdrawalBuilderIndex := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have five : after.nextWithdrawalBuilderIndex = swept.nextWithdrawalBuilderIndex ∧
      after.builders = swept.builders :=
    EpochFrameLaws.updateNextWithdrawalValidatorIndex_of
      (R := fun a b => b.nextWithdrawalBuilderIndex = a.nextWithdrawalBuilderIndex ∧
        b.builders = a.builders) (fun _ _ _ => ⟨rfl, rfl⟩) last
  simp only [gloas, electra, ↓reduceDIte] at sweptOk
  have kept := (updateNextWithdrawalBuilderIndex_balances sweptOk).2
  -- That step moves the start by the count, around the registry.
  unfold updateNextWithdrawalBuilderIndex at sweptOk
  rw [five.2, kept] at size
  dsimp only at sweptOk
  rw [size, ite_eq_right (by omega)] at sweptOk
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff, pure, Except.pure,
    Except.ok.injEq] at sweptOk
  obtain ⟨next, ⟨-, nextEq⟩, rfl⟩ := sweptOk
  rw [five.1]
  have start : (updatePendingPartialWithdrawals recorded electra
      expected.processedPartialWithdrawalsCount).nextWithdrawalBuilderIndex =
        state.nextWithdrawalBuilderIndex := three.trans (two.trans one)
  rw [start] at nextEq
  have below := Nat.mod_lt next.toNat nonempty
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega), nextEq]

/-- Visits that do not reach position `i` bring the start of the sweep that much closer to it. -/
private theorem sweepGap_step {i start visits visited size grown next : Nat}
    (gap : (start ≤ i → i - start + visited + 1 ≤ size) ∧ (i < start → i + visited + 1 ≤ start))
    (inside : i < size) (startInside : start < size) (grows : size ≤ grown)
    (nextEq : next = (start + visits) % grown)
    (missed : ∀ k < visits, (start + k) % grown ≠ i) :
    (next ≤ i → i - next + (visited + visits) + 1 ≤ grown) ∧
      (i < next → i + (visited + visits) + 1 ≤ next) := by
  by_cases before : start ≤ i
  · have less : visits ≤ i - start := by
      refine Nat.le_of_not_lt fun more => missed (i - start) more ?_
      rw [Nat.add_sub_cancel' before]
      exact Nat.mod_eq_of_lt (by omega)
    have := gap.1 before
    rw [Nat.mod_eq_of_lt (by omega)] at nextEq
    omega
  · have less : visits ≤ grown - start + i := by
      refine Nat.le_of_not_lt fun more => missed (grown - start + i) more ?_
      rw [show start + (grown - start + i) = i + grown by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have := gap.2 (by omega)
    by_cases wraps : start + visits < grown
    · rw [Nat.mod_eq_of_lt wraps] at nextEq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at nextEq
      omega

/-! ## One block of a round -/

/-- The number of builders that the sweep of a step visits, from Gloas on.

It is 0 for a slot, and for a block on an empty parent, which runs no sweep. -/
def Step.buildersVisited {x y : ForkedBeaconState preset} : Step config checks x y → Nat
  | .slot _ => 0
  | .block (fork := fork) (before := before) _ signed _ _ =>
    if gloas : .glamsterdam ≤ fork then
      -- A full parent: the bid builds on the hash of the latest bid.
      if (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (before.latestExecutionPayloadBid gloas).blockHash then
        -- The withdrawals read the state after the parent payload and the header.
        match (do
            let parented ← processParentExecutionPayload config checks before gloas
              signed.message.body
            let headed ← processBlockHeader parented signed.message
            getExpectedWithdrawals headed (Nat.le_trans (by decide) gloas)) with
        | .ok expected => expected.processedBuildersSweepCount.toNat
        -- The block is then rejected, so this case counts no visit.
        | .error _ => 0
      else 0
    else 0

/-- A step records a withdrawal to a builder of at least its balance, at its address. -/
private def PaysBuilder {x y : ForkedBeaconState preset} (step : Step config checks x y) (i : Nat)
    (builder : Builder) : Prop :=
  ∃ withdrawal ∈ step.chargedWithdrawals,
    withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex i.toUInt64 ∧
    withdrawal.address = builder.executionAddress ∧ builder.balance ≤ withdrawal.amount

/-- The start stays, or moves on by the visits around the registry.

If there is a visit, the start was at a builder of the registry. -/
private def SweepMoves (start visits size next : Nat) : Prop :=
  (visits = 0 ∧ next = start) ∨ (0 < visits → start < size) ∧ next = (start + visits) % size

/-- A block pays a withdrawable builder, or keeps it and does not visit it. -/
private theorem Step.pays_or_missed {gloas : .glamsterdam ≤ fork}
    {before after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No upgrade is due at the block.
    {due : upgradeDue config { fork, state := before } = false}
    -- The block takes `before` to `after`.
    {ok : applySignedBlock config checks engine before signed true = .ok after}
    -- The builder debt invariant holds before the block.
    (covered : BuilderDebtCovered before gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- So does the registry of builders.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The builder has a balance.
    {i : Nat} {builder : Builder} (funded : 0 < builder.balance)
    -- It has started to exit.
    (exited : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH)
    -- It is withdrawable at the epoch of the block.
    (ready : builder.withdrawableEpoch ≤ getCurrentEpoch before)
    -- It is at position `i` before the block, perhaps topped up.
    (holds : HoldsAtLeast before gloas i builder) :
    -- The step of the run that applies the block.
    let step : Step config checks { fork, state := before } { fork, state := after } :=
      .block engine signed due ok
    -- The block pays the builder, or keeps it.
    PaysBuilder step i builder ∨ HoldsAtLeast after gloas i builder ∧
      -- In the second case the start moves on by the visits, and none of them is to the builder.
      SweepMoves (before.nextWithdrawalBuilderIndex gloas).toNat step.buildersVisited
        (after.builders gloas).data.size (after.nextWithdrawalBuilderIndex gloas).toNat ∧
      ∀ k < step.buildersVisited, ((before.nextWithdrawalBuilderIndex gloas).toNat + k) %
        (after.builders gloas).data.size ≠ i := by
  intro step
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, same⟩ := applySignedBlock_steps ok
  have computed := run.processedOk
  have result : run.processed = after := same.symm
  rw [result] at computed
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨startKept, startEq⟩ :=
    nextWithdrawalBuilderIndex_processBlock computed parentOk headedOk withdrawnOk
  have recorded : after.payloadExpectedWithdrawals = withdrawn.payloadExpectedWithdrawals := by
    obtain ⟨_, _, _, other, parentOk', headedOk', withdrawnOk', -, -, recorded⟩ :=
      payloadExpectedWithdrawals_processBlock gloas computed
    obtain rfl := Except.ok.inj (parentOk.symm.trans parentOk')
    obtain rfl := Except.ok.inj (headedOk.symm.trans headedOk')
    -- From Gloas, the withdrawals read no payload, so both runs give the same state.
    have irrelevant : ∀ one two : Until .glamsterdam fork (ExecutionPayload preset fork),
        one = two := fun _ _ => funext fun early => absurd early (Nat.not_lt.mpr gloas)
    rw [irrelevant other payload] at withdrawnOk'
    rwa [Except.ok.inj (withdrawnOk.symm.trans withdrawnOk')]
  have fullIff := isParentBlockFull_iff_of_processBlock computed parentOk headedOk
  -- The builder is still funded and withdrawable when the withdrawals run.
  have settled := (covered.headed parentOk headedOk).1
  have header : headed.builders = parented.builders ∧ headed.slot = parented.slot := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact ⟨rfl, rfl⟩
  have epoch : getCurrentEpoch headed = getCurrentEpoch before := by
    unfold getCurrentEpoch
    rw [header.2, (payloadInputs_processParentExecutionPayload parentOk).slot]
  have headedHolds : HoldsAtLeast headed gloas i builder := by
    have := holds.processParentExecutionPayload funded exited parentOk
    unfold HoldsAtLeast at this ⊢
    rwa [header.1]
  obtain ⟨balance, atLeast, found⟩ := headedHolds
  have member := (Array.getElem?_eq_some_iff.mp found).1
  have headedFit : (headed.builders gloas).data.size ≤ 2 ^ 40 := by rw [size]; exact buildersFit
  have index : i.toUInt64.toNat = i := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  -- After the withdrawals, the block keeps the builders.
  have rest : after.builders = withdrawn.builders := by
    rw [syncedFrame.builders, processOperations_builders gloas operatedOk, votedFrame.builders,
      processExecutionPayloadBid_builders gloas biddedOk]
  by_cases full : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (before.latestExecutionPayloadBid gloas).blockHash
  · -- On a full parent, the block runs its withdrawals and records them.
    have known := fullIff.mpr full
    obtain ⟨expected, expectedOk, -, charged⟩ :=
      processWithdrawals_recorded gloas known withdrawnOk
    have visits : step.buildersVisited = expected.processedBuildersSweepCount.toNat := by
      simp only [step, Step.buildersVisited, gloas, full, ↓reduceDIte, ↓reduceIte, parentOk,
        headedOk, expectedOk, bind, Except.bind]
    have list : step.chargedWithdrawals = expected.withdrawals.toList := by
      simp only [step, Step.chargedWithdrawals, capella, gloas, full, ↓reduceDIte, ↓reduceIte,
        recorded, charged]
    have inside : i.toUInt64.toNat < (headed.builders gloas).data.size := by
      rw [index]
      exact member
    obtain ⟨prior, swept, _, _, sweptOk, sub, owed, whole⟩ := getExpectedWithdrawals_builder gloas
      settled (Nat.le_trans grows validatorsFit) headedFit expectedOk inside
    have read : getBuilder headed gloas i.toUInt64 = .ok { builder with balance } :=
      getBuilder_eq_ok_iff.mpr (by rw [index]; exact found)
    -- An exited builder owes nothing, so no queued withdrawal takes from it.
    have untouched : withdrawnFrom prior (convertBuilderIndexToValidatorIndex i.toUInt64) = 0 := by
      have clear := settled.exitedClear i.toUInt64 { builder with balance }
        (by rw [index]; exact found) exited
      unfold pendingBuilderTotal at clear
      have parts := owedBy_append (index := i.toUInt64)
        ((headed.builderPendingWithdrawals gloas).data.toList.take
          expected.processedBuilderWithdrawalsCount.toNat)
        ((headed.builderPendingWithdrawals gloas).data.toList.drop
          expected.processedBuilderWithdrawalsCount.toNat)
      rw [List.take_append_drop] at parts
      omega
    by_cases named : ∃ withdrawal ∈ swept,
        withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex i.toUInt64
    · obtain ⟨withdrawal, listed, same, address, amount⟩ :=
        getBuildersSweepWithdrawals_pays_named headedFit sweptOk read untouched named
      refine .inl ⟨withdrawal, ?_, same, address, by rw [amount]; exact atLeast⟩
      rw [list]
      exact Array.mem_toList_iff.mpr (sub withdrawal listed)
    refine .inr ⟨?_, ?_, ?_⟩
    · -- No withdrawal of the block takes from the builder.
      have none : withdrawnFrom swept (convertBuilderIndexToValidatorIndex i.toUInt64) = 0 :=
        withdrawnFrom_eq_zero fun withdrawal listed same =>
          named ⟨withdrawal, Array.mem_toList_iff.mp listed, same⟩
      have lowered := processWithdrawals_builder gloas known withdrawnOk expectedOk
        (index := i.toUInt64) (by omega)
      rw [whole, withdrawnFrom_append, untouched, none, index, found] at lowered
      have others := congrArg (·[i]?) (processWithdrawals_builders_balanceOnly (gloas := gloas)
        withdrawnOk)
      simp only [Array.getElem?_map, found, Option.map_some] at others lowered
      obtain ⟨kept, keptRead, value⟩ := Option.map_eq_some_iff.mp lowered
      rw [keptRead, Option.map_some, Option.some.injEq] at others
      refine ⟨balance, atLeast, ?_⟩
      rw [rest, keptRead]
      have equal : kept.balance = balance := UInt64.toNat_inj.mp (by simpa using value)
      obtain ⟨_, _, _, _, _, _⟩ := kept
      simp only [Builder.mk.injEq] at others equal ⊢
      simp only [equal, others]
    · rw [startEq, visits, ← size, ← startKept]
      refine .inr ⟨fun some => getBuildersSweepWithdrawals_start sweptOk some, ?_⟩
      exact nextWithdrawalBuilderIndex_processWithdrawals known headedFit
        (Nat.lt_of_le_of_lt (Nat.zero_le _) member) expectedOk withdrawnOk
    · intro k visited reached
      rw [visits] at visited
      rw [← size, ← startKept, ← index] at reached
      have ready' : builder.withdrawableEpoch ≤ getCurrentEpoch headed := epoch ▸ ready
      exact named (getBuildersSweepWithdrawals_pays_visited headedFit sweptOk read
        ready' (UInt64.lt_of_lt_of_le funded atLeast) untouched visited reached)
  · -- On an empty parent, the block runs no withdrawal.
    have none : step.buildersVisited = 0 := by
      simp only [step, Step.buildersVisited, gloas, full, ↓reduceDIte, ↓reduceIte]
    have unknown : ∀ {capella : .shapella ≤ fork} {payload} {next : BeaconState preset fork},
        processWithdrawals headed capella payload = .ok next → next = headed := by
      intro _ _ _ stepped
      rcases (processWithdrawals_eq_ok_iff_of_le gloas).mp stepped with ⟨-, same⟩ | ⟨known, -⟩
      · exact same
      · exact absurd (fullIff.mp known) full
    refine .inr ⟨⟨balance, atLeast, by rw [rest, unknown withdrawnOk]; exact found⟩, ?_,
      fun k visited => by rw [none] at visited; omega⟩
    exact .inl ⟨none, by rw [startEq, unknown withdrawnOk, startKept]⟩

/-! ## A round of the sweep -/

/-- Along a run, the sweeps pay a builder, or their start has not passed it yet. -/
private theorem Run.pays_or_missed {gloas : .glamsterdam ≤ fork} {first : BeaconState preset fork}
    -- A positive payment quorum, two slots an epoch, and the debt invariant at the start.
    (positive : preset.PaymentQuorumPositive) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (covered : BuilderDebtCovered first gloas)
    -- Position `i` of the first registry holds the builder.
    {i : Nat} {builder : Builder} (found : (first.builders gloas).data[i]? = some builder)
    -- The builder has a balance and is withdrawable at the first state.
    (funded : 0 < builder.balance) (ready : builder.withdrawableEpoch ≤ getCurrentEpoch first) :
    -- A run from the first state, and the state at its end, inside the fork.
    ∀ {last : ForkedBeaconState preset}
      (run : Run config checks { fork, state := first } last)
      {state : BeaconState preset fork}, last = { fork, state } →
      state.validators.data.size ≤ 2 ^ 40 → (state.builders gloas).data.size ≤ 2 ^ 40 →
    -- A step of the run pays the builder.
    (∃ (x y : ForkedBeaconState preset)
      (pre : Run config checks { fork, state := first } x)
      (step : Step config checks x y) (post : Run config checks y last),
      run = (pre.snoc step).append post ∧ PaysBuilder step i builder) ∨
    -- Or the run keeps the builder and the invariant.
    HoldsAtLeast state gloas i builder ∧ BuilderDebtCovered state gloas ∧
      -- Then no sweep has visited a builder yet, or the start is inside the registry.
      ((run.stepList fun step => [step.buildersVisited]).sum = 0 ∨
      (state.nextWithdrawalBuilderIndex gloas).toNat < (state.builders gloas).data.size ∧
      -- The visits so far have not gone past the builder, on either side of the wrap.
      ((state.nextWithdrawalBuilderIndex gloas).toNat ≤ i →
        i - (state.nextWithdrawalBuilderIndex gloas).toNat +
          (run.stepList fun step => [step.buildersVisited]).sum + 1 ≤
            (state.builders gloas).data.size) ∧
      (i < (state.nextWithdrawalBuilderIndex gloas).toNat →
        i + (run.stepList fun step => [step.buildersVisited]).sum + 1 ≤
          (state.nextWithdrawalBuilderIndex gloas).toNat)) := by
  have exited : builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at ready
    exact getCurrentEpoch_ne_farFuture twoSlots first (Uint64.eq_of_le_max ready)
  intro last run
  induction run with
  | nil =>
    intro state same _ _
    cases same
    exact .inr ⟨⟨builder.balance, UInt64.le_refl _, found⟩, covered, .inl rfl⟩
  | @snoc middle last pre step ih =>
    intro state same validatorsFit buildersFit
    subst same
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    -- No step shrinks a registry, so both registries fit before the step too.
    have grows := step.chainStep.buildersGrowAcross gloas gloas
    have validatorsFit' := Nat.le_trans step.chainStep.registryGrows validatorsFit
    have buildersFit' := Nat.le_trans grows buildersFit
    rcases ih rfl validatorsFit' buildersFit' with ⟨x, y, start, paying, post, split, paid⟩ |
      ⟨holds, covered, gap⟩
    · exact .inl ⟨x, y, start, paying, post.snoc step, by rw [split]; rfl, paid⟩
    have ready' : builder.withdrawableEpoch ≤ getCurrentEpoch before :=
      UInt64.le_trans ready (currentEpoch_le_of_chainSteps pre.chainSteps)
    have position : i < (before.builders gloas).data.size := by
      obtain ⟨_, -, read⟩ := holds
      exact (Array.getElem?_eq_some_iff.mp read).1
    have moved : PaysBuilder step i builder ∨ HoldsAtLeast state gloas i builder ∧
        SweepMoves (before.nextWithdrawalBuilderIndex gloas).toNat step.buildersVisited
          (state.builders gloas).data.size (state.nextWithdrawalBuilderIndex gloas).toNat ∧
        ∀ k < step.buildersVisited, ((before.nextWithdrawalBuilderIndex gloas).toNat + k) %
          (state.builders gloas).data.size ≠ i := by
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
        have builders := advanceSlot_builders gloas advancedOk
        refine .inr ⟨?_, ?_, fun k visited => absurd visited (Nat.not_lt_zero _)⟩
        · unfold HoldsAtLeast at holds ⊢
          rwa [builders]
        · exact .inl ⟨rfl, by rw [nextWithdrawalBuilderIndex_advanceSlot advancedOk]⟩
      | block engine signed due ok =>
        exact Step.pays_or_missed covered validatorsFit buildersFit funded exited ready' holds
    have still : BuilderDebtCovered state gloas := by
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
        exact covered.advanceSlot positive advancedOk
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact covered.processBlock positive twoSlots validatorsFit buildersFit blockRun.processedOk
    rcases moved with paid | ⟨held, startEq, missed⟩
    · exact .inl ⟨_, _, pre, step, .nil, rfl, paid⟩
    refine .inr ⟨held, still, ?_⟩
    simp only [Run.stepList, List.sum_append, List.sum_singleton]
    dsimp only at grows position
    have room : 0 < (state.builders gloas).data.size := by omega
    rcases startEq with ⟨zero, same⟩ | ⟨started, moved⟩
    · rw [zero, same]
      omega
    rcases Nat.eq_zero_or_pos step.buildersVisited with zero | some
    · rw [zero, Nat.add_zero] at moved ⊢
      rcases gap with gap | ⟨inside, gap⟩
      · exact .inl gap
      · rw [Nat.mod_eq_of_lt (by omega)] at moved
        rw [moved]
        omega
    · refine .inr ⟨moved ▸ Nat.mod_lt _ room, ?_⟩
      rcases gap with gap | ⟨inside, gap⟩
      · rw [gap]
        exact sweepGap_step (size := (state.builders gloas).data.size) (by omega) (by omega)
          (started some) (Nat.le_refl _) moved missed
      · exact sweepGap_step gap position inside grows moved missed

/-- From Gloas, a round of the sweep pays a withdrawable builder at least its first balance. -/
theorem Run.builderSwept_of_round
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The builder debt invariant holds at the first state.
    (covered : BuilderDebtCovered first gloas)
    -- The registry of validators holds at most 2^40 entries at the last state.
    (validatorsFit : last.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries at the last state.
    (buildersFit : (last.builders gloas).data.size ≤ 2 ^ 40)
    -- Position `i` of the first registry holds the builder.
    {i : Nat} {builder : Builder} (found : (first.builders gloas).data[i]? = some builder)
    -- The builder has a balance.
    (funded : 0 < builder.balance)
    -- The builder is withdrawable at the first state.
    (ready : builder.withdrawableEpoch ≤ getCurrentEpoch first)
    -- The sweeps of the run visit at least as many builders as the last registry holds.
    (round : (last.builders gloas).data.size ≤
      (run.stepList fun step => [step.buildersVisited]).sum) :
    -- Some step of the run records a withdrawal of the builder for the next payload.
    ∃ (x y : ForkedBeaconState preset)
      (pre : Run config checks { fork, state := first } x)
      (step : Step config checks x y) (post : Run config checks y { fork, state := last }),
      run = (pre.snoc step).append post ∧ ∃ withdrawal ∈ step.chargedWithdrawals,
        -- It names the builder, with the builder flag set.
        withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex i.toUInt64 ∧
        -- It pays the address of the builder.
        withdrawal.address = builder.executionAddress ∧
        -- It pays at least the balance of the builder at the first state.
        builder.balance ≤ withdrawal.amount := by
  -- Before the payment only top-ups change the balance, so it stays at least the first one.
  rcases run.pays_or_missed positive twoSlots covered found funded ready rfl
    validatorsFit buildersFit with paid | ⟨held, -, none | ⟨inside, near, far⟩⟩
  · exact paid
  · obtain ⟨_, -, read⟩ := held
    have := (Array.getElem?_eq_some_iff.mp read).1
    omega
  · rcases Nat.lt_or_ge i (last.nextWithdrawalBuilderIndex gloas).toNat with before | after
    · have := far before
      omega
    · have := near after
      omega

/-! ## How many blocks suffice on the mainnet preset

[EIP-7732] puts queued builder withdrawals and partial withdrawals before the builder sweep.

With seven builders, a block on a full parent charges queued entries or visits builders, 7 in all.

On the minimal preset, 3 places less 2 for partial withdrawals leave 1 for the parent payment.

The Capella and Electra beacon chain specifications set `2^2` and `2^1` on minimal, §Presets.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#state-transition
-/

/-- Each visit uses at most one place, so the loop visits at least the lesser of its two limits. -/
private theorem getBuildersSweepWithdrawals_loop_le_processed
    -- The prior withdrawals, epoch, registry size and withdrawal limit.
    {gloas : .glamsterdam ≤ fork} {prior : Array Withdrawal} {epoch : Epoch}
    {count : Nat} {limit : UInt64} :
    -- The visits left, withdrawals so far, next withdrawal index, builder and visits so far.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : BuilderIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The loop succeeds.
    getBuildersSweepWithdrawals.loop state gloas prior epoch count limit visits withdrawals next
      index processed = .ok result →
    -- Only the visit limit or a full list of withdrawals can stop it.
    processed + min visits (limit.toNat - (prior.size + withdrawals.size)) ≤ result.processedCount
  | 0, _, _, _, _, _, computed => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | visits + 1, _, _, _, _, _, computed => by
    simp only [getBuildersSweepWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      dsimp only
      omega
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨_, _⟩, appended, _, _, rest⟩ := computed
      have bound := getBuildersSweepWithdrawals_loop_le_processed visits _ _ _ _ rest
      rw [appendWithdrawal_push appended, Array.size_push] at bound
      omega
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
      obtain ⟨_, _, rest⟩ := computed
      have bound := getBuildersSweepWithdrawals_loop_le_processed visits _ _ _ _ rest
      omega

/-- With seven builders, queued entries and visits together number at least seven. -/
private theorem getExpectedWithdrawals_queue_add_visits
    {gloas : .glamsterdam ≤ fork} {capella : .shapella ≤ fork}
    {s : BeaconState Preset.mainnet fork} {expected : ExpectedWithdrawals}
    (seven : 7 ≤ (s.builders gloas).data.size)
    (ok : getExpectedWithdrawals s capella = .ok expected) :
    7 ≤ (s.builderPendingWithdrawals gloas).data.size +
      expected.processedBuildersSweepCount.toNat := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- Read the checked count of the builder sweep, before the validator sweep.
  unfold getExpectedWithdrawals at ok
  simp only [gloas, electra, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    liftCount_ok_iff] at ok
  obtain ⟨⟨builders, _, _⟩, buildersOk, ⟨partials, _, _⟩, partialsOk, swept, sweptOk, _, _,
    _, _, _, _, _, ⟨-, counted⟩, _, _, rfl⟩ := ok
  -- Each withdrawal in the first part uses one entry of the queue.
  have queued : builders.size ≤ (s.builderPendingWithdrawals gloas).data.size := by
    unfold getBuilderWithdrawals at buildersOk
    simp only [bind_ok_iff, ensure_ok_iff] at buildersOk
    obtain ⟨_, _, _, _, loopOk⟩ := buildersOk
    obtain ⟨-, paid, front, pays⟩ := getBuilderWithdrawals_loop_front _ _ _ _ loopOk
    have size := congrArg List.length front
    simp only [List.length_append, Array.length_toList, Array.size_empty, Nat.zero_add,
      List.length_nil, pays.length_eq, List.length_take] at size
    omega
  -- The sweeps before the validator sweep share the places of a payload but one, 15 on mainnet.
  --
  -- The Capella beacon chain specification sets `2^4` on mainnet, §Presets, Execution.
  --
  -- Partial withdrawals take at most 8 of them.
  --
  -- The Electra beacon chain specification sets `2^3` on mainnet, §Presets, Withdrawals processing.
  have partialLimit : partials.size ≤ 8 := getPendingPartialWithdrawals_size_le partialsOk
  unfold getBuildersSweepWithdrawals at sweptOk
  simp only [bind_ok_iff, ensure_ok_iff] at sweptOk
  obtain ⟨limit, limitOk, _, _, loopOk⟩ := sweptOk
  have room : limit.toNat + 1 = 16 := room_of_subChecked limitOk
  have bound := getBuildersSweepWithdrawals_loop_le_processed _ _ _ _ _ loopOk
  simp only [Array.size_append, Array.size_empty, Nat.add_zero, Nat.zero_add] at bound
  change min (min _ 16384) _ ≤ _ at bound
  dsimp only
  rw [counted]
  omega

/-- With seven builders, a block on a full parent has seven queue entries or visits in all. -/
private theorem Step.seven_mul_onFullParent_le {gloas : .glamsterdam ≤ fork}
    {before after : BeaconState Preset.mainnet fork}
    (step : Step config checks { fork, state := before } { fork, state := after })
    (seven : 7 ≤ (after.builders gloas).data.size) :
    7 * step.onFullParent.toNat ≤ (before.builderPendingWithdrawals gloas).data.size +
      step.queuedBuilderWithdrawals.length + step.buildersVisited := by
  cases step with
  | slot => exact Nat.zero_le _
  | block engine signed due ok =>
    by_cases full : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash
    · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, withdrawnOk, -, -, -, -, -,
        size⟩ := processBlock_gloas_steps gloas run.processedOk
      have known := (isParentBlockFull_iff_of_processBlock run.processedOk parentOk headedOk).mpr
        full
      obtain ⟨expected, expectedOk, -⟩ := processWithdrawals_recorded gloas known withdrawnOk
      -- The header keeps the queue that the parent payload just extended.
      have queue : headed.builderPendingWithdrawals = parented.builderPendingWithdrawals := by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
        rfl
      rw [← size] at seven
      have bound := getExpectedWithdrawals_queue_add_visits seven expectedOk
      rw [queue] at bound
      simp only [Step.onFullParent, Step.queuedBuilderWithdrawals, Step.buildersVisited, gloas,
        full, ↓reduceDIte, ↓reduceIte, parentOk, headedOk, expectedOk, bind, Except.bind,
        List.length_drop, Array.length_toList, decide_true, Bool.toNat_true]
      omega
    · simp [Step.onFullParent, gloas, full]

/-- On the mainnet preset, each block on a full parent forces six builder visits, less queue costs.
-/
theorem Run.six_mul_fullParentCount_le_mainnet
    -- A run within one fork from Gloas on, with the mainnet preset.
    {gloas : .glamsterdam ≤ fork} {first last : BeaconState Preset.mainnet fork}
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The registry starts with at least seven builders.
    (seven : 7 ≤ (first.builders gloas).data.size) :
    -- Allow six visits per full parent, less the initial queue and 32 entries per boundary.
    --
    -- The last queue length also fits, since no block charged those entries.
    6 * run.fullParentCount + (last.builderPendingWithdrawals gloas).data.size ≤
      (run.stepList fun step => [step.buildersVisited]).sum +
        (first.builderPendingWithdrawals gloas).data.size +
        32 * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) := by
  generalize same : ({ fork, state := last } : ForkedBeaconState Preset.mainnet) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    simp [Run.fullParentCount, Run.stepList]
  | @snoc middle _ pre step ih =>
    subst same
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    have earlier := ih rfl
    -- The registry never shrinks, so the last step still has at least seven builders.
    have grows := buildersGrowAcross_of_chainSteps (pre.snoc step).chainSteps gloas gloas
    have visits := step.seven_mul_onFullParent_le (gloas := gloas) (Nat.le_trans seven grows)
    -- Count each dropped entry once, even if the same step also queued it.
    have queue := congrArg List.length (step.builderPendingWithdrawals_eq_drop (gloas := gloas))
    simp only [List.length_drop, List.length_append, Array.length_toList] at queue
    change _ = _ - 15 * step.onFullParent.toNat at queue
    -- Subtract at most one new parent payment from the seven places per full parent.
    --
    -- An epoch boundary releases the payments of at most one epoch, 32 slots on mainnet.
    --
    -- The Phase 0 beacon chain specification sets `2^5` on mainnet, §Presets, Time parameters.
    have added := step.queuedBuilderWithdrawals_length_le gloas
    change _ ≤ _ + 32 * _ at added
    -- The numbers of epoch boundaries add because the epoch never decreases.
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have finish := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    dsimp only at start finish
    simp only [Run.fullParentCount, Run.stepList, List.sum_append, List.sum_singleton]
    omega

/-- On mainnet with seven builders, enough blocks on full parents pay the builder's first balance.
-/
theorem Run.builderSwept_of_fullParentCount_mainnet
    -- A run within one fork from Gloas on, with the mainnet preset.
    {gloas : .glamsterdam ≤ fork} {first last : BeaconState Preset.mainnet fork}
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The registry starts with at least seven builders.
    (seven : 7 ≤ (first.builders gloas).data.size)
    -- The builder debt invariant holds at the first state.
    (covered : BuilderDebtCovered first gloas)
    -- The registry of validators holds at most 2^40 entries at the last state.
    (validatorsFit : last.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries at the last state.
    (buildersFit : (last.builders gloas).data.size ≤ 2 ^ 40)
    -- Position `i` of the first registry holds the builder.
    {i : Nat} {builder : Builder} (found : (first.builders gloas).data[i]? = some builder)
    -- The builder has a balance.
    (funded : 0 < builder.balance)
    -- The builder is withdrawable at the first state.
    (ready : builder.withdrawableEpoch ≤ getCurrentEpoch first)
    -- Six times the full parent count covers the last registry and the queue costs.
    (enough : (last.builders gloas).data.size + (first.builderPendingWithdrawals gloas).data.size +
      32 * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) ≤
        6 * run.fullParentCount) :
    -- Some step of the run records a withdrawal of the builder for the next payload.
    ∃ (x y : ForkedBeaconState Preset.mainnet)
      (pre : Run config checks { fork, state := first } x)
      (step : Step config checks x y) (post : Run config checks y { fork, state := last }),
      run = (pre.snoc step).append post ∧ ∃ withdrawal ∈ step.chargedWithdrawals,
        -- It names the builder, with the builder flag set.
        withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex i.toUInt64 ∧
        -- It pays the address of the builder.
        withdrawal.address = builder.executionAddress ∧
        -- It pays at least the balance of the builder at the first state.
        builder.balance ≤ withdrawal.amount := by
  apply run.builderSwept_of_round paymentQuorumPositive_presets.1 twoSlotsPerEpoch_presets.1
    covered validatorsFit buildersFit found funded ready
  have visits := run.six_mul_fullParentCount_le_mainnet seven
  omega

end EthLib.Consensus
