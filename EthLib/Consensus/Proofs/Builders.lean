module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Builders
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: builder indices and builder rules

Setting the flag bit turns a builder index into an index that names a builder.

No index below 2^40 names a builder, so below 2^40 a builder index gives a distinct index.

The Gloas beacon chain specification sets the flag to 2^40, §Constants, Index flags.

The other theorems state the rules on debts and bids, the payment quorum, exits and settling.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

/-- The flag is the single bit 40.

The Gloas beacon chain specification sets it to 2^40, §Constants, Index flags. -/
theorem toBitVec_BUILDER_INDEX_FLAG : BUILDER_INDEX_FLAG.toBitVec = BitVec.twoPow 64 40 := by
  rfl

/-- Bit 40 of an index below 2^40 is clear. -/
theorem getElem_forty_eq_false {index : UInt64} (small : index.toNat < 2 ^ 40) :
    index.toBitVec[40] = false := by
  have low : index.toBitVec.getLsbD 40 = false := by
    simpa [BitVec.getLsbD] using Nat.testBit_lt_two_pow small
  simpa using low

/-- Setting the flag gives an index that names a builder. -/
theorem isBuilderIndex_convertBuilderIndexToValidatorIndex (index : BuilderIndex) :
    isBuilderIndex (convertBuilderIndexToValidatorIndex index) = true := by
  simp only [isBuilderIndex, convertBuilderIndexToValidatorIndex, bne_iff_ne, ne_eq,
    ← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or, toBitVec_BUILDER_INDEX_FLAG]
  intro zero
  have := congrArg (·.getLsbD 40) zero
  simp at this

/-- A builder index whose bit 40 is clear comes back once the flag is set, then cleared. -/
theorem convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex_of_clear
    {index : BuilderIndex} (clear : index.toBitVec[40] = false) :
    convertValidatorIndexToBuilderIndex (convertBuilderIndexToValidatorIndex index) = index := by
  simp only [convertValidatorIndexToBuilderIndex, convertBuilderIndexToValidatorIndex,
    ← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    toBitVec_BUILDER_INDEX_FLAG]
  apply BitVec.eq_of_getLsbD_eq
  intro i inRange
  by_cases forty : i = 40
  · subst forty
    simp [clear]
  · simp [forty, inRange]

/-- A builder index below 2^40 comes back once the flag is set, then cleared. -/
theorem convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex
    {index : BuilderIndex} (small : index.toNat < 2 ^ 40) :
    convertValidatorIndexToBuilderIndex (convertBuilderIndexToValidatorIndex index) = index :=
  convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex_of_clear
    (getElem_forty_eq_false small)

/-- An index that names a builder comes back once the flag is cleared, then set. -/
theorem convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex
    {index : ValidatorIndex} (builder : isBuilderIndex index = true) :
    convertBuilderIndexToValidatorIndex (convertValidatorIndexToBuilderIndex index) = index := by
  simp only [isBuilderIndex, convertValidatorIndexToBuilderIndex,
    convertBuilderIndexToValidatorIndex, bne_iff_ne, ne_eq, ← UInt64.toBitVec_inj,
    UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    toBitVec_BUILDER_INDEX_FLAG] at *
  apply BitVec.eq_of_getLsbD_eq
  intro i inRange
  by_cases forty : i = 40
  · subst forty
    cases bit : index.toBitVec[40]
    · -- A clear bit 40 would make the flag test zero.
      refine absurd ?_ builder
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      by_cases same : j = 40
      · subst same
        simp [bit]
      · simp [Ne.symm same]
    · simp [bit]
  · simp [forty, inRange]

/-- No index below 2^40 names a builder. -/
theorem isBuilderIndex_eq_false_of_lt {index : ValidatorIndex} (small : index.toNat < 2 ^ 40) :
    isBuilderIndex index = false := by
  simp only [isBuilderIndex, bne_eq_false_iff_eq, ← UInt64.toBitVec_inj, UInt64.toBitVec_and,
    toBitVec_BUILDER_INDEX_FLAG]
  apply BitVec.eq_of_getLsbD_eq
  intro i inRange
  by_cases forty : i = 40
  · subst forty
    simp [getElem_forty_eq_false small]
  · simp [forty, inRange]

/-- Below 2^40, two builder indices give the same index exactly when they are equal. -/
theorem convertBuilderIndexToValidatorIndex_inj {first second : BuilderIndex}
    (one : first.toNat < 2 ^ 40) (two : second.toNat < 2 ^ 40) :
    convertBuilderIndexToValidatorIndex first = convertBuilderIndexToValidatorIndex second ↔
      first = second := by
  constructor
  · intro same
    rw [← convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex one, same,
      convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex two]
  · intro same
    rw [same]

/-- An index below 2^40 is the index of no builder. -/
theorem ne_convertBuilderIndexToValidatorIndex_of_lt {named : ValidatorIndex}
    (small : named.toNat < 2 ^ 40) (index : BuilderIndex) :
    named ≠ convertBuilderIndexToValidatorIndex index := by
  intro same
  have flag := isBuilderIndex_convertBuilderIndexToValidatorIndex index
  rw [← same, isBuilderIndex_eq_false_of_lt small] at flag
  cases flag

/-- An index that names a builder clears to a builder index below 2^40 exactly when it is its index.
-/
theorem convertValidatorIndexToBuilderIndex_eq_iff {named : ValidatorIndex} {index : BuilderIndex}
    (builder : isBuilderIndex named = true) (small : index.toNat < 2 ^ 40) :
    convertValidatorIndexToBuilderIndex named = index ↔
      named = convertBuilderIndexToValidatorIndex index := by
  constructor
  · intro same
    rw [← same, convertBuilderIndexToValidatorIndex_convertValidatorIndexToBuilderIndex builder]
  · intro same
    rw [same, convertValidatorIndexToBuilderIndex_convertBuilderIndexToValidatorIndex small]

/-- The registry limit of both presets is 2^40.

The Phase 0 beacon chain specification sets it, §Presets, State list lengths.

The minimal Phase 0 preset sets the same value. -/
theorem registryLimit_presets :
    Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 ∧
      Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by
  decide

variable {preset : Preset} {fork : Base.Fork}

/-- No validator of a registry within a limit of at most 2^40 has an index that names a builder.
-/
theorem isBuilderIndex_eq_false_of_registry {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (limit : preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40)
    {index : ValidatorIndex} (member : index.toNat < state.validators.data.size) :
    isBuilderIndex index = false :=
  isBuilderIndex_eq_false_of_lt (Nat.lt_of_lt_of_le member (Nat.le_trans within limit))

/-- The lookup returns a builder exactly when it is the one at its index of the registry. -/
theorem getBuilder_eq_ok_iff {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {builder : Builder} :
    getBuilder state gloas index = .ok builder ↔
      (state.builders gloas).data[index.toNat]? = some builder := by
  unfold getBuilder
  split <;> simp_all

/-- What a builder owes succeeds exactly when its sum is below 2^64, and then it is that sum. -/
theorem getPendingBalanceToWithdrawForBuilder_ok_iff {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {amount : Gwei} :
    getPendingBalanceToWithdrawForBuilder state gloas index = .ok amount ↔
      pendingBuilderTotal state gloas index < 2 ^ 64 ∧
        amount.toNat = pendingBuilderTotal state gloas index := by
  unfold getPendingBalanceToWithdrawForBuilder
  dsimp only
  split
  · rename_i sum converted
    have value := Uint64.ofNat?_eq_some_iff.mp converted
    simp only [pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨value ▸ sum.toNat_lt, value.symm⟩
    · rintro ⟨-, same⟩
      exact UInt64.toNat_inj.mp (same.trans value).symm
  · rename_i converted
    have := Uint64.ofNat?_eq_none_iff.mp (Option.eq_none_iff_forall_ne_some.mpr converted)
    simp only [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, reduceCtorEq, false_iff,
      not_and]
    omega

/-- A builder can cover a bid exactly when its balance holds the bid, its debt and the minimum.

The minimum is the minimum deposit. -/
theorem canBuilderCoverBid_eq_ok_true_iff {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {bidAmount : Gwei} :
    canBuilderCoverBid state gloas index bidAmount = .ok true ↔
      ∃ builder pending, getBuilder state gloas index = .ok builder ∧
        getPendingBalanceToWithdrawForBuilder state gloas index = .ok pending ∧
        preset.MIN_DEPOSIT_AMOUNT.toNat + pending.toNat + bidAmount.toNat ≤
          builder.balance.toNat := by
  simp only [canBuilderCoverBid, bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff]
  constructor
  · rintro ⟨builder, found, pending, owed, minBalance, ⟨_, sum⟩, covered⟩
    refine ⟨builder, pending, found, owed, ?_⟩
    split at covered
    · cases covered
    · rename_i enough
      simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at covered
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at enough
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ enough] at covered
      omega
  · rintro ⟨builder, pending, found, owed, enough⟩
    have bound := builder.balance.toNat_lt
    refine ⟨builder, found, pending, owed, preset.MIN_DEPOSIT_AMOUNT + pending,
      ⟨by omega, ?_⟩, ?_⟩
    · exact toNat_add_of_lt (by omega)
    have sum : (preset.MIN_DEPOSIT_AMOUNT + pending).toNat =
        preset.MIN_DEPOSIT_AMOUNT.toNat + pending.toNat :=
      toNat_add_of_lt (by omega)
    have fits : preset.MIN_DEPOSIT_AMOUNT + pending ≤ builder.balance := by
      rw [UInt64.le_iff_toNat_le, sum]
      omega
    simp only [UInt64.not_lt.mpr fits, ite_false]
    simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq]
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ fits, sum]
    omega

/-- The cover check of a builder that the lookup finds, as a closed form.

It fails on a debt of 2^64 or more, or on a debt plus the minimum deposit of 2^64 or more.

Otherwise it says whether the balance holds the bid, the debt and the minimum deposit. -/
theorem canBuilderCoverBid_eq_of_getBuilder {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {amount : Gwei} {builder : Builder}
    (found : getBuilder state gloas index = .ok builder) :
    canBuilderCoverBid state gloas index amount =
      let debt := pendingBuilderTotal state gloas index
      let minBalance := preset.MIN_DEPOSIT_AMOUNT.toNat + debt
      if 2 ^ 64 ≤ debt then .error (.balanceOverflow debt)
      else if 2 ^ 64 ≤ minBalance then .error (.arith .overflow)
      else .ok (decide (minBalance + amount.toNat ≤ builder.balance.toNat)) := by
  dsimp only
  by_cases debtOver : 2 ^ 64 ≤ pendingBuilderTotal state gloas index
  · have none := Uint64.ofNat?_eq_none_iff.mpr debtOver
    have pending : getPendingBalanceToWithdrawForBuilder state gloas index =
        .error (.balanceOverflow (pendingBuilderTotal state gloas index)) := by
      unfold getPendingBalanceToWithdrawForBuilder
      dsimp only
      rw [none]
      rfl
    simp only [canBuilderCoverBid, found, pending, bind, Except.bind, debtOver, ↓reduceIte]
  have debtFits := Nat.lt_of_not_ge debtOver
  obtain ⟨debt, debtNat⟩ := Uint64.exists_toNat_eq debtFits
  have pending := getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨debtFits, debtNat⟩
  by_cases sumOver :
      2 ^ 64 ≤ preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index
  · have over : ¬ preset.MIN_DEPOSIT_AMOUNT.toNat + debt.toNat < 2 ^ 64 := by omega
    simp only [canBuilderCoverBid, found, pending, bind, Except.bind, liftArith, Uint64.addChecked,
      over, debtOver, sumOver, ↓reduceIte, Except.mapError]
  have sumFits : preset.MIN_DEPOSIT_AMOUNT.toNat + debt.toNat < 2 ^ 64 := by omega
  have sum := Uint64.addChecked_of_lt sumFits
  have sumNat := Uint64.toNat_add_of_lt sumFits
  simp only [canBuilderCoverBid, found, pending, bind, Except.bind, liftArith, sum, Except.mapError,
    debtOver, sumOver, ↓reduceIte, pure, Except.pure]
  by_cases low : builder.balance < preset.MIN_DEPOSIT_AMOUNT + debt
  · have lowNat := UInt64.lt_iff_toNat_lt.mp low
    rw [sumNat, debtNat] at lowNat
    have insufficient : ¬ preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
        amount.toNat ≤ builder.balance.toNat := by omega
    simp only [low, ↓reduceIte, insufficient, decide_false]
  · have enough := UInt64.not_lt.mp low
    have remaining :
        (builder.balance - (preset.MIN_DEPOSIT_AMOUNT + debt)).toNat =
          builder.balance.toNat - (preset.MIN_DEPOSIT_AMOUNT.toNat +
            pendingBuilderTotal state gloas index) := by
      rw [UInt64.toNat_sub_of_le _ _ enough, sumNat, debtNat]
    have covers : (amount ≤ builder.balance - (preset.MIN_DEPOSIT_AMOUNT + debt)) ↔
        preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
          amount.toNat ≤ builder.balance.toNat := by
      rw [UInt64.le_iff_toNat_le, remaining]
      have enoughNat := UInt64.le_iff_toNat_le.mp enough
      rw [sumNat, debtNat] at enoughNat
      omega
    simp only [low, ↓reduceIte, covers]

/-- The cover check fails exactly when the lookup fails or the debt plus the minimum overflows.

The minimum is the minimum deposit, and the sum overflows at 2^64 or more.

A debt of 2^64 or more fails first, but the sum then reaches 2^64 as well. -/
theorem canBuilderCoverBid_eq_error_iff {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {bidAmount : Gwei} :
    (∃ error, canBuilderCoverBid state gloas index bidAmount = .error error) ↔
      (∃ error, getBuilder state gloas index = .error error) ∨
        2 ^ 64 ≤ preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index := by
  cases found : getBuilder state gloas index with
  | error error =>
    have failed : canBuilderCoverBid state gloas index bidAmount = .error error := by
      simp only [canBuilderCoverBid, found, bind, Except.bind]
    simp only [failed, Except.error.injEq, exists_eq', true_or]
  | ok builder =>
    rw [canBuilderCoverBid_eq_of_getBuilder found]
    dsimp only
    simp only [reduceCtorEq, exists_false, false_or]
    split
    · simp only [Except.error.injEq, exists_eq', true_iff]
      omega
    split
    · simp only [Except.error.injEq, exists_eq', true_iff]
      assumption
    · simp only [reduceCtorEq, exists_false, false_iff, Nat.not_le]
      omega

/-- The cover check returns false exactly when the builder exists and its balance falls short.

The debt plus the minimum deposit is below 2^64, and the balance is below that sum plus the bid. -/
theorem canBuilderCoverBid_eq_ok_false_iff {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {bidAmount : Gwei} :
    canBuilderCoverBid state gloas index bidAmount = .ok false ↔
      ∃ builder, getBuilder state gloas index = .ok builder ∧
        preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index < 2 ^ 64 ∧
        builder.balance.toNat <
          preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
            bidAmount.toNat := by
  cases found : getBuilder state gloas index with
  | error error =>
    simp only [canBuilderCoverBid, found, bind, Except.bind, reduceCtorEq, false_and,
      exists_false]
  | ok builder =>
    rw [canBuilderCoverBid_eq_of_getBuilder found]
    dsimp only
    simp only [Except.ok.injEq, exists_eq_left']
    split
    · simp only [reduceCtorEq, false_iff, not_and, Nat.not_lt]
      omega
    split
    · simp only [reduceCtorEq, false_iff, not_and, Nat.not_lt]
      omega
    · simp only [Except.ok.injEq, decide_eq_false_iff_not, Nat.not_le]
      omega

/-- A preset whose payment quorum is at least one gwei on every state.

Every total active balance is at least one effective balance increment.

So the quorum is at least the share of one slot in that increment, times six, divided by ten.

Each division rounds down, so the preset needs that share, times six, to be at least ten. -/
abbrev Preset.PaymentQuorumPositive (preset : Preset) : Prop :=
  BUILDER_PAYMENT_THRESHOLD_DENOMINATOR.toNat ≤
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.SLOTS_PER_EPOCH.toNat *
      BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat

/-- The mainnet and minimal presets have a payment quorum of at least one gwei. -/
theorem paymentQuorumPositive_presets :
    Preset.mainnet.PaymentQuorumPositive ∧ Preset.minimal.PaymentQuorumPositive := by
  decide

/-- On a preset with this property, every quorum that is computed is at least one gwei.

So a payment of zero weight, which no attester voted for, is never released. -/
theorem getBuilderPaymentQuorumThreshold_pos {state : BeaconState preset fork}
    (positive : preset.PaymentQuorumPositive) {quorum : Gwei}
    (computed : getBuilderPaymentQuorumThreshold state = .ok quorum) : 0 < quorum := by
  simp only [getBuilderPaymentQuorumThreshold, bind_ok_iff, liftArith, mapError_ok_iff,
    mulChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨total, totalOk, product, ⟨-, productIs⟩, rfl⟩ := computed
  have least := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
  -- The share of one slot in the total is at least its share in one increment.
  have share : preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (total / preset.SLOTS_PER_EPOCH).toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_div_right least
  have enough : BUILDER_PAYMENT_THRESHOLD_DENOMINATOR.toNat ≤ product.toNat := by
    rw [productIs]
    exact Nat.le_trans positive (Nat.mul_le_mul_right _ share)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div]
  have ten : BUILDER_PAYMENT_THRESHOLD_DENOMINATOR.toNat = 10 := rfl
  rw [ten] at enough ⊢
  simp only [UInt64.toNat_zero]
  omega

/-- With a payment quorum of at least one gwei, an epoch has at least one slot.

Twice its slots then fit in 64 bits. -/
theorem Preset.PaymentQuorumPositive.slotsPerEpoch_bounds
    (positive : preset.PaymentQuorumPositive) :
    1 ≤ preset.SLOTS_PER_EPOCH.toNat ∧ 2 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have share : 10 ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.SLOTS_PER_EPOCH.toNat * 6 :=
    positive
  have := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
  · simp [zero] at share
  · have := Nat.div_mul_le_self preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      preset.SLOTS_PER_EPOCH.toNat
    have two : 2 ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      omega
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat two
    omega

/-- The quorum of a payment is computed exactly when the total active balance and a product are. -/
theorem getBuilderPaymentQuorumThreshold_eq_ok_iff {state : BeaconState preset fork}
    {quorum : Gwei} :
    -- The quorum of the state is `quorum` exactly when the three facts below hold.
    getBuilderPaymentQuorumThreshold state = .ok quorum ↔
      -- The total active balance `T` is computed.
      ∃ total, getTotalActiveBalance state = .ok total ∧
        -- The share of one slot `floor(T / SLOTS_PER_EPOCH)` times the numerator is below `2 ^ 64`.
        (total / preset.SLOTS_PER_EPOCH).toNat * BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat <
          2 ^ 64 ∧
        -- The quorum is that product over the denominator, rounded down.
        quorum = total / preset.SLOTS_PER_EPOCH * BUILDER_PAYMENT_THRESHOLD_NUMERATOR /
          BUILDER_PAYMENT_THRESHOLD_DENOMINATOR := by
  simp only [getBuilderPaymentQuorumThreshold, bind_ok_iff, liftArith, mapError_ok_iff,
    mulChecked_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, found, product, ⟨fits, is⟩, rfl⟩
    refine ⟨total, found, fits, ?_⟩
    rw [show product = total / preset.SLOTS_PER_EPOCH * BUILDER_PAYMENT_THRESHOLD_NUMERATOR from
      UInt64.toNat_inj.mp (by rw [is, UInt64.toNat_mul, Nat.mod_eq_of_lt fits])]
  · rintro ⟨total, found, fits, rfl⟩
    exact ⟨total, found, _, ⟨fits, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]⟩, rfl⟩

/-- With at least six slots in an epoch, the quorum of a payment never overflows.

It is then six tenths of the active balance of one slot, each division rounded down. -/
theorem getBuilderPaymentQuorumThreshold_of_total {state : BeaconState preset fork}
    {total : Gwei} (computed : getTotalActiveBalance state = .ok total)
    (slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    getBuilderPaymentQuorumThreshold state =
      .ok (total / preset.SLOTS_PER_EPOCH * BUILDER_PAYMENT_THRESHOLD_NUMERATOR /
        BUILDER_PAYMENT_THRESHOLD_DENOMINATOR) := by
  have fits :
      total.toNat / preset.SLOTS_PER_EPOCH.toNat * BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat <
        2 ^ 64 := by
    have bound := total.toNat_lt
    have six : BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat = 6 := rfl
    rw [six]
    have : total.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ total.toNat / 6 :=
      Nat.div_le_div_left slots (by decide)
    omega
  rw [getBuilderPaymentQuorumThreshold_eq_ok_iff]
  exact ⟨total, computed, fits, rfl⟩

/-- A builder that is set is set in the registry. -/
theorem setBuilder_ok {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {builder : Builder}
    (set : state.setBuilder gloas index builder = .ok after) :
    ∃ inside, after = state.putBuilder gloas index.toNat inside builder := by
  unfold BeaconState.setBuilder at set
  split at set
  · rename_i inside
    cases set
    exact ⟨inside, rfl⟩
  · cases set

/-- A builder that starts to exit may withdraw the delay after the current epoch. -/
theorem getBuilder_initiateBuilderExit {config : Config} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (computed : initiateBuilderExit config state gloas index = .ok after) :
    ∃ builder withdrawableEpoch, getBuilder state gloas index = .ok builder ∧
      withdrawableEpoch.toNat =
        (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ∧
      getBuilder after gloas index = .ok { builder with withdrawableEpoch } := by
  simp only [initiateBuilderExit, bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff]
    at computed
  obtain ⟨builder, found, withdrawableEpoch, ⟨_, sum⟩, set⟩ := computed
  refine ⟨builder, withdrawableEpoch, found, sum, ?_⟩
  obtain ⟨inside, rfl⟩ := setBuilder_ok set
  simp [getBuilder, BeaconState.putBuilder, inside]

/-- A builder exit succeeds exactly when the index names a builder and the epoch fits. -/
@[simp] theorem getCurrentEpoch_removeBuilderPqRegistration (state : BeaconState preset fork)
    (pubkey : Cryptography.Bls.BLSPubkey) :
    getCurrentEpoch (removeBuilderPqRegistration state pubkey) = getCurrentEpoch state := rfl

/-- Removing a PQ registration of a builder keeps the registry of builders. -/
@[simp] theorem builders_removeBuilderPqRegistration (state : BeaconState preset fork)
    (pubkey : Cryptography.Bls.BLSPubkey) :
    (removeBuilderPqRegistration state pubkey).builders = state.builders := rfl

/-- A builder exit succeeds exactly when the index names a builder and the epoch fits.

The epoch is the current epoch plus the delay, and must be below `2^64`.

The state then holds that builder with that withdrawable epoch.

From Heze the PQ registration of its key goes, and nothing else changes. -/
theorem initiateBuilderExit_eq_ok_iff {config : Config} {state after : BeaconState preset fork}
    -- The fork is Gloas or later, so the state holds the registry of builders of EIP-7732.
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} :
    -- The exit of the builder at `index` gives `after` exactly when the three facts below hold.
    initiateBuilderExit config state gloas index = .ok after ↔
      -- The index names a builder of the registry.
      ∃ inside : index.toNat < (state.builders gloas).data.size,
        -- The current epoch plus the withdrawability delay is below `2 ^ 64`.
        (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 ∧
          -- In `after`, that sum is the builder's withdrawable epoch, and its PQ registration goes.
          after = (removeBuilderPqRegistration state
              (state.builders gloas).data[index.toNat].pubkey).putBuilder gloas index.toNat inside
            { (state.builders gloas).data[index.toNat] with
              withdrawableEpoch :=
                getCurrentEpoch state + config.MIN_BUILDER_WITHDRAWABILITY_DELAY } := by
  unfold initiateBuilderExit getBuilder BeaconState.setBuilder
  simp only [getCurrentEpoch_removeBuilderPqRegistration, builders_removeBuilderPqRegistration]
  by_cases inside : index.toNat < (state.builders gloas).data.size
  · simp only [inside, Array.getElem?_eq_getElem, bind_ok_iff, liftArith, mapError_ok_iff,
      addChecked, exists_true_left]
    by_cases fits :
        (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
    · simp [fits, eq_comm]
    · simp [fits]
  · simp [inside, bind, Except.bind]

/-- A builder exit at an index past the registry fails with that index. -/
theorem initiateBuilderExit_eq_error_of_le {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (outside : (state.builders gloas).data.size ≤ index.toNat) :
    initiateBuilderExit config state gloas index = .error (.builderIndexOutOfRange index) := by
  simp [initiateBuilderExit, getBuilder, Array.getElem?_eq_none outside, bind, Except.bind]

/-- A builder exit whose epoch reaches `2^64` fails with an overflow. -/
theorem initiateBuilderExit_eq_error_of_overflow {config : Config}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (inside : index.toNat < (state.builders gloas).data.size)
    (overflows :
      2 ^ 64 ≤ (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat) :
    initiateBuilderExit config state gloas index = .error (.arith .overflow) := by
  simp [initiateBuilderExit, getBuilder, inside, addChecked, Nat.not_lt.mpr overflows, liftArith,
    bind, Except.bind, Except.mapError]

/-- With at least two slots in an epoch and a delay of at most `2^63`, the epoch of an exit fits.

The current epoch is then below `2^63`. -/
theorem getCurrentEpoch_add_builderWithdrawabilityDelay_lt {config : Config}
    {state : BeaconState preset fork}
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ≤ 2 ^ 63) :
    (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  -- The current epoch is at most the slot over two.
  have half : (getCurrentEpoch state).toNat ≤ state.slot.toNat / 2 := by
    rw [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_left slots (by decide)
  have := state.slot.toNat_lt
  omega

/-- With the mainnet preset and configuration, a builder of the registry can always exit. -/
theorem initiateBuilderExit_mainnet {state : BeaconState .mainnet fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (inside : index.toNat < (state.builders gloas).data.size) :
    ∃ after, initiateBuilderExit .mainnet state gloas index = .ok after :=
  ⟨_, initiateBuilderExit_eq_ok_iff.mpr
    ⟨inside, getCurrentEpoch_add_builderWithdrawabilityDelay_lt (by decide) (by decide), rfl⟩⟩

/-- With the minimal preset and configuration, a builder of the registry can always exit. -/
theorem initiateBuilderExit_minimal {state : BeaconState .minimal fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (inside : index.toNat < (state.builders gloas).data.size) :
    ∃ after, initiateBuilderExit .minimal state gloas index = .ok after :=
  ⟨_, initiateBuilderExit_eq_ok_iff.mpr
    ⟨inside, getCurrentEpoch_add_builderWithdrawabilityDelay_lt (by decide) (by decide), rfl⟩⟩

/-- Setting a builder keeps the slot. -/
theorem setBuilder_slot {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {builder : Builder}
    (set : state.setBuilder gloas index builder = .ok after) : after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := setBuilder_ok set
  rfl

/-- A builder that starts to exit is no longer active.

The exception is a withdrawable epoch equal to the far future. -/
theorem isActiveBuilder_initiateBuilderExit {config : Config}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (computed : initiateBuilderExit config state gloas index = .ok after)
    (early : (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    isActiveBuilder after gloas index = .ok false := by
  obtain ⟨builder, withdrawableEpoch, _, sum, exited⟩ := getBuilder_initiateBuilderExit computed
  have far : withdrawableEpoch ≠ FAR_FUTURE_EPOCH := by
    intro same
    rw [same] at sum
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  simp [isActiveBuilder, exited, bind, Except.bind, pure, Except.pure, far]

/-- Settling a payment empties its position and queues its withdrawal if its amount is positive. -/
theorem settleBuilderPayment_spec {state after : BeaconState preset fork}
    -- The fork is Gloas or later, so the state holds the builder payments of EIP-7732.
    {gloas : .glamsterdam ≤ fork} {paymentIndex : UInt64}
    -- Settling the payment at `paymentIndex` succeeds with the state `after`.
    (computed : settleBuilderPayment state gloas paymentIndex = .ok after) :
    -- The position is one of the `2 * SLOTS_PER_EPOCH` pending payments.
    ∃ inRange : paymentIndex.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat,
      -- In `after`, that position holds the payment of no bid, and the other payments stay.
      after.builderPendingPayments gloas =
          (state.builderPendingPayments gloas).set paymentIndex.toNat .empty inRange ∧
        -- Its withdrawal joins the end of the builder withdrawals when its amount is positive.
        (after.builderPendingWithdrawals gloas).data.toList =
          (state.builderPendingWithdrawals gloas).data.toList ++
            let payment := (state.builderPendingPayments gloas)[paymentIndex.toNat]
            if 0 < payment.withdrawal.amount then [payment.withdrawal] else [] := by
  unfold settleBuilderPayment at computed
  split at computed
  · rename_i inRange
    cases computed
    refine ⟨inRange, rfl, ?_⟩
    split <;> simp_all
  · cases computed

/-- Settling a payment again at the same position leaves the settled state as it is. -/
theorem settleBuilderPayment_idem {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {paymentIndex : UInt64}
    (computed : settleBuilderPayment state gloas paymentIndex = .ok after) :
    settleBuilderPayment after gloas paymentIndex = .ok after := by
  unfold settleBuilderPayment at computed
  split at computed
  · rename_i inRange
    cases computed
    -- The second write of the empty payment changes nothing.
    have twice : ((state.builderPendingPayments gloas).set paymentIndex.toNat .empty
        inRange).set paymentIndex.toNat .empty inRange =
        (state.builderPendingPayments gloas).set paymentIndex.toNat .empty inRange :=
      Serialization.Ssz.RootedVector.ext (by simp)
    unfold settleBuilderPayment
    rw [dite_eq_left inRange]
    simp only [twice]
    simp [BuilderPendingPayment.empty]
  · cases computed

/-- The sum owed after one entry of a list is replaced. -/
theorem owedBy_set {index : BuilderIndex} :
    ∀ {withdrawals : List BuilderPendingWithdrawal} {k : Nat} (inRange : k < withdrawals.length)
      (entry : BuilderPendingWithdrawal),
      owedBy index (withdrawals.set k entry) + owedBy index [withdrawals[k]] =
        owedBy index withdrawals + owedBy index [entry]
  | [], _, inRange, _ => absurd inRange (Nat.not_lt_zero _)
  | first :: rest, 0, _, entry => by
    simp [owedBy]
    omega
  | first :: rest, k + 1, inRange, entry => by
    have step :=
      owedBy_set (index := index) (withdrawals := rest) (k := k) (by simpa using inRange) entry
    simp only [owedBy, List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ,
      List.map_nil, List.sum_nil] at step ⊢
    omega

/-- What a builder owes in two lists is the sum of what it owes in each. -/
theorem owedBy_append {index : BuilderIndex}
    (first second : List BuilderPendingWithdrawal) :
    owedBy index (first ++ second) = owedBy index first + owedBy index second := by
  simp [owedBy]

/-- A queued withdrawal is part of what its builder owes. -/
theorem amount_le_owedBy : ∀ {queue : List BuilderPendingWithdrawal}
    {pending : BuilderPendingWithdrawal}, pending ∈ queue →
    pending.amount.toNat ≤ owedBy pending.builderIndex queue
  | [], _, member => absurd member List.not_mem_nil
  | first :: rest, pending, member => by
    rcases List.mem_cons.mp member with rfl | member
    · simp [owedBy]
    · have := amount_le_owedBy member
      simp only [owedBy, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- What a builder owes in the payments that pass a filter is at most what it owes in all of them.
-/
theorem owedBy_filter_le {index : BuilderIndex} {keep : BuilderPendingPayment → Bool}
    (payments : List BuilderPendingPayment) :
    owedBy index ((payments.filter keep).map (·.withdrawal)) ≤
      owedBy index (payments.map (·.withdrawal)) := by
  induction payments with
  | nil => simp [owedBy]
  | cons first rest step =>
    cases kept : keep first <;> simp [owedBy, kept] at step ⊢ <;> omega

/-- What a builder owes in the payments that pass a filter, plus one that fails it, is bounded.

The bound is what it owes in all of them. -/
theorem owedBy_filter_add_le {index : BuilderIndex} {keep : BuilderPendingPayment → Bool} :
    ∀ {payments : List BuilderPendingPayment} {k : Nat} (inside : k < payments.length),
      keep payments[k] = false →
      owedBy index ((payments.filter keep).map (·.withdrawal)) +
          owedBy index [payments[k].withdrawal] ≤
        owedBy index (payments.map (·.withdrawal))
  | [], _, inside, _ => absurd inside (Nat.not_lt_zero _)
  | first :: rest, 0, _, dropped => by
    have := owedBy_filter_le (index := index) (keep := keep) rest
    simp only [List.getElem_cons_zero] at dropped
    simp [dropped, owedBy] at this ⊢
    omega
  | first :: rest, k + 1, inside, dropped => by
    have step := owedBy_filter_add_le (index := index) (keep := keep) (payments := rest) (k := k)
      (by simpa using inside) (by simpa using dropped)
    simp only [List.getElem_cons_succ] at step ⊢
    cases kept : keep first <;> simp [owedBy, kept] at step ⊢ <;> omega

/-- Settling a payment keeps what each builder owes.

The amount moves from the payment to the queue of withdrawals, and the empty payment owes nothing.
-/
theorem pendingBuilderTotal_settleBuilderPayment {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {paymentIndex : UInt64}
    (computed : settleBuilderPayment state gloas paymentIndex = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index = pendingBuilderTotal state gloas index := by
  obtain ⟨inRange, payments, withdrawals⟩ := settleBuilderPayment_spec computed
  have moved := owedBy_set (index := index)
    (withdrawals := (state.builderPendingPayments gloas).elements.toList.map (·.withdrawal))
    (k := paymentIndex.toNat) (by simpa using inRange) BuilderPendingPayment.empty.withdrawal
  have empty : owedBy index [BuilderPendingPayment.empty.withdrawal] = 0 := by
    simp [owedBy, BuilderPendingPayment.empty]
  have amount : owedBy index
      [(state.builderPendingPayments gloas)[paymentIndex.toNat].withdrawal] =
      owedBy index
        (if 0 < (state.builderPendingPayments gloas)[paymentIndex.toNat].withdrawal.amount then
          [(state.builderPendingPayments gloas)[paymentIndex.toNat].withdrawal] else []) := by
    split
    · rfl
    · rename_i positive
      have zero : (state.builderPendingPayments gloas)[paymentIndex.toNat].withdrawal.amount.toNat =
          0 := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at positive
        omega
      simp [owedBy, zero]
  -- A read of the rooted payments is a read of their elements.
  have read : (state.builderPendingPayments gloas)[paymentIndex.toNat] =
      (state.builderPendingPayments gloas).elements[paymentIndex.toNat] := rfl
  simp only [List.getElem_map, Vector.getElem_toList, empty, Nat.add_zero] at moved
  unfold pendingBuilderTotal
  rw [withdrawals, payments, RootedVector.elements_set, Vector.toList_set, List.map_set]
  simp only [owedBy, List.map_append, List.sum_append, read] at moved amount ⊢
  omega

/-! ## The keys of the builders -/

/-- From Gloas, each builder holds what the layout of the fork gives back.

From PQ its 48-byte key is the request form of its leanXMSS key; before PQ that key is zero. -/
def BuilderKeysOfFork (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data, builder.KeysAt fork

/-- Before PQ every layout of a builder omits the same field, its leanXMSS key. -/
theorem Builder.keysAt_iff_of_lt_pq {one two : Fork} (first : one < .pq) (second : two < .pq)
    {builder : Builder} : builder.KeysAt one ↔ builder.KeysAt two := by
  have notOne : ¬ Fork.pq ≤ one := Nat.not_le_of_lt first
  have notTwo : ¬ Fork.pq ≤ two := Nat.not_le_of_lt second
  simp only [Builder.KeysAt, notOne, notTwo, ↓reduceIte]

/-- Replacing a builder by one that fits the layout keeps every builder fitting it. -/
theorem BuilderKeysOfFork.putBuilder {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : Nat} (inside : index < (state.builders gloas).data.size)
    {builder : Builder} (keys : BuilderKeysOfFork state) (fits : builder.KeysAt fork) :
    BuilderKeysOfFork (state.putBuilder gloas index inside builder) := by
  intro gloas' other member
  simp only [BeaconState.putBuilder] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact keys gloas' other old
  · exact fits

/-- The builder at a position of the registry fits the layout when every builder does. -/
theorem BuilderKeysOfFork.getElem {state : BeaconState preset fork}
    (keys : BuilderKeysOfFork state) (gloas : .glamsterdam ≤ fork) {index : Nat}
    (inside : index < (state.builders gloas).data.size) :
    ((state.builders gloas).data[index]).KeysAt fork :=
  keys gloas _ (Array.getElem_mem inside)

/-- A builder of the registry fits the layout when every builder does. -/
theorem BuilderKeysOfFork.getBuilder {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {builder : Builder}
    (keys : BuilderKeysOfFork state)
    (found : Consensus.getBuilder state gloas index = .ok builder) : builder.KeysAt fork := by
  unfold Consensus.getBuilder at found
  split at found
  · rename_i read
    cases found
    exact keys gloas builder (Array.mem_of_getElem? read)
  · cases found

/-- A builder exit keeps every builder fitting the layout: it changes only a withdrawable epoch. -/
theorem BuilderKeysOfFork.initiateBuilderExit {config : Config}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (computed : Consensus.initiateBuilderExit config state gloas index = .ok after)
    (keys : BuilderKeysOfFork state) : BuilderKeysOfFork after := by
  obtain ⟨inside, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp computed
  exact BuilderKeysOfFork.putBuilder (state := removeBuilderPqRegistration state _) inside keys
    (keys.getElem gloas inside)

end EthLib.Consensus
