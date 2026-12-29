module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.Totality.AggregationWindow
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: the upgrade to PQ succeeds under bounds

The upgrade to PQ does five things that can fail:

- It converts each position of the registry to an index.
- It adds the delay for unregistered validators to the current epoch.
- It reads the builder of each pending payment with an amount, and the quorum of a payment.
- It cuts each payload committee of the window to the size of PQ.
- It draws the first window of aggregation committees, on the new state.

Each succeeds under a bound on the state, the preset or the configuration.

The draws are the exception: their end stays an assumption.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-- The validators of a Heze state with their PQ keys are computed under two bounds.

The registry holds at most `2^40` validators.

The current epoch plus the delay for unregistered validators is below `2^64`. -/
theorem computeValidators_exists_ok {pre : BeaconState preset .hegota}
    (few : pre.validators.data.size ≤ 2 ^ 40)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    ∃ validators, computeValidators config pre = .ok validators := by
  unfold computeValidators
  refine mapIdxM_exists_ok fun position inside => ?_
  have index : ofNatChecked position = .ok position.toUInt64 :=
    ofNatChecked_of_lt (by omega)
  simp only [liftAccessor, liftArith, index, Except.mapError, bind, Except.bind]
  split
  · exact ⟨_, rfl⟩
  · -- The sum is computed only for a validator that is not slashed, and it fits.
    split
    · exact ⟨_, rfl⟩
    · simp only [addChecked_of_lt delayRoom, pure, Except.pure]
      exact ⟨_, rfl⟩

/-- Each pending payment of a Heze state with an amount names a builder of the registry. -/
def PaymentsInside (pre : BeaconState preset .hegota) : Prop :=
  ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements,
    payment.withdrawal.amount ≠ 0 →
      payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size

/-- If each builder balance covers its debt, each pending payment with an amount names a builder.
-/
theorem BuilderDebtCovered.paymentsInside {pre : BeaconState preset .hegota}
    (covered : BuilderDebtCovered pre (by decide)) : PaymentsInside pre := by
  intro payment member valued
  -- The payment's amount is part of what its builder owes.
  have owed := amount_le_owedBy
    (queue := (pre.builderPendingPayments (by decide)).elements.toList.map (·.withdrawal))
    (List.mem_map.mpr ⟨payment, Vector.mem_toList_iff.mpr member, rfl⟩)
  have le := covered.covered payment.withdrawal.builderIndex
  rw [pendingBuilderTotal_eq] at le
  have positive : 0 < payment.withdrawal.amount.toNat := by
    rcases Nat.eq_zero_or_pos payment.withdrawal.amount.toNat with zero | pos
    · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) valued
    · exact pos
  -- A builder outside the registry has no balance, so it owes nothing.
  unfold builderBalance at le
  cases found : (pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
  | none =>
    simp only [found] at le
    unfold pendingPaymentsOwed at le
    omega
  | some _ => exact (Array.getElem?_eq_some_iff.mp found).1

/-- The builder of a pending payment with an amount is read, when the payment names one. -/
private theorem getBuilder_of_paymentsInside {pre : BeaconState preset .hegota}
    (paid : PaymentsInside pre) {payment : BuilderPendingPayment}
    (member : payment ∈ (pre.builderPendingPayments (by decide)).elements)
    (valued : payment.withdrawal.amount ≠ 0) :
    ∃ builder, getBuilder pre (by decide) payment.withdrawal.builderIndex = .ok builder := by
  have inside := paid payment member valued
  unfold getBuilder
  rw [Array.getElem?_eq_getElem inside]
  exact ⟨_, rfl⟩

/-- The builder payments of a Heze state are computed when each one with an amount names a builder.
-/
theorem computeBuilderPendingPayments_exists_ok {pre : BeaconState preset .hegota}
    (paid : PaymentsInside pre) :
    ∃ payments, computeBuilderPendingPayments pre = .ok payments := by
  unfold computeBuilderPendingPayments
  simp only [bind, Except.bind]
  split
  · rename_i heq
    refine absurd heq (vector_mapM_ne_error fun payment member => ?_)
    by_cases empty : payment.withdrawal.amount = 0
    · simp only [empty, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    · obtain ⟨builder, found⟩ := getBuilder_of_paymentsInside paid member empty
      simp only [beq_iff_eq, empty, ↓reduceIte, liftAccessor, found, Except.mapError, pure,
        Except.pure]
      exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The builder withdrawals of a Heze state are computed under bounds.

The validator registry is within its limit, and the effective balances sum to less than `2^64`.

An epoch has at least six slots, so the quorum of a payment fits in 64 bits.

Each pending payment with an amount names a builder. -/
theorem computeBuilderPendingWithdrawals_exists_ok {pre : BeaconState preset .hegota}
    (within : pre.RegistryWithinLimit) (summed : effectiveBalanceSum pre < 2 ^ 64)
    (slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat) (paid : PaymentsInside pre) :
    ∃ withdrawals, computeBuilderPendingWithdrawals pre = .ok withdrawals := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed
  have quorum := getBuilderPaymentQuorumThreshold_of_total totalOk slots
  unfold computeBuilderPendingWithdrawals
  simp only [liftAccessor, quorum, Except.mapError, bind, Except.bind]
  split
  · rename_i heq
    rw [← Array.foldlM_toList] at heq
    refine absurd heq (foldlM_ne_error _ _ fun acc payment listed => ?_)
    have member : payment ∈ (pre.builderPendingPayments (by decide)).elements := by
      simpa using listed
    by_cases empty : payment.withdrawal.amount = 0
    · simp only [empty, beq_self_eq_true, ↓reduceIte, pure, Except.pure]
      exact ⟨_, rfl⟩
    · obtain ⟨builder, found⟩ := getBuilder_of_paymentsInside paid member empty
      simp only [beq_iff_eq, empty, ↓reduceIte, found]
      split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The draws of the first window of the upgrade to PQ end, under the bounds that they read.

That window holds the aggregation committees of the current epoch and of the seed lookahead.

They are drawn on the new state, whose validators have their PQ keys and the exits of the upgrade.

When every active validator over the lookahead sits at the cap, those draws end unconditionally. -/
def PqWindowDrawsEnd (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  -- The new state is the one that the other parts of the upgrade give.
  ∀ validators payments withdrawals ptcWindow,
    computeValidators config pre = .ok validators →
    computeBuilderPendingPayments pre = .ok payments →
    computeBuilderPendingWithdrawals pre = .ok withdrawals →
    cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok ptcWindow →
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      (∀ validator ∈ validators, validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
      validators.size ≤ 2 ^ 40 →
      AggregationDrawsEnd config
        (upgradePqFields config pre validators payments withdrawals ptcWindow)
        (getCurrentEpoch pre + offset.toUInt64)

/-- The validators of the upgrade to PQ keep each effective balance, so they keep a cap on them. -/
theorem computeValidators_effective_le {pre : BeaconState preset .hegota}
    {validators : Array Validator} (computed : computeValidators config pre = .ok validators)
    {cap : Nat}
    (capped : ∀ validator ∈ pre.validators.data, validator.effectiveBalance.toNat ≤ cap) :
    ∀ validator ∈ validators, validator.effectiveBalance.toNat ≤ cap := by
  obtain ⟨same, -, migrated⟩ := computeValidators_ok computed
  intro validator member
  obtain ⟨position, inside, rfl⟩ := Array.getElem_of_mem member
  rw [(migrated position (same ▸ inside)).kept.2.1]
  exact capped _ (Array.getElem_mem _)

/-- The first PQ window draws end when every active validator over the lookahead sits at the cap. -/
theorem PqWindowDrawsEnd.of_all_atCap {pre : BeaconState preset .hegota}
    -- The products of the draw fit in 64 bits and the shuffle has at most 256 rounds.
    (fits : DrawFits preset .pq)
    -- An epoch has at least one slot.
    (perEpochPos : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Every active validator in each lookahead epoch sits at the PQ draw cap.
    (allAtCap : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      ∀ validator ∈ pre.validators.data,
        isActiveValidator validator (getCurrentEpoch pre + offset.toUInt64) →
          validator.effectiveBalance.toNat = drawCap preset .pq) :
    -- The draws of the first PQ window end.
    PqWindowDrawsEnd config pre := by
  intro validators payments withdrawals ptcWindow validatorsOk _ _ _ offset within _ few
  obtain ⟨same, -, migrated⟩ := computeValidators_ok validatorsOk
  have postCap : ∀ v' ∈ validators,
      isActiveValidator v' (getCurrentEpoch pre + offset.toUInt64) →
        v'.effectiveBalance.toNat = drawCap preset .pq := by
    intro v' v'Mem v'Act
    obtain ⟨pos, inside, rfl⟩ := Array.getElem_of_mem v'Mem
    have preInside : pos < pre.validators.data.size := same ▸ inside
    have mig := migrated pos preInside
    have preMem : pre.validators.data[pos] ∈ pre.validators.data := Array.getElem_mem preInside
    unfold PqMigrated at mig
    cases h : (validatorPqData pre)[pos.toUInt64]? with
    | some pqData =>
      rw [h] at mig
      have eqAct :
          validators[pos].activationEpoch = pre.validators.data[pos].activationEpoch := by
        rw [mig]
      have eqExit : validators[pos].exitEpoch = pre.validators.data[pos].exitEpoch := by
        rw [mig]
      have eqBal :
          validators[pos].effectiveBalance = pre.validators.data[pos].effectiveBalance := by
        rw [mig]
      rw [eqBal]
      exact allAtCap offset within _ preMem (by
        unfold isActiveValidator at v'Act ⊢
        rw [← eqAct, ← eqExit]
        exact v'Act)
    | none =>
      rw [h] at mig
      have eqAct :
          validators[pos].activationEpoch = pre.validators.data[pos].activationEpoch := by
        rw [mig.2]
      have eqExit : validators[pos].exitEpoch =
          min pre.validators.data[pos].exitEpoch (getCurrentEpoch pre) := by
        rw [mig.2]
      have eqBal :
          validators[pos].effectiveBalance = pre.validators.data[pos].effectiveBalance := by
        rw [mig.2]
      rw [eqBal]
      have preAct : isActiveValidator pre.validators.data[pos]
          (getCurrentEpoch pre + offset.toUInt64) := by
        unfold isActiveValidator at v'Act ⊢
        rw [eqAct, eqExit] at v'Act
        rw [Bool.and_eq_true] at v'Act ⊢
        obtain ⟨h1, h2⟩ := v'Act
        have leExit : (min pre.validators.data[pos].exitEpoch (getCurrentEpoch pre)).toNat ≤
            pre.validators.data[pos].exitEpoch.toNat := by
          simp only [min]
          split
          · exact Nat.le_refl _
          · rename_i hle
            rw [UInt64.le_iff_toNat_le] at hle
            omega
        rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt] at h2
        exact ⟨h1, decide_eq_true_iff.mpr
          (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le h2 leExit))⟩
      exact allAtCap offset within _ preMem preAct
  exact AggregationDrawsEnd.of_all_atCap fits perEpochPos
    (by simp only [upgradePqFields, Serialization.Ssz.RootedForkList.ofData]; exact postCap)
    (by simp only [upgradePqFields, Serialization.Ssz.RootedForkList.ofData]; exact few)


/-- The draws of the first window end on the new state under a cap on the old one.

No effective balance of the Heze state is above the cap of the draw at PQ.

The registry holds at most `2^40` validators. -/
theorem PqWindowDrawsEnd.ends {pre : BeaconState preset .hegota}
    (draws : PqWindowDrawsEnd config pre)
    (capped : ∀ validator ∈ pre.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset .pq)
    (few : pre.validators.data.size ≤ 2 ^ 40) :
    ∀ validators payments withdrawals ptcWindow,
      computeValidators config pre = .ok validators →
      computeBuilderPendingPayments pre = .ok payments →
      computeBuilderPendingWithdrawals pre = .ok withdrawals →
      cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok ptcWindow →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        AggregationDrawsEnd config
          (upgradePqFields config pre validators payments withdrawals ptcWindow)
          (getCurrentEpoch pre + offset.toUInt64) :=
  fun validators _ _ _ validatorsOk paymentsOk withdrawalsOk cutOk offset within =>
    draws validators _ _ _ validatorsOk paymentsOk withdrawalsOk cutOk offset within
      (computeValidators_effective_le validatorsOk capped)
      ((computeValidators_ok validatorsOk).1 ▸ few)

/-- The conditions under which the upgrade of a Heze state to PQ succeeds.

They are bounds on the state and conditions on the preset and the configuration.

The exception is the end of the draws of the first window.

That window holds the aggregation committees of the current epoch and of the seed lookahead.

It draws them on the new state, whose validators have their PQ keys and the exits of the upgrade.

The draws of each of these epochs must end: an assumption, not a bound. -/
structure PqUpgradeReady (config : Config) (pre : BeaconState preset .hegota) : Prop where
  /-- The committee counts of the configuration are valid. -/
  valid : config.CommitteeCountsValid preset
  /-- The last epoch drawn plus the length of the history of mixes stays below `2^64`. -/
  seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
    preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  /-- The seed lookahead is shorter than that history. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The first slot of the epoch after the last one drawn is below `2^64`. -/
  slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- An epoch has at least six slots, so the quorum of a payment fits in 64 bits. -/
  slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat
  /-- The registry holds at most `2^40` validators. -/
  few : pre.validators.data.size ≤ 2 ^ 40
  /-- The shuffle has at most 256 rounds. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256
  /-- The validator registry is within its limit. -/
  within : pre.RegistryWithinLimit
  /-- Let `n` be the number of validators and `c` the most committees of a slot at PQ.

  Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`. -/
  committeeRoom : (pre.validators.data.size + 1) *
    ((maxCommitteesPerSlot preset .pq).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- The effective balances sum to less than `2^64`. -/
  summed : effectiveBalanceSum pre < 2 ^ 64
  /-- The current epoch plus the delay for unregistered validators is below `2^64`. -/
  delayRoom : (getCurrentEpoch pre).toNat +
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
  /-- A payload committee at PQ is no larger than at Heze. -/
  cut : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat
  /-- Each pending payment with an amount names a builder. -/
  paid : PaymentsInside pre
  /-- The draws of the first window end, on the state that the other parts of the upgrade give. -/
  ends : ∀ validators payments withdrawals ptcWindow,
    computeValidators config pre = .ok validators →
    computeBuilderPendingPayments pre = .ok payments →
    computeBuilderPendingWithdrawals pre = .ok withdrawals →
    cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok ptcWindow →
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      AggregationDrawsEnd config
        (upgradePqFields config pre validators payments withdrawals ptcWindow)
        (getCurrentEpoch pre + offset.toUInt64)

/-- The upgrade to PQ succeeds under its conditions. -/
theorem upgradeToPq_exists_ok {pre : BeaconState preset .hegota}
    (ready : PqUpgradeReady config pre) : ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨valid, seedRoom, lookahead, slotRoom, slots, few, rounds, within, committeeRoom, summed,
    delayRoom, cut, paid, ends⟩ := ready
  obtain ⟨validators, validatorsOk⟩ := computeValidators_exists_ok few delayRoom
  obtain ⟨payments, paymentsOk⟩ := computeBuilderPendingPayments_exists_ok paid
  obtain ⟨withdrawals, withdrawalsOk⟩ :=
    computeBuilderPendingWithdrawals_exists_ok within summed slots paid
  have cutOk : cutPtcWindow .pq (pre.ptcWindow (by decide)) =
      .ok (Serialization.Ssz.RootedVector.ofVector
        ((pre.ptcWindow (by decide)).elements.map (cutPtc .pq cut))) :=
    cutPtcWindow_ok_iff.mpr ⟨cut, rfl⟩
  -- The new state keeps the slot and the size of the registry.
  have size := (computeValidators_ok validatorsOk).1
  obtain ⟨window, windowOk⟩ := initializeAggregationCommitteeWindow_ok valid
    (state := upgradePqFields config pre validators payments withdrawals _)
    seedRoom lookahead slotRoom (by
      intro zero
      rw [zero] at slots
      exact absurd slots (by decide))
    (ends validators payments withdrawals _ validatorsOk paymentsOk withdrawalsOk cutOk)
    (by simpa [upgradePqFields, size] using few) rounds
    (by simpa [upgradePqFields, size] using committeeRoom)
  exact ⟨_, upgradeToPq_ok_iff.mpr ⟨validators, payments, withdrawals, _, window, validatorsOk,
    paymentsOk, withdrawalsOk, cutOk, windowOk, rfl⟩⟩

/-- At Heze, each pending payment with an amount names a builder; at other forks, nothing. -/
def ForkedPaymentsInside : ForkedBeaconState preset → Prop
  | ⟨.hegota, pre⟩ => PaymentsInside pre
  | _ => True

/-- The facts on the payments put the builder of each valued pending payment in the registry.

A run from genesis has these facts (`Run.paymentFacts`). -/
theorem ForkedPaymentFacts.paymentsInside {forked : ForkedBeaconState preset}
    (holds : ForkedPaymentFacts forked) : ForkedPaymentsInside forked := by
  obtain ⟨fork, pre⟩ := forked
  cases fork
  case hegota => exact (holds (show Fork.glamsterdam ≤ .hegota by decide)).covered.paymentsInside
  all_goals trivial

end EthLib.Consensus
