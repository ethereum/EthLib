module

public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Base.Proofs.FilterM
import EthLib.Consensus.Proofs.Transition.RewardDeltas

/-!
# Proofs: the rewards and penalties succeed before Altair

Before Altair the step sums four lists of rewards and four lists of penalties, then applies them.

The rewards and penalties of the source, target and head votes each depend on matching votes.

The inclusion rewards go to each signer and to the proposer of its earliest inclusion.

In a leak the inactivity penalties fall on each eligible validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Before Altair, a bound on the base reward of an effective balance.

It is the balance times the base reward factor, over the square root of one increment.

That is its value at the smallest total active balance, one increment.

It is then divided among the four parts of an epoch reward. -/
def Preset.baseRewardBoundBeforeAltair (preset : Preset) (balance : Nat) : Nat :=
  balance * preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt /
    BASE_REWARDS_PER_EPOCH.toNat

/-- Before Altair, the bounds under which the rewards and penalties fit in 64 bits.

The budget bounds the balances and the sum of the effective balances.

The epoch bound bounds the current epoch, and so the delay of finality. -/
structure RewardsFitBeforeAltair (preset : Preset) (budget epochBound : Nat) : Prop where
  -- The largest cap times the base reward factor must fit.
  product : preset.largestEffectiveBalance * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  -- A balance of the budget plus all the rewards of a validator must fit.
  --
  -- The rewards of the source, target and head votes are each at most one product.
  --
  -- That product is the bound on the base reward of the largest cap.
  --
  -- That product is multiplied by the increments of the budget.
  --
  -- The inclusion rewards of a validator are at most the bound on the base reward of the budget.
  rewards : budget + 3 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance *
    preset.budgetIncrements budget + preset.baseRewardBoundBeforeAltair budget < 2 ^ 64
  -- All the penalties of a validator must fit.
  --
  -- They are at most seven bounds on the base reward of the largest cap.
  --
  -- They add the largest cap times the epoch bound.
  penalties : 7 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance +
    preset.largestEffectiveBalance * epochBound < 2 ^ 64

/-- Under the bounds before Altair, the budget is below 2^64. -/
theorem RewardsFitBeforeAltair.budget_lt {preset : Preset} {budget epochBound : Nat}
    (fit : RewardsFitBeforeAltair preset budget epochBound) : budget < 2 ^ 64 := by
  have := fit.rewards
  omega

/-- The rewards of mainnet before Altair fit under a budget of 2^57 Gwei, for 2^21 epochs.

That budget is about 1.44 * 10^8 ETH, and 2^21 epochs are about 25 years. -/
theorem rewardsFitBeforeAltair_mainnet :
    RewardsFitBeforeAltair Preset.mainnet (2 ^ 57) (2 ^ 21) := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · simp only [Preset.baseRewardBoundBeforeAltair, root]
    decide
  · simp only [Preset.baseRewardBoundBeforeAltair, root]
    decide

/-- The rewards of minimal before Altair fit under a budget of 2^57 Gwei, for 2^21 epochs. -/
theorem rewardsFitBeforeAltair_minimal :
    RewardsFitBeforeAltair Preset.minimal (2 ^ 57) (2 ^ 21) := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · simp only [Preset.baseRewardBoundBeforeAltair, root]
    decide
  · simp only [Preset.baseRewardBoundBeforeAltair, root]
    decide

/-- Before Altair, a ceiling on the balances after the rewards of one epoch.

It is the budget plus a bound on all the rewards that one validator can earn in the epoch. -/
def Preset.rewardsCeilingBeforeAltair (preset : Preset) (budget : Nat) : Nat :=
  -- The source, target and head votes each earn at most one product.
  --
  -- That product is the bound on the base reward of the largest cap.
  --
  -- That product is multiplied by the increments of the budget.
  --
  -- The inclusion rewards earn at most the bound on the base reward of the budget.
  budget + 3 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance *
    preset.budgetIncrements budget + preset.baseRewardBoundBeforeAltair budget

/-- On mainnet, the ceiling after the rewards of a budget of 2^57 Gwei is below 2^63. -/
theorem rewardsCeilingBeforeAltair_mainnet :
    Preset.mainnet.rewardsCeilingBeforeAltair (2 ^ 57) < 2 ^ 63 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.rewardsCeilingBeforeAltair, Preset.baseRewardBoundBeforeAltair, root]
  decide

/-- On minimal, the ceiling after the rewards of a budget of 2^57 Gwei is below 2^63. -/
theorem rewardsCeilingBeforeAltair_minimal :
    Preset.minimal.rewardsCeilingBeforeAltair (2 ^ 57) < 2 ^ 63 := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.rewardsCeilingBeforeAltair, Preset.baseRewardBoundBeforeAltair, root]
  decide

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork} {config : Config}

/-- Before Altair, each recent pending attestation is as inclusion in a block stored it.

Its slot is in the epoch of the list that holds it, the previous or the current epoch.

Its inclusion delay is not zero, as the least inclusion delay of mainnet and minimal ensures.

The proposer that included it is a validator of the registry. -/
def PendingWellFormed (state : BeaconState preset fork) : Prop :=
  -- The epoch step moves the list of the current epoch to that of the previous epoch.
  --
  -- One slot keeps the property, including the step into the next epoch.
  ∀ before : fork < .altair,
    (∀ attestation ∈ (state.previousEpochAttestations before).data,
      computeEpochAtSlot preset attestation.data.slot = getPreviousEpoch state ∧
        attestation.inclusionDelay ≠ 0 ∧
        attestation.proposerIndex.toNat < state.validators.data.size) ∧
    ∀ attestation ∈ (state.currentEpochAttestations before).data,
      computeEpochAtSlot preset attestation.data.slot = getCurrentEpoch state ∧
        attestation.inclusionDelay ≠ 0 ∧
        attestation.proposerIndex.toNat < state.validators.data.size

/-- The bound on a base reward before Altair grows with the balance. -/
theorem baseRewardBoundBeforeAltair_mono {a b : Nat} (le : a ≤ b) :
    preset.baseRewardBoundBeforeAltair a ≤ preset.baseRewardBoundBeforeAltair b :=
  Nat.div_le_div_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ le))

/-- The bounds on the base rewards of some balances sum to at most the bound of their sum. -/
private theorem sum_map_baseRewardBoundBeforeAltair_le {α : Type} (balance : α → Nat) :
    ∀ list : List α, (list.map fun x => preset.baseRewardBoundBeforeAltair (balance x)).sum ≤
      preset.baseRewardBoundBeforeAltair (list.map balance).sum := by
  intro list
  -- The two divisors become one, and the reward factor moves into each term of the sum.
  simp only [Preset.baseRewardBoundBeforeAltair, Nat.div_div_eq_div_mul]
  rw [← sum_map_mul_right]
  exact sum_map_div_le (fun x => balance x * preset.BASE_REWARD_FACTOR.toNat) _ list

/-- Before Altair, a validator's base reward under the largest cap succeeds, at most its bound. -/
theorem getBaseReward_exists_le_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The increment of the effective balance is positive.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The largest cap times the base reward factor fits in 64 bits.
    (product : preset.largestEffectiveBalance * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total balance is at least one increment.
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- A validator index and its validator.
    {index : ValidatorIndex} {validator : Validator}
    -- The index reads `validator` in the registry.
    (found : state.validators.data[index.toNat]? = some validator)
    -- The effective balance of the validator is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance) :
    -- The base reward succeeds with a value `base`.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- It is at most the bound at the effective balance of the validator.
      base.toNat ≤ preset.baseRewardBoundBeforeAltair validator.effectiveBalance.toNat := by
  -- A base reward is an effective balance times a fixed factor, over the square root of the total.
  --
  -- It is then divided among the four parts of an epoch reward.
  --
  -- The total is at least one increment, so a base reward is at most its value there.
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have root := toNat_integerSquareroot total
  have rootLow := Nat.sqrt_le_sqrt (UInt64.le_iff_toNat_le.mp low)
  have rootPos := Nat.sqrt_pos.mpr incPos
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  have fits : validator.effectiveBalance.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ capped) product
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  refine ⟨validator.effectiveBalance * preset.BASE_REWARD_FACTOR / integerSquareroot total /
    BASE_REWARDS_PER_EPOCH, ?_, ?_⟩
  · simp only [getBaseReward, getValidator, found, notAltair, ↓reduceIte, liftArith,
      mulChecked_of_lt fits, divChecked, nonzero, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  · rw [UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fits, root]
    exact Nat.div_le_div_right (Nat.div_le_div_left rootLow rootPos)

/-- The proposer share of a base reward is at most that base reward. -/
private theorem proposerReward_exists_le (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    (base : Gwei) :
    ∃ share, proposerReward preset base = .ok share ∧
      share.toNat = base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat ∧
        share.toNat ≤ base.toNat :=
  ⟨_, divChecked_ok_iff_div_eq.mpr ⟨quotient, rfl⟩, UInt64.toNat_div _ _, by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _⟩

/-- After genesis, the current epoch is not zero. -/
private theorem getCurrentEpoch_toNat_ne_zero (genesis : getCurrentEpoch state ≠ GENESIS_EPOCH) :
    (getCurrentEpoch state).toNat ≠ 0 := fun zero =>
  genesis (UInt64.toNat_inj.mp (by simpa [GENESIS_EPOCH] using zero))

/-- After genesis, the votes with a source in the previous epoch are the list of that epoch. -/
private theorem previousSource_eq (before : fork < .altair)
    (genesis : getCurrentEpoch state ≠ GENESIS_EPOCH) :
    (if getPreviousEpoch state = getCurrentEpoch state then
      (state.currentEpochAttestations before).data
      else (state.previousEpochAttestations before).data) =
        (state.previousEpochAttestations before).data := by
  have ne : getPreviousEpoch state ≠ getCurrentEpoch state := fun same => by
    have value := congrArg UInt64.toNat same
    rw [getPreviousEpoch_toNat] at value
    have := getCurrentEpoch_toNat_ne_zero genesis
    omega
  simp [ne]

/-- At the last slot of an epoch after genesis, the root of a slot of the previous epoch succeeds.

The buffer of block roots must reach the epoch before, and the slot plus its length must fit. -/
private theorem getBlockRootAtSlot_previous_exists (roots : preset.RootsReachPreviousEpoch)
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (genesis : getCurrentEpoch state ≠ GENESIS_EPOCH) {slot : Slot}
    (inEpoch : computeEpochAtSlot preset slot = getPreviousEpoch state) :
    ∃ root, getBlockRootAtSlot state slot = .ok root := by
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have decomposed := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [slot_mod_eq_of_last twoSlots last, ← getCurrentEpoch_toNat] at decomposed
  have epochNat := congrArg UInt64.toNat inEpoch
  rw [getPreviousEpoch_toNat] at epochNat
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
  have slotDecomposed := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have slotMod := Nat.mod_lt slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
  rw [epochNat, Nat.mul_sub_one] at slotDecomposed
  have nonzero := getCurrentEpoch_toNat_ne_zero genesis
  have atLeast : preset.SLOTS_PER_EPOCH.toNat ≤
      preset.SLOTS_PER_EPOCH.toNat * (getCurrentEpoch state).toNat :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact getBlockRootAtSlot_exists (by omega) (by omega) (by omega) (by omega)

/-- Before Altair and past the first epoch, the attestations matching the previous head succeed. -/
theorem getMatchingHeadAttestations_exists_ok
    -- The fork is before Altair.
    (before : fork < .altair)
    -- An epoch has two slots at least, and its buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The state is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the length of that buffer is below 2^64.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- Each recent pending attestation is as inclusion in a block stored it.
    (wellFormed : PendingWellFormed state) :
    -- The matching attestations are `head`.
    ∃ head, getMatchingHeadAttestations state before (getPreviousEpoch state) = .ok head ∧
      -- They come from the list of the previous epoch.
      ∀ attestation ∈ head, attestation ∈ (state.previousEpochAttestations before).data := by
  -- Only the list of the previous epoch is read.
  --
  -- The other half keeps the property through an epoch.
  obtain ⟨target, targetOk, targetIn⟩ := getMatchingTargetAttestations_exists_ok before
    (.inl rfl) (getBlockRoot_exists_ok roots last room (.inl rfl))
  simp only [previousSource_eq before later] at targetIn
  unfold getMatchingHeadAttestations
  rw [targetOk]
  show ∃ head, Array.filterM (m := Except TransitionError) _ target = Except.ok head ∧ _
  rw [← Array.toArray_toList (xs := target), List.filterM_toArray]
  obtain ⟨out, outOk⟩ := filterM_exists_ok (list := target.toList)
    (test := fun attestation : PendingAttestation preset => (do
      let root ← liftAccessor (getBlockRootAtSlot state attestation.data.slot)
      pure (attestation.data.beaconBlockRoot == root) : Except TransitionError Bool))
    fun attestation member => by
      -- The reads of block roots need the step to run at the last slot of an epoch.
      --
      -- The slot of each matching vote is in the previous epoch, as inclusion in a block checked.
      --
      -- The buffer of block roots then reaches it.
      have inEpoch := ((wellFormed before).1 attestation
        (targetIn attestation (Array.mem_toList_iff.mp member))).1
      obtain ⟨root, read⟩ := getBlockRootAtSlot_previous_exists roots last room later inEpoch
      exact ⟨attestation.data.beaconBlockRoot == root, by
        simp [read, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure]⟩
  refine ⟨out.toArray, by rw [outOk]; rfl, fun attestation member => targetIn attestation
    (Array.mem_toList_iff.mp (mem_of_filterM_ok outOk (by simpa using member)))⟩

/-- The reward and the penalty of one kind of vote succeed for one validator. -/
theorem componentDelta_exists_ok {leak : Bool}
    -- The test for a leak succeeds.
    (leaking : isInInactivityLeak state = .ok leak) (matched : Bool)
    {base attestingBalance total : Gwei}
    -- The increment is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The total holds a whole increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- The base reward times the attesting increments fits in 64 bits.
    (fits : base.toNat * (attestingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64) :
    -- The reward and the penalty succeed.
    ∃ result, componentDelta state matched base attestingBalance total = .ok result := by
  unfold componentDelta
  cases matched
  · exact ⟨_, rfl⟩
  · simp only [↓reduceIte, leaking, bind, Except.bind]
    cases leak
    · -- A total of at least one increment has a whole one.
      have active : total / preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := fun zero => by
        have := Nat.div_pos (UInt64.le_iff_toNat_le.mp low)
          (Nat.pos_of_ne_zero fun same => increment (UInt64.toNat_inj.mp same))
        rw [← UInt64.toNat_div, zero] at this
        exact Nat.lt_irrefl _ this
      simp [liftAccessor, liftArith, divChecked, increment, active, mulChecked_of_lt fits,
        Except.mapError, pure, Except.pure]
    · exact ⟨_, rfl⟩

/-- Before Altair, the rewards and penalties of one kind of vote succeed, under bounds. -/
private theorem getAttestationComponentDeltas_exists_le
    -- A budget, and a bound on the base rewards.
    {budget ceiling : Nat}
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The budget is below 2^64.
    (budgetLt : budget < 2 ^ 64)
    -- The finalized epoch is at most the previous epoch.
    (finalized : FinalizedSettled state)
    -- The total active balance succeeds with `total`.
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total)
    -- The increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Each base reward of the registry succeeds, at most `ceiling`.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧ base.toNat ≤ ceiling)
    -- The bound times the increments of the budget fits in 64 bits.
    (fits : ceiling * preset.budgetIncrements budget < 2 ^ 64)
    -- The matching attestations.
    {attestations : Array (PendingAttestation preset)}
    -- The signers of each matching attestation succeed.
    (resolved : ∀ attestation ∈ attestations,
      ∃ signers, getPendingAttestingIndices config state attestation = .ok signers) :
    -- The rewards and penalties of the vote succeed.
    ∃ rewards penalties,
      getAttestationComponentDeltas config state attestations = .ok { rewards, penalties } ∧
      -- At each position `j` of the registry, two bounds hold.
      ∀ j < state.validators.data.size,
        -- The reward is at most the bound times the increments of the budget.
        (rewards.getD j 0).toNat ≤ ceiling * preset.budgetIncrements budget ∧
          -- The penalty is at most the bound.
          (penalties.getD j 0).toNat ≤ ceiling := by
  -- The total and the budget each have at least one increment.
  have low := le_getTotalBalance (getTotalActiveBalance_ok totalOk)
  have one := one_le_budgetIncrements increment budget
  obtain ⟨attesters, attestersOk, inside⟩ := getUnslashedAttestingIndices_exists_ok resolved
  obtain ⟨attestingBalance, balanceOk, balanceLe⟩ :=
    getTotalBalance_exists_ok inside (Nat.lt_of_le_of_lt summed budgetLt)
  -- A reward for a kind of vote multiplies the base reward by the increments that cast it.
  --
  -- These increments are those of the previous epoch, so the budget bounds them, not the total.
  --
  -- The bound on base rewards times the increments of the budget must fit.
  have incrementsLe : (attestingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget :=
    toNat_div_le_budgetIncrements (le_trans balanceLe (max_le_max (le_refl _) summed))
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
  have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
  have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
  have leakOk := isInInactivityLeak_eq_ok finalized
  obtain ⟨⟨rewards, penalties⟩, computed⟩ :
      ∃ out, getAttestationComponentDeltas config state attestations = .ok out := by
    simp only [getAttestationComponentDeltas, liftAccessor, totalOk, attestersOk, balanceOk,
      eligibleOk, Except.mapError, bind, Except.bind]
    refine foldlM_exists_ok_of_distinct UInt64.toNat
      (fun (deltas : RewardsAndPenalties) (index : ValidatorIndex) =>
        index.toNat < state.validators.data.size ∧ index.toNat < deltas.rewards.size ∧
          index.toNat < deltas.penalties.size ∧ deltas.rewards.getD index.toNat 0 = 0 ∧
            deltas.penalties.getD index.toNat 0 = 0)
      (fun ⟨rewards, penalties⟩ index ⟨lt, insideRewards, insidePenalties, zeroRewards,
          zeroPenalties⟩ => ?_) eligible _ distinct (fun index member => by
        have lt := eligibleLt index member
        exact ⟨lt, by simpa using lt, by simpa using lt, replicate_getD_zero _ _,
          replicate_getD_zero _ _⟩)
    obtain ⟨base, based, baseLe⟩ := baseOk index lt
    obtain ⟨⟨reward, penalty⟩, deltaOk⟩ := componentDelta_exists_ok leakOk
      ((markIndices state.validators.data.size attesters).getD index.toNat false)
      (attestingBalance := attestingBalance) (total := total) increment low
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul baseLe incrementsLe) fits)
    obtain ⟨rewarded, rewardedOk⟩ := addDelta_exists_ok_of_zero reward insideRewards zeroRewards
    obtain ⟨penalized, penalizedOk⟩ :=
      addDelta_exists_ok_of_zero penalty insidePenalties zeroPenalties
    refine ⟨{ rewards := rewarded, penalties := penalized }, ?_,
      fun other ne ⟨lt', insideRewards', insidePenalties', zeroRewards', zeroPenalties'⟩ =>
        ⟨lt', ?_, ?_, ?_, ?_⟩⟩
    · simp only [based, deltaOk, rewardedOk, penalizedOk]
      rfl
    · rw [addDelta_size rewardedOk]
      exact insideRewards'
    · rw [addDelta_size penalizedOk]
      exact insidePenalties'
    · rw [addDelta_getD_of_ne rewardedOk ne]
      exact zeroRewards'
    · rw [addDelta_getD_of_ne penalizedOk ne]
      exact zeroPenalties'
  refine ⟨rewards, penalties, computed, fun j inside => ?_⟩
  obtain ⟨total', attesters', attestingBalance', totalOk', attestersOk', balanceOk', entries⟩ :=
    getAttestationComponentDeltas_getD within.indexable computed
  obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl : attesters = attesters' := Except.ok.inj (attestersOk.symm.trans attestersOk')
  obtain rfl : attestingBalance = attestingBalance' :=
    Except.ok.inj (balanceOk.symm.trans balanceOk')
  obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
  cases eligible
  · rw [(notEligible rfl).1, (notEligible rfl).2]
    simp
  · obtain ⟨base, based, present, absent⟩ := isEligible rfl
    obtain ⟨base', based', baseLe⟩ := baseOk j.toUInt64
      (by rw [toNat_toUInt64_of_lt within inside]; exact inside)
    obtain rfl : base = base' := Except.ok.inj (based.symm.trans based')
    by_cases member : j.toUInt64 ∈ attesters
    · obtain ⟨leak, -, value, zero⟩ := present member
      rw [value, zero]
      refine ⟨?_, by simp⟩
      split
      · exact le_trans baseLe (Nat.le_mul_of_pos_right _ one)
      · rw [UInt64.toNat_div] at incrementsLe
        exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul baseLe incrementsLe)
    · rw [(absent member).1, (absent member).2]
      exact ⟨by simp, baseLe⟩

/-- The effective balances of distinct validators of the registry sum to at most all of them. -/
private theorem sum_effectiveBalance_le {indices : List Nat} (distinct : indices.Nodup)
    (inside : ∀ j ∈ indices, j < state.validators.data.size) :
    (indices.map fun j =>
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum ≤
        effectiveBalanceSum state := by
  rw [effectiveBalanceSum_eq_sum_range]
  obtain ⟨middle, perm, sub⟩ :=
    List.subperm_of_subset distinct fun j member => List.mem_range.mpr (inside j member)
  rw [← (perm.map _).sum_eq]
  exact (sub.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- One inclusion reward succeeds, for an attester with an earliest inclusion. -/
private theorem addInclusionReward_exists_le
    -- A total balance, the earliest inclusions and the rewards so far.
    {total : Gwei}
    {earliest : Array (Option (PendingAttestation preset))} {rewards : Array Gwei}
    -- The attester, its earliest inclusion and its base reward.
    {index : ValidatorIndex} {attestation : PendingAttestation preset} {base : Gwei}
    -- The attester is in the rewards.
    (inside : index.toNat < rewards.size)
    -- The earliest inclusion of the attester is `attestation`.
    (found : earliest.getD index.toNat none = some attestation)
    -- The proposer that included it is in the rewards.
    (proposer : attestation.proposerIndex.toNat < rewards.size)
    -- Its inclusion delay is not zero.
    (delayed : attestation.inclusionDelay ≠ 0)
    -- The quotient of the proposer reward is not zero.
    (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- The base reward of the attester succeeds with `base`.
    (based : getBaseReward state total index = .ok base)
    -- Each entry plus `base` fits in 64 bits.
    (fits : ∀ j, (rewards.getD j 0).toNat + base.toNat < 2 ^ 64) :
    -- The inclusion reward succeeds with new rewards `next`.
    ∃ next, addInclusionReward state total earliest rewards index = .ok next ∧
      -- The size stays.
      next.size = rewards.size ∧
      -- Each entry rises by at most `base`.
      ∀ j, (next.getD j 0).toNat ≤ (rewards.getD j 0).toNat + base.toNat := by
  -- Each entry plus the base reward of the attester must fit.
  obtain ⟨share, shareOk, shareValue, shareLe⟩ := proposerReward_exists_le quotient base
  obtain ⟨raised, raisedOk⟩ := addDelta_exists_ok (amount := share) proposer
    (by have := fits attestation.proposerIndex.toNat; omega)
  have raisedEntry := addDelta_getD raisedOk
  -- The attester part is at most the rest of the base reward.
  have restLe : (base.toNat - share.toNat) / attestation.inclusionDelay.toNat ≤
      base.toNat - share.toNat := Nat.div_le_self _ _
  obtain ⟨part, partValue⟩ := Uint64.exists_toNat_eq
    (Nat.lt_of_le_of_lt (restLe.trans (Nat.sub_le _ _)) base.toNat_lt)
  have attesterOk : inclusionAttesterReward preset base attestation.inclusionDelay = .ok part :=
    inclusionAttesterReward_ok_iff.mpr ⟨quotient, delayed, by rw [partValue, shareValue]⟩
  obtain ⟨next, nextOk⟩ := addDelta_exists_ok (deltas := raised) (amount := part)
    (by rw [addDelta_size raisedOk]; exact inside)
    (by
      rw [raisedEntry]
      have := fits index.toNat
      by_cases same : attestation.proposerIndex.toNat = index.toNat <;>
        simp only [same, ↓reduceIte] <;> omega)
  refine ⟨next, ?_, by rw [addDelta_size nextOk, addDelta_size raisedOk], fun j => ?_⟩
  · simp only [Array.getD_eq_getD_getElem?, Option.getD_eq_iff, getElem?_eq_none_iff, not_lt,
        reduceCtorEq, and_false, or_false] at found
    simp only [addInclusionReward, found, liftAccessor, liftArith, based, shareOk, raisedOk,
      attesterOk, nextOk, Except.mapError, bind, Except.bind]
  · rw [addDelta_getD nextOk, raisedEntry]
    by_cases first : attestation.proposerIndex.toNat = j <;>
      by_cases second : index.toNat = j <;> simp only [first, second, ↓reduceIte] <;> omega

/-- A fold of inclusion rewards succeeds when each attester is ready and the entries have room. -/
private theorem foldlM_addInclusionReward_exists_le {total : Gwei}
    -- The quotient of the proposer reward is not zero.
    (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    {earliest : Array (Option (PendingAttestation preset))} (weight : ValidatorIndex → Nat) :
    -- The claim holds for every list of attesters and every array of starting rewards.
    ∀ (attesters : List ValidatorIndex) (start : Array Gwei),
      -- Assume each attester has an entry in the rewards.
      (∀ index ∈ attesters, index.toNat < start.size ∧
        -- Each attester has an earliest inclusion, its proposer in the rewards and a nonzero delay.
        (∃ attestation, earliest.getD index.toNat none = some attestation ∧
          attestation.proposerIndex.toNat < start.size ∧ attestation.inclusionDelay ≠ 0) ∧
        -- The base reward of each attester succeeds and is at most its weight.
        ∃ base, getBaseReward state total index = .ok base ∧ base.toNat ≤ weight index) →
      -- Assume each entry plus the sum of the weights is less than `2 ^ 64`.
      (∀ j, (start.getD j 0).toNat + (attesters.map weight).sum < 2 ^ 64) →
      -- The fold of the inclusion rewards over the attesters then succeeds with `result`.
      ∃ result, attesters.foldlM (addInclusionReward state total earliest) start = .ok result ∧
        -- Each entry rises by at most the sum of the weights.
        ∀ j, (result.getD j 0).toNat ≤ (start.getD j 0).toNat + (attesters.map weight).sum
  | [], start, _, _ => ⟨start, rfl, fun j => by simp⟩
  | index :: rest, start, ready, fits => by
    -- Each entry plus the sum of the weights must fit.
    obtain ⟨inside, ⟨attestation, found, proposer, delayed⟩, base, based, baseLe⟩ :=
      ready index List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    obtain ⟨middle, stepped, sized, raised⟩ := addInclusionReward_exists_le inside found proposer
      delayed quotient based fun j => by have := fits j; omega
    obtain ⟨result, folded, bounded⟩ := foldlM_addInclusionReward_exists_le quotient weight rest
      middle
      (fun other member => by
        rw [sized]
        exact ready other (List.mem_cons_of_mem _ member))
      fun j => by have := fits j; have := raised j; omega
    refine ⟨result, by rw [List.foldlM_cons, stepped]; exact folded, fun j => ?_⟩
    have := bounded j
    have := raised j
    omega

/-- Before Altair and after genesis, the inclusion rewards succeed under bounds. -/
private theorem getInclusionDelayDeltas_exists_le
    -- A budget, and the fork is before Altair.
    {budget : Nat} (before : fork < .altair)
    -- The quotient of the proposer reward is not zero.
    (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- The current epoch is not the genesis epoch.
    (genesis : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The bound on the base reward at the budget fits in 64 bits.
    (fits : preset.baseRewardBoundBeforeAltair budget < 2 ^ 64)
    -- The total active balance succeeds with `total`.
    {total : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total)
    -- Each base reward succeeds, at most the bound at the effective balance of its validator.
    (baseOk : ∀ (index : ValidatorIndex) (validator : Validator),
      state.validators.data[index.toNat]? = some validator →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardBoundBeforeAltair validator.effectiveBalance.toNat)
    -- The committee and the signers of each recent pending attestation succeed.
    (resolved : PendingResolved config state)
    -- Each recent pending attestation is as inclusion in a block stored it.
    (wellFormed : PendingWellFormed state) :
    -- The inclusion rewards and penalties succeed.
    ∃ rewards penalties, getInclusionDelayDeltas config state before = .ok { rewards, penalties } ∧
      -- Each reward is at most the bound at the budget.
      ∀ j, (rewards.getD j 0).toNat ≤ preset.baseRewardBoundBeforeAltair budget := by
  have sourceOk := getMatchingSourceAttestations_eq_ok (state := state) before (.inl rfl)
  rw [previousSource_eq before genesis] at sourceOk
  -- The signers of each recent pending attestation must succeed.
  --
  -- Each one must be as inclusion in a block stored it.
  obtain ⟨signers, signersOk⟩ := mapM_exists_ok
    (xs := (state.previousEpochAttestations before).data.toList)
    (f := getPendingAttestingIndices config state) fun attestation member =>
      resolved before attestation (.inl (Array.mem_toList_iff.mp member))
  obtain ⟨attesters, attestersOk, inside⟩ := getUnslashedAttestingIndices_exists_ok
    (attestations := (state.previousEpochAttestations before).data)
    fun attestation member => resolved before attestation (.inl member)
  have amongOk : unslashedAmong state signers = .ok attesters := by
    unfold getUnslashedAttestingIndices at attestersOk
    rw [signersOk] at attestersOk
    exact attestersOk
  have filtered := amongOk
  unfold unslashedAmong at filtered
  have distinct := unslashedAmong_nodup amongOk
  let balanceAt : Nat → Nat := fun j =>
    ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
  let earliest := earliestInclusions state.validators.data.size
    ((state.previousEpochAttestations before).data.zip signers.toArray)
  obtain ⟨sizeEq, origin⟩ := earliestInclusions_size_and_mem (size := state.validators.data.size)
    (signed := (state.previousEpochAttestations before).data.zip signers.toArray)
  have lengths := mapM_ok_length signersOk
  -- Each attester has an earliest inclusion, from the list of the previous epoch.
  have ready : ∀ index ∈ attesters,
      index.toNat < (Array.replicate state.validators.data.size (0 : Gwei)).size ∧
      (∃ attestation, earliest.getD index.toNat none = some attestation ∧
        attestation.proposerIndex.toNat <
          (Array.replicate state.validators.data.size (0 : Gwei)).size ∧
        attestation.inclusionDelay ≠ 0) ∧
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardBoundBeforeAltair (balanceAt index.toNat) := by
    intro index member
    have lt := inside index member
    have listed : earliest.getD index.toNat none ≠ none := fun empty => by
      obtain ⟨list, listMember, indexMember⟩ :=
        List.mem_flatten.mp (mem_sortedSet.mp (mem_of_filterM_ok filtered member))
      obtain ⟨k, small, rfl⟩ := List.getElem_of_mem listMember
      refine (earliestInclusions_getD lt).1.mp empty
        ((state.previousEpochAttestations before).data.toList[k]'(by omega), signers[k]) ?_
        index indexMember rfl
      rw [Array.toList_zip]
      have sized : signers.length = (state.previousEpochAttestations before).data.size := by
        simpa using lengths
      exact List.mem_iff_getElem.mpr ⟨k, by simp only [List.length_zip, Array.length_toList]; omega,
        by simp⟩
    obtain ⟨attestation, found⟩ := Option.ne_none_iff_exists'.mp listed
    have stored : earliest[index.toNat]? = some (some attestation) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [sizeEq]; exact lt)]
        at found
      rw [Array.getElem?_eq_getElem (by rw [sizeEq]; exact lt)]
      simpa using found
    obtain ⟨_, pair⟩ := origin _ _ stored
    rw [Array.toList_zip] at pair
    obtain ⟨-, delayed, proposer⟩ :=
      (wellFormed before).1 attestation (Array.mem_toList_iff.mp (List.of_mem_zip pair).1)
    obtain ⟨base, based, baseLe⟩ := baseOk index _ (Array.getElem?_eq_getElem lt)
    refine ⟨by simpa using lt, ⟨attestation, found, by simpa using proposer, delayed⟩, base,
      based, ?_⟩
    simpa [balanceAt, Array.getElem?_eq_getElem lt] using baseLe
  -- A proposer can earn a share of the base reward of every signer, once for each signer.
  --
  -- So its inclusion reward is at most one bound on base rewards.
  --
  -- That bound is taken at the sum of the effective balances.
  --
  -- The weights of the attesters sum to at most the bound at the budget.
  have weights : (attesters.map fun index =>
      preset.baseRewardBoundBeforeAltair (balanceAt index.toNat)).sum ≤
        preset.baseRewardBoundBeforeAltair budget := by
    have mapped : (attesters.map fun index =>
        preset.baseRewardBoundBeforeAltair (balanceAt index.toNat)) =
        (attesters.map UInt64.toNat).map fun j =>
          preset.baseRewardBoundBeforeAltair (balanceAt j) := by
      simp
    rw [mapped]
    refine le_trans (sum_map_baseRewardBoundBeforeAltair_le balanceAt _)
      (baseRewardBoundBeforeAltair_mono (le_trans (sum_effectiveBalance_le distinct ?_) summed))
    intro j member
    obtain ⟨index, indexMember, rfl⟩ := List.mem_map.mp member
    exact inside index indexMember
  obtain ⟨rewards, folded, bounded⟩ := foldlM_addInclusionReward_exists_le quotient
    (fun index => preset.baseRewardBoundBeforeAltair (balanceAt index.toNat)) attesters
    (Array.replicate state.validators.data.size 0) ready
    fun j => by rw [replicate_getD_zero]; simp only [UInt64.toNat_zero]; omega
  refine ⟨rewards, Array.replicate state.validators.data.size 0, ?_, fun j => ?_⟩
  · simp only [getInclusionDelayDeltas, sourceOk, liftAccessor, signersOk, amongOk, totalOk,
      Except.mapError, bind, Except.bind]
    rw [folded]
    rfl
  · have := bounded j
    rw [replicate_getD_zero, UInt64.toNat_zero] at this
    omega

/-- Before Altair, one inactivity penalty succeeds at an index with a zero entry. -/
private theorem addInactivityPenalty_exists_ok
    -- A total balance, a delay of finality, the target votes and the penalties so far.
    {total delay : Gwei} {targetMatched : Array Bool}
    {penalties : Array Gwei}
    -- A validator index, its validator and its base reward, and two bounds.
    {index : ValidatorIndex} {validator : Validator} {base : Gwei}
    {ceiling epochBound : Nat}
    -- The index reads `validator` in the registry.
    (found : state.validators.data[index.toNat]? = some validator)
    -- The effective balance of the validator is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The base reward succeeds with `base`.
    (based : getBaseReward state total index = .ok base)
    -- The base reward is at most `ceiling`.
    (baseLe : base.toNat ≤ ceiling)
    -- The delay of finality is at most the epoch bound.
    (delayLe : delay.toNat ≤ epochBound)
    -- Four times `ceiling` plus the largest cap times the epoch bound fits in 64 bits.
    (fits : 4 * ceiling + preset.largestEffectiveBalance * epochBound < 2 ^ 64)
    -- The index is in the penalties.
    (inside : index.toNat < penalties.size)
    -- The entry of the index in the penalties is zero.
    (zero : penalties.getD index.toNat 0 = 0)
    -- The quotient of the proposer reward is not zero.
    (shareQuotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- The quotient of the inactivity penalty is not zero.
    (penaltyQuotient : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0) :
    -- The inactivity penalty succeeds with new penalties `next`.
    ∃ next, addInactivityPenalty state total delay targetMatched penalties index = .ok next ∧
      -- The size of the penalties stays.
      next.size = penalties.size := by
  -- Four bounds on base rewards plus the largest cap times the epoch bound must fit.
  have perEpoch : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
  have full : BASE_REWARDS_PER_EPOCH.toNat * base.toNat < 2 ^ 64 := by
    rw [perEpoch]
    omega
  have fullValue : (BASE_REWARDS_PER_EPOCH * base).toNat = 4 * base.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt full, perEpoch]
  obtain ⟨share, shareOk, -, shareAtMost⟩ := proposerReward_exists_le shareQuotient base
  have shareLe : share ≤ BASE_REWARDS_PER_EPOCH * base := by
    rw [UInt64.le_iff_toNat_le, fullValue]
    omega
  have subOk : subChecked (BASE_REWARDS_PER_EPOCH * base) share =
      .ok (BASE_REWARDS_PER_EPOCH * base - share) := by
    simp only [subChecked, shareLe, ↓reduceIte]
  obtain ⟨paid, paidOk⟩ := addDelta_exists_ok_of_zero
    (BASE_REWARDS_PER_EPOCH * base - share) inside zero
  have paidEntry : (paid.getD index.toNat 0).toNat ≤ 4 * ceiling := by
    rw [addDelta_getD paidOk, zero, UInt64.toNat_sub_of_le _ _ shareLe, fullValue]
    simp only [UInt64.toNat_zero, ↓reduceIte]
    omega
  have product := Nat.mul_le_mul capped delayLe
  have scaledFits : validator.effectiveBalance.toNat * delay.toNat < 2 ^ 64 := by omega
  obtain ⟨penalized, penalizedOk⟩ := addDelta_exists_ok (deltas := paid)
    (amount := validator.effectiveBalance * delay /
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT)
    (by rw [addDelta_size paidOk]; exact inside) (by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt scaledFits]
      have := Nat.div_le_self (validator.effectiveBalance.toNat * delay.toNat)
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
      omega)
  have validatorOk : getValidator state index = .ok validator := getValidator_eq_ok_iff.mpr found
  unfold addInactivityPenalty
  simp only [liftAccessor, based, liftArith, mulChecked_of_lt full, shareOk, subOk, paidOk,
    Except.mapError, bind, Except.bind]
  split
  · exact ⟨_, rfl, addDelta_size paidOk⟩
  · simp only [validatorOk, mulChecked_of_lt scaledFits, divChecked, penaltyQuotient, ↓reduceIte,
      penalizedOk]
    exact ⟨_, rfl, (addDelta_size penalizedOk).trans (addDelta_size paidOk)⟩

/-- Before Altair, the inactivity deltas succeed under bounds. -/
private theorem getInactivityPenaltyDeltas_exists_le
    -- A configuration, a bound on the base rewards and a bound on the epoch.
    {config : Config} {ceiling epochBound : Nat}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The quotient of the proposer reward is not zero.
    (shareQuotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- The quotient of the inactivity penalty is not zero.
    (penaltyQuotient : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0)
    -- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the length of the buffer of block roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch is at most the epoch bound.
    (horizon : (getCurrentEpoch state).toNat ≤ epochBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Each effective balance is at most the largest cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The finalized epoch is at most the previous epoch.
    (finalized : FinalizedSettled state)
    -- The committee and the signers of each recent pending attestation succeed.
    (resolved : PendingResolved config state)
    -- The total active balance succeeds with `total`.
    {total : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total)
    -- Each base reward of the registry succeeds, at most `ceiling`.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧ base.toNat ≤ ceiling)
    -- Four times `ceiling` plus the largest cap times the epoch bound fits in 64 bits.
    (fits : 4 * ceiling + preset.largestEffectiveBalance * epochBound < 2 ^ 64) :
    -- The inactivity deltas succeed.
    ∃ rewards penalties, getInactivityPenaltyDeltas config state = .ok { rewards, penalties } ∧
      -- Each penalty of the registry is at most four times `ceiling` plus that product.
      ∀ j < state.validators.data.size,
        (penalties.getD j 0).toNat ≤ 4 * ceiling + preset.largestEffectiveBalance * epochBound := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have leakOk := isInInactivityLeak_eq_ok finalized
  have delayOk := getFinalityDelay_eq_ok finalized
  -- The inactivity penalty multiplies an effective balance by the delay of finality.
  --
  -- Each effective balance must be at most the largest cap.
  --
  -- The delay is at most the current epoch, which must be at most the epoch bound.
  --
  -- Four bounds on base rewards plus the largest cap times the epoch bound must fit.
  have delayLe : (getPreviousEpoch state - state.finalizedCheckpoint.epoch).toNat ≤
      epochBound := by
    rw [UInt64.toNat_sub_of_le _ _ finalized, getPreviousEpoch_toNat]
    omega
  obtain ⟨target, targetOk, targetIn⟩ := getMatchingTargetAttestations_exists_ok before
    (.inl rfl) (getBlockRoot_exists_ok roots last room (.inl rfl))
  obtain ⟨attesters, attestersOk, -⟩ := getUnslashedAttestingIndices_exists_ok
    fun attestation member =>
      resolved before attestation (mem_recent_of_mem_source (targetIn attestation member))
  obtain ⟨⟨rewards, penalties⟩, computed⟩ :
      ∃ out, getInactivityPenaltyDeltas config state = .ok out := by
    unfold getInactivityPenaltyDeltas
    simp only [notAltair, ↓reduceDIte, leakOk, bind, Except.bind]
    split
    · obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
      have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
      have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
      simp only [targetOk, liftAccessor, attestersOk, totalOk, delayOk, eligibleOk,
        Except.mapError]
      obtain ⟨out, folded⟩ := foldlM_exists_ok_of_distinct UInt64.toNat
        (fun (last : Array Gwei) (index : ValidatorIndex) =>
          index.toNat < state.validators.data.size ∧ index.toNat < last.size ∧
            last.getD index.toNat 0 = 0)
        (step := addInactivityPenalty state total
          (getPreviousEpoch state - state.finalizedCheckpoint.epoch)
          (markIndices state.validators.data.size attesters))
        (fun last index ⟨lt, insideLast, zero⟩ => by
          obtain ⟨base, based, baseLe⟩ := baseOk index lt
          obtain ⟨next, stepped, size⟩ := addInactivityPenalty_exists_ok
            (targetMatched := markIndices state.validators.data.size attesters)
            (Array.getElem?_eq_getElem lt) (capped _ (Array.getElem_mem lt)) based baseLe
            delayLe fits insideLast zero shareQuotient penaltyQuotient
          refine ⟨next, stepped, fun other ne ⟨lt', inside', zero'⟩ => ⟨lt', ?_, ?_⟩⟩
          · rw [size]
            exact inside'
          · rw [addInactivityPenalty_getD_of_ne stepped ne]
            exact zero')
        eligible (Array.replicate state.validators.data.size 0) distinct
        (fun index member => by
          have lt := eligibleLt index member
          exact ⟨lt, by simpa using lt, replicate_getD_zero _ _⟩)
      rw [folded]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine ⟨rewards, penalties, computed, fun j inside => ?_⟩
  obtain ⟨-, leak, leakOk', outside, leaking⟩ :=
    getInactivityPenaltyDeltas_getD_of_lt_altair before within.indexable computed
  cases leak
  · rw [outside rfl j]
    simp
  · obtain ⟨_, attesters', total', delay, -, -, totalOk', delayOk', entries⟩ := leaking rfl
    obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
    obtain rfl : getPreviousEpoch state - state.finalizedCheckpoint.epoch = delay :=
      Except.ok.inj (delayOk.symm.trans delayOk')
    obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
    cases eligible
    · rw [notEligible rfl]
      simp
    · obtain ⟨base, based, value⟩ := isEligible rfl
      obtain ⟨base', based', baseLe⟩ := baseOk j.toUInt64
        (by rw [toNat_toUInt64_of_lt within inside]; exact inside)
      obtain rfl : base = base' := Except.ok.inj (based.symm.trans based')
      have perEpoch : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
      have product := Nat.mul_le_mul (capped _ (Array.getElem_mem inside)) delayLe
      have scaled := Nat.div_le_self
        (state.validators.data[j].effectiveBalance.toNat *
          (getPreviousEpoch state - state.finalizedCheckpoint.epoch).toNat)
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
      have shared := Nat.div_le_self base.toNat preset.PROPOSER_REWARD_QUOTIENT.toNat
      rw [value, perEpoch]
      generalize base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat = share at shared ⊢
      generalize state.validators.data[j].effectiveBalance.toNat *
        (getPreviousEpoch state - state.finalizedCheckpoint.epoch).toNat /
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat = extra at scaled ⊢
      split <;> omega

/-- The sums of four lists of deltas succeed when the lists cover the size and each sum fits. -/
private theorem sumDeltas_exists_ok {size : Nat} {first second third fourth : Array Gwei}
    (sizes : size ≤ first.size ∧ size ≤ second.size ∧ size ≤ third.size ∧ size ≤ fourth.size)
    (fits : ∀ j < size, (first.getD j 0).toNat + (second.getD j 0).toNat +
      (third.getD j 0).toNat + (fourth.getD j 0).toNat < 2 ^ 64) :
    ∃ result, sumDeltas size first second third fourth = .ok result := by
  refine array_mapM_exists_ok fun j member => ?_
  have inside : j < size := by simpa using member
  have a : j < first.size := by omega
  have b : j < second.size := by omega
  have c : j < third.size := by omega
  have d : j < fourth.size := by omega
  have sum := fits j inside
  have one : (first.getD j 0).toNat + (second.getD j 0).toNat < 2 ^ 64 := by omega
  have two : (first.getD j 0 + second.getD j 0).toNat + (third.getD j 0).toNat < 2 ^ 64 := by
    rw [toNat_add_of_lt one]
    omega
  have three : (first.getD j 0 + second.getD j 0 + third.getD j 0).toNat +
      (fourth.getD j 0).toNat < 2 ^ 64 := by
    rw [toNat_add_of_lt two, toNat_add_of_lt one]
    omega
  exact ⟨first.getD j 0 + second.getD j 0 + third.getD j 0 + fourth.getD j 0, by
    simp only [liftAccessor, liftArith, rewardEntry_of_lt a 0, rewardEntry_of_lt b 0,
      rewardEntry_of_lt c 0, rewardEntry_of_lt d 0, addChecked_of_lt one, addChecked_of_lt two,
      addChecked_of_lt three, Except.mapError, bind, Except.bind]⟩

/-- Before Altair, the rewards and penalties succeed under bounds on the state and the epoch. -/
theorem processRewardsAndPenalties_total_of_lt_altair
    -- Two bounds limit the balances and the epoch; `state` is after justification and finalization.
    {config : Config} {budget epochBound : Nat}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The divisors of the preset are positive.
    (positive : preset.DivisorsPositive)
    -- An epoch has two slots at least, and its buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The bounds before Altair fit in 64 bits.
    (fit : RewardsFitBeforeAltair preset budget epochBound)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the length of that buffer is below 2^64.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch is at most the epoch bound.
    (horizon : (getCurrentEpoch state).toNat ≤ epochBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry and the balances have one entry for each validator.
    (matched : BalancesMatch state)
    -- Each effective balance is at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The committee and the signers of each recent pending attestation succeed.
    (resolved : PendingResolved config state)
    -- Each recent pending attestation is as inclusion in a block stored it.
    (wellFormed : PendingWellFormed state) :
    -- The rewards and penalties succeed with a state `after`.
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      -- Each balance of `after` is at most the ceiling on the balances after the rewards.
      ∀ balance ∈ after.balances.data,
        balance.toNat ≤ preset.rewardsCeilingBeforeAltair budget := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · refine ⟨state, processRewardsAndPenalties_genesis config genesis, fun balance member => ?_⟩
    have := funded balance member
    unfold Preset.rewardsCeilingBeforeAltair
    omega
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  have rewardsFit := fit.rewards
  have penaltiesFit := fit.penalties
  rw [Nat.mul_assoc] at rewardsFit
  obtain ⟨total, totalOk, low, -⟩ :=
    getTotalActiveBalance_exists_ok within (Nat.lt_of_le_of_lt summed budgetLt)
  -- Each base reward succeeds, at most its bound, and so at most the bound at the largest cap.
  have baseAt : ∀ (index : ValidatorIndex) (validator : Validator),
      state.validators.data[index.toNat]? = some validator →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardBoundBeforeAltair validator.effectiveBalance.toNat :=
    fun index validator found => getBaseReward_exists_le_of_lt_altair before positive.increment
      fit.product low found (capped _ (Array.mem_of_getElem? found))
  have baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance :=
    fun index lt => by
      obtain ⟨base, based, baseLe⟩ := baseAt index _ (Array.getElem?_eq_getElem lt)
      exact ⟨base, based,
        le_trans baseLe (baseRewardBoundBeforeAltair_mono (capped _ (Array.getElem_mem lt)))⟩
  have one := one_le_budgetIncrements positive.increment budget
  have productFits : preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance *
      preset.budgetIncrements budget < 2 ^ 64 := by omega
  -- The source, target and head deltas read the matching votes of the previous epoch.
  have previousResolved : ∀ attestation ∈ (state.previousEpochAttestations before).data,
      ∃ signers, getPendingAttestingIndices config state attestation = .ok signers :=
    fun attestation member => resolved before attestation (.inl member)
  have sourceOk := getMatchingSourceAttestations_eq_ok (state := state) before (.inl rfl)
  rw [previousSource_eq before genesis] at sourceOk
  -- The target is the block root at the first slot of the previous epoch.
  -- A vote matches the target when its target is that root.
  obtain ⟨target, targetOk, targetIn⟩ := getMatchingTargetAttestations_exists_ok before
    (.inl rfl) (getBlockRoot_exists_ok roots last room (.inl rfl))
  simp only [previousSource_eq before genesis] at targetIn
  -- It matches the head when its head is also the block root at its own slot.
  obtain ⟨head, headOk, headIn⟩ :=
    getMatchingHeadAttestations_exists_ok before roots last room genesis wellFormed
  obtain ⟨sourceRewards, sourcePenalties, sourceDeltas, sourceLe⟩ :=
    getAttestationComponentDeltas_exists_le within summed budgetLt finalized totalOk
      positive.increment baseOk productFits previousResolved
  obtain ⟨targetRewards, targetPenalties, targetDeltas, targetLe⟩ :=
    getAttestationComponentDeltas_exists_le within summed budgetLt finalized totalOk
      positive.increment baseOk productFits fun attestation member =>
        previousResolved attestation (targetIn _ member)
  obtain ⟨headRewards, headPenalties, headDeltas, headLe⟩ :=
    getAttestationComponentDeltas_exists_le within summed budgetLt finalized totalOk
      positive.increment baseOk productFits fun attestation member =>
        previousResolved attestation (headIn _ member)
  obtain ⟨inclusionRewards, inclusionPenalties, inclusionOk, inclusionLe⟩ :=
    getInclusionDelayDeltas_exists_le before positive.proposerReward genesis summed (by omega)
      totalOk baseAt resolved wellFormed
  obtain ⟨inactivityRewards, inactivityPenalties, inactivityOk, inactivityLe⟩ :=
    getInactivityPenaltyDeltas_exists_le (config := config) before positive.proposerReward
      positive.inactivityQuotient roots last room horizon within capped finalized resolved
      totalOk baseOk (by omega)
  -- The sums of the rewards and of the penalties fit.
  have sizes := getAttestationComponentDeltas_size sourceDeltas
  have targetSize := getAttestationComponentDeltas_size targetDeltas
  have headSize := getAttestationComponentDeltas_size headDeltas
  have inclusionSize := getInclusionDelayDeltas_size inclusionOk
  have inactivitySize := getInactivityPenaltyDeltas_size inactivityOk
  obtain ⟨rewards, rewardsOk⟩ := sumDeltas_exists_ok (size := state.validators.data.size)
    (first := sourceRewards) (second := targetRewards) (third := headRewards)
    (fourth := inclusionRewards)
    ⟨sizes.1.ge, targetSize.1.ge, headSize.1.ge, inclusionSize.1.ge⟩ fun j lt => by
      have := (sourceLe j lt).1
      have := (targetLe j lt).1
      have := (headLe j lt).1
      have := inclusionLe j
      omega
  obtain ⟨penalties, penaltiesOk⟩ := sumDeltas_exists_ok (size := state.validators.data.size)
    (first := sourcePenalties) (second := targetPenalties) (third := headPenalties)
    (fourth := inactivityPenalties)
    ⟨sizes.2.ge, targetSize.2.ge, headSize.2.ge, inactivitySize.2.ge⟩ fun j lt => by
      have := (sourceLe j lt).2
      have := (targetLe j lt).2
      have := (headLe j lt).2
      have := inactivityLe j lt
      omega
  have deltasOk : getAttestationDeltas config state before = .ok { rewards, penalties } := by
    simp only [getAttestationDeltas, getSourceDeltas, getTargetDeltas, getHeadDeltas, sourceOk,
      targetOk, headOk, sourceDeltas, targetDeltas, headDeltas, inclusionOk, inactivityOk,
      rewardsOk, penaltiesOk, bind, Except.bind, pure, Except.pure]
  -- Each balance plus its reward fits, so the deltas apply.
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt within preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  obtain ⟨after, applied⟩ := applyAllDeltas_exists_ok (rewards := rewards)
    (penalties := penalties) matched small
    (sumDeltas_size rewardsOk).1.ge (sumDeltas_size penaltiesOk).1.ge fun i inside => by
      have inRegistry : i < state.validators.data.size := by
        unfold BalancesMatch at matched
        omega
      have entry := sumDeltas_getD rewardsOk i
      simp only [inRegistry, ↓reduceIte] at entry
      have := funded _ (Array.getElem_mem inside)
      have := (sourceLe i inRegistry).1
      have := (targetLe i inRegistry).1
      have := (headLe i inRegistry).1
      have := inclusionLe i
      omega
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  refine ⟨after, ?_, fun balance member => ?_⟩
  · simp only [processRewardsAndPenalties, genesis, notAltair, ↓reduceIte, ↓reduceDIte, deltasOk,
      bind, Except.bind]
    exact applied
  -- Each balance after the step is at most the old balance plus its reward.
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have each := applyAllDeltas_balances applied i
  by_cases inRegistry : i < state.validators.data.size
  · obtain ⟨old, found, fits, raised⟩ := each.1 inRegistry
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at raised
    rw [raised, toNat_saturatingSub, toNat_add_of_lt fits]
    have entry := sumDeltas_getD rewardsOk i
    simp only [inRegistry, ↓reduceIte] at entry
    have := funded old (Array.mem_of_getElem? found)
    have := (sourceLe i inRegistry).1
    have := (targetLe i inRegistry).1
    have := (headLe i inRegistry).1
    have := inclusionLe i
    unfold Preset.rewardsCeilingBeforeAltair
    rw [Nat.mul_assoc]
    omega
  · -- Past the registry there is no balance, as the registry has one balance for each validator.
    have past := each.2 (Nat.le_of_not_lt inRegistry)
    unfold BalancesMatch at matched
    rw [Array.getElem?_eq_getElem inside, Array.getElem?_eq_none (by omega)] at past
    exact absurd past (Option.some_ne_none _)

end EthLib.Consensus
