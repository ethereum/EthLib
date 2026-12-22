module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.Totality.Inactivity
public import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: the rewards and penalties succeed from Altair

From Altair the step computes the deltas of each participation flag, then those of inactivity.

It then applies each list of deltas to the balances in turn.

Its checked operations are products, sums and divisions of 64-bit integers.

The bounds on the presets and configurations are named here, with mainnet and minimal as cases.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The largest cap on an effective balance, at any fork and for any credentials. -/
def Preset.largestEffectiveBalance (preset : Preset) : Nat :=
  max preset.MAX_EFFECTIVE_BALANCE.toNat
    (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)

/-- The cap on the effective balance of a validator is at most the largest cap. -/
theorem maxEffectiveBalanceAtFork_le_largestEffectiveBalance (preset : Preset)
    (fork : Base.Fork) (validator : Validator) :
    (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
      preset.largestEffectiveBalance := by
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance Preset.largestEffectiveBalance
  split
  · split <;> omega
  · omega

/-- From Altair, a bound on the base reward of a validator.

It counts the whole increments of the largest cap.

Each of them earns the reward of one increment at the smallest total active balance.

That total is one increment. -/
def Preset.baseRewardCeiling (preset : Preset) : Nat :=
  -- A base reward is the whole increments of an effective balance, times the reward of each.
  --
  -- That reward is the increment times a factor, over the square root of the total active balance.
  --
  -- The total is at least one increment, so the reward of one increment is at most its value there.
  preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)

/-- The whole increments of a budget, or of one increment if the budget is smaller.

A total balance of the step is at most one increment or the budget, so it has at most these. -/
def Preset.budgetIncrements (preset : Preset) (budget : Nat) : Nat :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- From Altair, a ceiling on the balances after the rewards of one epoch.

It is the budget plus a bound on the rewards of the three flags for one validator.

The inactivity deltas carry no rewards, so they add nothing. -/
def Preset.rewardsCeiling (preset : Preset) (budget : Nat) : Nat :=
  -- The reward of a flag multiplies the base reward by the weight of the flag.
  --
  -- It also multiplies by the increments that set the flag, which the budget bounds.
  --
  -- These increments are those of the previous epoch, while the total is that of the current one.
  --
  -- So the first can exceed the second, and the bound does not use the square root of the total.
  --
  -- Each flag earns at most the base reward bound, times its weight.
  --
  -- That product is multiplied by the increments of the budget.
  --
  -- The sum of these products over the three flags is then divided by the weight denominator, 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  budget + preset.baseRewardCeiling * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum *
    preset.budgetIncrements budget / WEIGHT_DENOMINATOR.toNat

/-- From Altair, the bounds under which the rewards and penalties fit in 64 bits.

The budget bounds the balances and the sum of the effective balances.

The score bound bounds the inactivity scores. -/
structure RewardsFit (preset : Preset) (config : Config) (budget scoreBound : Nat) : Prop where
  -- The increment times the base reward factor must fit.
  perIncrement :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  -- So must the increments of the budget times the weight denominator, 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  activeIncrements : preset.budgetIncrements budget * WEIGHT_DENOMINATOR.toNat < 2 ^ 64
  -- The base reward bound times the weight of a flag times the increments of the budget must fit.
  flagNumerator : ∀ weight ∈ PARTICIPATION_FLAG_WEIGHTS,
    preset.baseRewardCeiling * weight.toNat * preset.budgetIncrements budget < 2 ^ 64
  -- A balance of the budget plus the rewards of the three flags must fit.
  --
  -- Those rewards are at most that product summed over the weights, divided by 64.
  flagRewards : preset.rewardsCeiling budget < 2 ^ 64
  -- The inactivity penalty multiplies the effective balance by the inactivity score.
  --
  -- So the largest cap times the score bound must fit.
  --
  -- The scores must then stay small, which bounds the epochs of a run.
  scorePenalty : preset.largestEffectiveBalance * scoreBound < 2 ^ 64
  -- So must the score bias times the inactivity penalty quotient of each fork.
  penaltyQuotient : ∀ fork : Base.Fork, config.INACTIVITY_SCORE_BIAS.toNat *
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat < 2 ^ 64

/-- Under the bounds, the budget is below 2^64. -/
theorem RewardsFit.budget_lt {preset : Preset} {config : Config} {budget scoreBound : Nat}
    (fit : RewardsFit preset config budget scoreBound) : budget < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit.flagRewards

/-- The rewards of mainnet fit under a budget of 2^57 Gwei and scores up to 2^23.

That budget is about 1.44 * 10^8 ETH.

The score bound is the score bias times 2^21 epochs. -/
theorem rewardsFit_mainnet : RewardsFit Preset.mainnet Config.mainnet (2 ^ 57) (2 ^ 23) := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · decide
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

/-- On mainnet, the ceiling on the balances after the rewards is below 2^63.

The budget is 2^57 Gwei. -/
theorem rewardsCeiling_mainnet : Preset.mainnet.rewardsCeiling (2 ^ 57) < 2 ^ 63 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

/-- On minimal, the ceiling on the balances after the rewards is below 2^63.

The budget is 2^57 Gwei. -/
theorem rewardsCeiling_minimal : Preset.minimal.rewardsCeiling (2 ^ 57) < 2 ^ 63 := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

/-- The rewards of minimal fit under a budget of 2^57 Gwei and scores up to 2^23. -/
theorem rewardsFit_minimal : RewardsFit Preset.minimal Config.minimal (2 ^ 57) (2 ^ 23) := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · decide
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The reward of one increment succeeds when the total is at least one positive increment.

It is then at most its value at a total of one increment. -/
theorem getBaseRewardPerIncrement_le (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) :
    ∃ per, getBaseRewardPerIncrement preset total = .ok per ∧
      per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have root := toNat_integerSquareroot total
  have rootLow := Nat.sqrt_le_sqrt lowNat
  have rootPos := Nat.sqrt_pos.mpr incPos
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  refine ⟨preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
    integerSquareroot total, ?_, ?_⟩
  · simp only [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nonzero, ite_false, Except.mapError]
  · rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fits, root]
    exact Nat.div_le_div_left rootLow rootPos

/-- From Altair, the base reward of a validator under the largest cap succeeds. -/
theorem getBaseReward_le
    -- The fork is Altair or later, with a total balance and a reward per increment.
    (altair : .altair ≤ fork) {total per : Gwei}
    -- The reward of one increment at that total is `per`.
    (perOk : getBaseRewardPerIncrement preset total = .ok per)
    -- It is at most its value at a total of one increment.
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)
    -- The bound on the base reward is below `2^64`.
    (fits : preset.baseRewardCeiling < 2 ^ 64)
    {index : ValidatorIndex} {validator : Validator}
    -- The registry holds `validator` at `index`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its effective balance is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance) :
    -- The base reward succeeds.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- It is at most the bound.
      base.toNat ≤ preset.baseRewardCeiling := by
  have bound : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      per.toNat ≤ preset.baseRewardCeiling := by
    rw [UInt64.toNat_div]
    exact Nat.mul_le_mul (Nat.div_le_div_right capped) perLe
  refine ⟨validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT * per, ?_, ?_⟩
  · simp only [getBaseReward, getValidator, found, altair, ↓reduceIte, perOk, liftArith,
      mulChecked_of_lt (Nat.lt_of_le_of_lt bound fits), bind, Except.bind, Except.mapError]
  · rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits)]
    exact bound

/-- Adding an amount to the deltas succeeds when the index is inside and the sum fits. -/
theorem addDelta_exists_ok {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (inside : index.toNat < deltas.size)
    (fits : (deltas.getD index.toNat 0).toNat + amount.toNat < 2 ^ 64) :
    ∃ result, addDelta deltas index amount = .ok result := by
  have entry : deltas.getD index.toNat 0 = deltas[index.toNat] := by
    simp [Array.getD_eq_getD_getElem?, inside]
  rw [entry] at fits
  refine ⟨deltas.set index.toNat (deltas[index.toNat] + amount) inside, ?_⟩
  simp only [addDelta, inside, ↓reduceDIte, liftAccessor, liftArith, addChecked_of_lt fits,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Adding an amount to a zero entry of the deltas succeeds. -/
theorem addDelta_exists_ok_of_zero {deltas : Array Gwei} {index : ValidatorIndex}
    (amount : Gwei) (inside : index.toNat < deltas.size)
    (zero : deltas.getD index.toNat 0 = 0) :
    ∃ result, addDelta deltas index amount = .ok result :=
  addDelta_exists_ok inside (by rw [zero, UInt64.toNat_zero, Nat.zero_add]; exact amount.toNat_lt)

/-- One step of the deltas of a flag succeeds at an index whose two entries are zero. -/
theorem addFlagDelta_exists_ok
    -- A flag, the marks of the participants, the total balance and two counts of increments.
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    -- The test for a leak succeeds.
    {leak : Bool} (leaking : isInInactivityLeak state = .ok leak)
    -- The active increments times `WEIGHT_DENOMINATOR` are below `2^64`.
    (active : activeIncrements.toNat * WEIGHT_DENOMINATOR.toNat < 2 ^ 64)
    -- The active increments are positive.
    (activePos : 0 < activeIncrements.toNat)
    -- The rewards, the penalties, an index and its base reward.
    {rewards penalties : Array Gwei} {index : ValidatorIndex} {base : Gwei}
    -- The base reward at `index` succeeds.
    (based : getBaseReward state total index = .ok base)
    -- The base reward times the weight of the flag is below `2^64`.
    (weighted : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat < 2 ^ 64)
    -- That product times the participating increments is below `2^64`.
    (fits : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
      participatingIncrements.toNat < 2 ^ 64)
    -- The index is inside the rewards.
    (insideRewards : index.toNat < rewards.size)
    -- The index is inside the penalties.
    (insidePenalties : index.toNat < penalties.size)
    -- Its reward entry is zero.
    (zeroRewards : rewards.getD index.toNat 0 = 0)
    -- Its penalty entry is zero.
    (zeroPenalties : penalties.getD index.toNat 0 = 0) :
    -- The step succeeds with some `next`.
    ∃ next, addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements { rewards, penalties } index = .ok next ∧
        -- It keeps the sizes of the two arrays.
        next.rewards.size = rewards.size ∧ next.penalties.size = penalties.size := by
  -- The base reward times the weight, and that times the participating increments, must fit.
  have weightOk := mulChecked_of_lt weighted
  have product : (base * PARTICIPATION_FLAG_WEIGHTS[flagIndex]).toNat *
      participatingIncrements.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt weighted]
    exact fits
  have numeratorOk := mulChecked_of_lt product
  -- The active increments times the weight denominator must fit and be positive.
  have denominatorOk := mulChecked_of_lt active
  have nonzero : activeIncrements * WEIGHT_DENOMINATOR ≠ 0 := fun zero => by
    have := congrArg UInt64.toNat zero
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt active, UInt64.toNat_zero, denominator] at this
    omega
  obtain ⟨penalized, penalizedOk⟩ := addDelta_exists_ok_of_zero
    (base * PARTICIPATION_FLAG_WEIGHTS[flagIndex] / WEIGHT_DENOMINATOR) insidePenalties
    zeroPenalties
  obtain ⟨rewarded, rewardedOk⟩ := addDelta_exists_ok_of_zero
    (base * PARTICIPATION_FLAG_WEIGHTS[flagIndex] * participatingIncrements /
      (activeIncrements * WEIGHT_DENOMINATOR)) insideRewards zeroRewards
  simp only [addFlagDelta, based, leaking, liftAccessor, liftArith, weightOk, numeratorOk,
    denominatorOk, divChecked, nonzero, ite_false, Except.mapError, bind, Except.bind,
    rewardedOk, penalizedOk]
  split
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, addDelta_size rewardedOk, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, addDelta_size penalizedOk⟩

/-- A product of two positive 64-bit integers that fits is not zero. -/
private theorem mul_ne_zero_of_lt {a b : UInt64} (left : a ≠ 0) (right : b ≠ 0)
    (fits : a.toNat * b.toNat < 2 ^ 64) : a * b ≠ 0 := fun zero => by
  have := congrArg UInt64.toNat zero
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits, UInt64.toNat_zero] at this
  rcases Nat.mul_eq_zero.mp this with first | second
  · exact left (UInt64.toNat_inj.mp (by simpa using first))
  · exact right (UInt64.toNat_inj.mp (by simpa using second))

/-- From Altair, one step of the inactivity penalties succeeds at an index with a zero entry. -/
private theorem addInactivityScorePenalty_exists_ok
    -- The fork is Altair or later.
    {config : Config} (altair : .altair ≤ fork)
    -- The marks of the target, the penalties, an index, its validator, its score and a bound.
    {targetMatched : Array Bool} {penalties : Array Gwei} {index : ValidatorIndex}
    {validator : Validator} {score : UInt64} {scoreBound : Nat}
    -- The validator is at `index`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its effective balance is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- Its score is at `index`.
    (read : (state.inactivityScores altair).data[index.toNat]? = some score)
    -- The score is at most the bound.
    (scored : score.toNat ≤ scoreBound)
    -- The largest cap times the bound is below `2^64`.
    (fits : preset.largestEffectiveBalance * scoreBound < 2 ^ 64)
    -- The score bias times the inactivity penalty quotient is below `2^64`.
    (quotient : config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat < 2 ^ 64)
    -- The score bias is not 0.
    (biased : config.INACTIVITY_SCORE_BIAS ≠ 0)
    -- The inactivity penalty quotient is not 0.
    (positive : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0)
    -- The index is inside the penalties.
    (inside : index.toNat < penalties.size)
    -- Its penalty entry is zero.
    (zero : penalties.getD index.toNat 0 = 0) :
    -- The step succeeds with some `next`.
    ∃ next, addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next ∧
      -- It keeps the size of the penalties.
      next.size = penalties.size := by
  -- The largest cap times that bound must fit.
  have product : validator.effectiveBalance.toNat * score.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul capped scored) fits
  -- The score bias times the quotient must fit, and both must be positive.
  have nonzero := mul_ne_zero_of_lt biased positive quotient
  obtain ⟨penalized, penalizedOk⟩ := addDelta_exists_ok_of_zero
    (validator.effectiveBalance * score /
      (config.INACTIVITY_SCORE_BIAS * (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT))
    inside zero
  unfold addInactivityScorePenalty
  split
  · exact ⟨_, rfl, rfl⟩
  · simp only [getValidator, found, read, liftAccessor, liftArith, mulChecked_of_lt product,
      mulChecked_of_lt quotient, divChecked, nonzero, ite_false, Except.mapError, bind,
      Except.bind, penalizedOk]
    exact ⟨_, rfl, addDelta_size penalizedOk⟩

/-- Some deltas apply when each balance of the registry plus its reward fits in 64 bits.

Each validator must have a balance, a reward and a penalty.

The registry must have fewer than 2^64 validators. -/
theorem applyAllDeltas_exists_ok {rewards penalties : Array Gwei}
    (matched : BalancesMatch state) (small : state.validators.data.size < 2 ^ 64)
    (rewardSize : state.validators.data.size ≤ rewards.size)
    (penaltySize : state.validators.data.size ≤ penalties.size)
    (fits : ∀ i (inside : i < state.balances.data.size),
      state.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64) :
    ∃ after, applyAllDeltas state { rewards, penalties } = .ok after := by
  unfold applyAllDeltas BalancesMatch at *
  refine foldlM_exists_ok_of_distinct id (fun (last : BeaconState preset fork) i =>
      ∃ inside : i < last.balances.data.size, i < 2 ^ 64 ∧ i < rewards.size ∧
        i < penalties.size ∧ last.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64)
    (fun last i ⟨inside, lt, reward, penalty, fit⟩ => ?_) _ state
    (by simpa using List.nodup_range) ?_
  · intro i member
    have lt := List.mem_range.mp member
    exact ⟨by omega, by omega, by omega, by omega, fits i (by omega)⟩
  · refine ⟨_, applyDeltas_eq_ok_iff.mpr ⟨lt, reward, penalty, inside, fit, rfl⟩,
      fun j other ⟨insideJ, ltJ, rj, pj, fitJ⟩ => ?_⟩
    have ne : i ≠ j := fun same => other same.symm
    exact ⟨by simpa [BeaconState.putBalance] using insideJ, ltJ, rj, pj,
      by simpa [BeaconState.putBalance, Array.getElem_set, ne] using fitJ⟩

/-- A list of deltas applies in turn when each balance plus all its rewards fits in 64 bits. -/
private theorem foldlM_applyAllDeltas_exists_ok
    -- A bound on the balances.
    {cap : Nat} :
    -- For a list of pairs of rewards and penalties, and a state.
    ∀ (deltas : List RewardsAndPenalties) (state : BeaconState preset fork),
      -- There is one balance for each validator, and fewer than `2^64` validators.
      BalancesMatch state → state.validators.data.size < 2 ^ 64 →
      -- Each array of rewards and of penalties has one entry for each validator.
      (∀ delta ∈ deltas, delta.rewards.size = state.validators.data.size ∧
        delta.penalties.size = state.validators.data.size) →
      -- Each balance plus all its rewards is below `2^64`.
      (∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
        (deltas.map fun delta => (delta.rewards.getD i 0).toNat).sum < 2 ^ 64) →
      -- Each balance plus all its rewards is at most the bound.
      (∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
        (deltas.map fun delta => (delta.rewards.getD i 0).toNat).sum ≤ cap) →
      -- The deltas apply in turn, with some `after`.
      ∃ after, deltas.foldlM applyAllDeltas state = .ok after ∧
        -- Each balance after the deltas is at most the bound.
        ∀ balance ∈ after.balances.data, balance.toNat ≤ cap
  | [], state, _, _, _, _, bounded =>
    ⟨state, rfl, fun balance member => by
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
      simpa using bounded i inside⟩
  | { rewards, penalties } :: rest, state, matched, small, lengths, fits, bounded => by
    obtain ⟨rs, ps⟩ := lengths _ List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits bounded
    obtain ⟨middle, applied⟩ := applyAllDeltas_exists_ok (rewards := rewards)
      (penalties := penalties) matched small rs.ge ps.ge fun i inside => by
        have := fits i inside
        omega
    have sizes := sameSizes_applyAllDeltas applied
    have matchedMiddle := balancesMatch_of_sameSizes sizes matched
    have grown : ∀ i (old : i < state.balances.data.size) (new : i < middle.balances.data.size),
        middle.balances.data[i].toNat ≤ state.balances.data[i].toNat +
          (rewards.getD i 0).toNat := by
      intro i old new
      have inRegistry : i < state.validators.data.size := by
        unfold BalancesMatch at matched
        omega
      obtain ⟨balance, found, fit, raised⟩ := (applyAllDeltas_balances applied i).1 inRegistry
      have oldEq : state.balances.data[i] = balance :=
        Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans found)
      have newEq : middle.balances.data[i] =
          saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0) := by
        simpa [Array.getElem?_eq_getElem new] using raised
      rw [newEq, oldEq, toNat_saturatingSub, toNat_add_of_lt fit]
      omega
    have inside_of : ∀ i, i < middle.balances.data.size → i < state.balances.data.size := by
      intro i inside
      have := sizes.1
      unfold BalancesMatch at matched matchedMiddle
      omega
    obtain ⟨out, folded, outBounded⟩ := foldlM_applyAllDeltas_exists_ok (cap := cap) rest middle
      matchedMiddle (by rw [sizes.1]; exact small)
      (fun d mem => by rw [sizes.1]; exact lengths d (List.mem_cons_of_mem _ mem))
      (fun i inside => by
        have := fits i (inside_of i inside)
        have := grown i (inside_of i inside) inside
        omega)
      (fun i inside => by
        have := bounded i (inside_of i inside)
        have := grown i (inside_of i inside) inside
        omega)
    exact ⟨out, by rw [List.foldlM_cons, applied]; exact folded, outBounded⟩

/-- The whole increments of a budget are at least one, for a positive increment. -/
theorem one_le_budgetIncrements (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (budget : Nat) : 1 ≤ preset.budgetIncrements budget := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  exact Nat.div_pos (Nat.le_max_left _ _) incPos

/-- Under the bounds and for a positive increment, the ceiling on base rewards is below `2^64`. -/
theorem RewardsFit.baseRewardCeiling_lt {config : Config} {budget scoreBound : Nat}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (fit : RewardsFit preset config budget scoreBound) : preset.baseRewardCeiling < 2 ^ 64 := by
  -- The source weight and the budget increments are positive, so the product bounds the ceiling.
  have numerator := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
    (n := 0) (by decide))
  have weight : 0 < PARTICIPATION_FLAG_WEIGHTS[0].toNat := by decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ weight)
    (Nat.le_mul_of_pos_right _ (one_le_budgetIncrements positive budget))) numerator

/-- An amount up to the budget or one increment has at most the whole increments of the budget. -/
theorem toNat_div_le_budgetIncrements {amount : Gwei} {budget : Nat}
    (bounded : amount.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget) :
    (amount / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ preset.budgetIncrements budget := by
  rw [UInt64.toNat_div]
  exact Nat.div_le_div_right bounded

/-- From Altair, the deltas of a flag succeed under bounds. -/
private theorem getFlagIndexDeltas_exists_ok
    -- A budget and a bound on the scores.
    {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- The total active balance is `total`.
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- It is at most the budget or one increment.
    (high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)
    -- Each base reward of the registry succeeds, at most the bound on base rewards.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling)
    -- A flag.
    (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    -- The deltas of the flag succeed.
    ∃ deltas, getFlagIndexDeltas state altair flagIndex = .ok deltas := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨participating, participatingOk, inRange⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair flagIndex.val.toUInt64 (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized
  obtain ⟨participatingBalance, balanceOk, balanceLe⟩ :=
    getTotalBalance_exists_ok inRange (Nat.lt_of_le_of_lt summed budgetLt)
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
  have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
  have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
  have leakOk := isInInactivityLeak_eq_ok finalized
  -- The increments that set the flag, and the active ones, are at most those of the budget.
  have participatingLe : (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget := toNat_div_le_budgetIncrements (by omega)
  have activeLe : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget := toNat_div_le_budgetIncrements high
  have activePos : 0 < (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_pos (UInt64.le_iff_toNat_le.mp low) incPos
  have activeFits : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      WEIGHT_DENOMINATOR.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ activeLe) fit.activeIncrements
  have numerator := fit.flagNumerator _ (List.getElem_mem flagIndex.isLt)
  have one := one_le_budgetIncrements positive budget
  obtain ⟨deltas, folded⟩ := foldlM_exists_ok_of_distinct UInt64.toNat
    (fun (deltas : RewardsAndPenalties) (index : ValidatorIndex) =>
      index.toNat < state.validators.data.size ∧ index.toNat < deltas.rewards.size ∧
        index.toNat < deltas.penalties.size ∧ deltas.rewards.getD index.toNat 0 = 0 ∧
          deltas.penalties.getD index.toNat 0 = 0)
    (step := addFlagDelta state flagIndex
      (markIndices state.validators.data.size participating) total
      (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT)
      (total / preset.EFFECTIVE_BALANCE_INCREMENT))
    (fun ⟨rewards, penalties⟩ index ⟨lt, insideRewards, insidePenalties, zeroRewards,
        zeroPenalties⟩ => by
      obtain ⟨base, based, baseLe⟩ := baseOk index lt
      have fits : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
          (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) participatingLe)
          numerator
      have weighted : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ one)
          (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) (Nat.le_refl _))
            numerator)
      obtain ⟨next, stepped, sizeRewards, sizePenalties⟩ := addFlagDelta_exists_ok
        (participated := markIndices state.validators.data.size participating) leakOk
        activeFits activePos based weighted fits insideRewards insidePenalties zeroRewards
        zeroPenalties
      refine ⟨next, stepped, fun other ne ⟨lt', insideRewards', insidePenalties', zeroRewards',
        zeroPenalties'⟩ => ?_⟩
      have kept := addFlagDelta_getD_of_ne stepped ne
      simp only [Prod.mk.injEq] at kept
      exact ⟨lt', by rw [sizeRewards]; exact insideRewards',
        by rw [sizePenalties]; exact insidePenalties', kept.1.trans zeroRewards',
        kept.2.trans zeroPenalties'⟩)
    eligible
      { rewards := Array.replicate state.validators.data.size 0
        penalties := Array.replicate state.validators.data.size 0 }
      distinct
    (fun index member => by
      have lt := eligibleLt index member
      exact ⟨lt, by simpa using lt, by simpa using lt, replicate_getD_zero _ _,
        replicate_getD_zero _ _⟩)
  refine ⟨deltas, ?_⟩
  simp only [getFlagIndexDeltas, liftAccessor, participatingOk, balanceOk, totalOk, eligibleOk,
    Except.mapError, bind, Except.bind]
  exact folded

/-- A quotient by a positive multiple of a divisor, times that divisor, is at most the dividend. -/
private theorem div_mul_mul_le {dividend factor divisor bound : Nat} (pos : 0 < factor)
    (le : dividend ≤ bound) : dividend / (factor * divisor) * divisor ≤ bound := by
  have scaled := Nat.div_mul_le_self dividend (factor * divisor)
  have grow := Nat.mul_le_mul_left (dividend / (factor * divisor))
    (Nat.le_mul_of_pos_left divisor pos)
  omega

/-- From Altair, each reward of a flag times the weight denominator is at most a bound. -/
private theorem getFlagIndexDeltas_reward_le
    -- A budget and a bound on the scores.
    {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- The total active balance is `total`.
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- Each base reward of the registry succeeds, at most the bound on base rewards.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling)
    -- The value `flagIndex` is a flag, and `rewards` and `penalties` are arrays of Gwei.
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas state altair flagIndex = .ok { rewards, penalties })
    -- A position of the registry.
    (j : Nat) (inside : j < state.validators.data.size) :
    -- The reward times the denominator is at most the base bound times the weight and increments.
    (rewards.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤ preset.baseRewardCeiling *
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * preset.budgetIncrements budget := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨participating, participatingBalance, total', participatingOk, balanceOk, totalOk',
    entries⟩ := getFlagIndexDeltas_getD within.indexable computed
  obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain ⟨participating', participatingOk', inRange⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair flagIndex.val.toUInt64 (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized
  obtain rfl : participating = participating' :=
    Except.ok.inj (participatingOk.symm.trans participatingOk')
  obtain ⟨participatingBalance', balanceOk', balanceLe⟩ :=
    getTotalBalance_exists_ok inRange (Nat.lt_of_le_of_lt summed budgetLt)
  obtain rfl : participatingBalance = participatingBalance' :=
    Except.ok.inj (balanceOk.symm.trans balanceOk')
  have participatingLe : participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      preset.budgetIncrements budget := Nat.div_le_div_right (by omega)
  have activePos : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp low) incPos
  obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
  cases eligible
  · rw [(notEligible rfl).1]
    simp
  · obtain ⟨base, based, present, absent⟩ := isEligible rfl
    obtain ⟨base', based', baseLe⟩ := baseOk j.toUInt64
      (by rw [toNat_toUInt64_of_lt within inside]; exact inside)
    obtain rfl : base = base' := Except.ok.inj (based.symm.trans based')
    by_cases member : j.toUInt64 ∈ participating
    · obtain ⟨leak, -, value, -⟩ := present member
      rw [value]
      split
      · simp
      · exact div_mul_mul_le activePos
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) participatingLe)
    · rw [(absent member).1]
      simp

/-- From Altair, the inactivity deltas succeed under bounds. -/
private theorem getInactivityPenaltyDeltas_exists_ok
    -- A budget and a bound on the scores.
    {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The divisors of the preset are positive.
    (positive : preset.DivisorsPositive)
    -- The score bias is not 0.
    (biased : config.INACTIVITY_SCORE_BIAS ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Each effective balance is at most the largest cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- Each score is at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    -- The list of scores has one entry for each validator.
    (scoresMatch : InactivityScoresMatch state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state) :
    -- The inactivity deltas succeed.
    ∃ deltas, getInactivityPenaltyDeltas config state = .ok deltas := by
  have quotientPos : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0 := by
    simp only [parameters]
    split_ifs
    · exact positive.inactivityPenaltyBellatrix
    · exact positive.inactivityPenaltyAltair
  obtain ⟨matching, matchingOk, -⟩ := getUnslashedParticipatingIndices_exists_ok within altair
    TIMELY_TARGET_FLAG_INDEX (by decide) (Or.inl rfl) sized
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
  have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
  have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
  obtain ⟨penalties, folded⟩ := foldlM_exists_ok_of_distinct UInt64.toNat
    (fun (last : Array Gwei) (index : ValidatorIndex) =>
      index.toNat < state.validators.data.size ∧ index.toNat < last.size ∧
        last.getD index.toNat 0 = 0)
    (step := addInactivityScorePenalty config state altair
      (markIndices state.validators.data.size matching))
    (fun last index ⟨lt, insideLast, zero⟩ => by
      have scoreInside : index.toNat < (state.inactivityScores altair).data.size := by
        rw [scoresMatch altair]
        exact lt
      obtain ⟨next, stepped, size⟩ := addInactivityScorePenalty_exists_ok altair
        (targetMatched := markIndices state.validators.data.size matching)
        (Array.getElem?_eq_getElem lt) (capped _ (Array.getElem_mem lt))
        (Array.getElem?_eq_getElem scoreInside) (scored _ (Array.getElem_mem scoreInside))
        fit.scorePenalty (fit.penaltyQuotient fork) biased quotientPos insideLast zero
      refine ⟨next, stepped, fun other ne ⟨lt', inside', zero'⟩ => ⟨lt', ?_, ?_⟩⟩
      · rw [size]
        exact inside'
      · rw [addInactivityScorePenalty_getD_of_ne stepped ne]
        exact zero')
    eligible (Array.replicate state.validators.data.size 0) distinct
    (fun index member => by
      have lt := eligibleLt index member
      exact ⟨lt, by simpa using lt, replicate_getD_zero _ _⟩)
  refine ⟨{ rewards := Array.replicate state.validators.data.size 0, penalties }, ?_⟩
  simp only [getInactivityPenaltyDeltas, altair, ↓reduceDIte, liftAccessor, matchingOk,
    eligibleOk, Except.mapError, bind, Except.bind, folded]
  rfl

/-- The weights of the flags, read in order of their indices, are the list of weights. -/
private theorem map_flag_weights :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) = PARTICIPATION_FLAG_WEIGHTS.map (·.toNat) := by
  decide

/-- From Altair, the rewards and penalties succeed under bounds on the state and the scores. -/
theorem processRewardsAndPenalties_total
    -- A budget and a bound on the scores.
    {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The divisors of the preset must be positive.
    (positive : preset.DivisorsPositive)
    -- The divisors of the configuration must be positive.
    (configPositive : config.DivisorsPositive)
    -- The bounds must make the rewards fit in 64 bits.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry must stay within its limit.
    (within : state.RegistryWithinLimit)
    -- There must be one balance for each validator.
    (matched : BalancesMatch state)
    -- Each effective balance must be at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The sum of the effective balances must be at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each balance must be at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score must be at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    -- The finalized epoch must be at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The list of scores must have one entry for each validator.
    (scoresMatch : InactivityScoresMatch state)
    -- Each list of flags must have one entry for each validator.
    (sized : ParticipationMatches state) :
    -- The rewards and penalties succeed with some `after`.
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      -- Each balance is then at most the ceiling on the balances after the rewards.
      ∀ balance ∈ after.balances.data, balance.toNat ≤ preset.rewardsCeiling budget := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · refine ⟨state, processRewardsAndPenalties_genesis config genesis, fun balance member => ?_⟩
    have := funded balance member
    have : budget ≤ preset.rewardsCeiling budget := Nat.le_add_right _ _
    omega
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨total, totalOk, low, highCases⟩ :=
    getTotalActiveBalance_exists_ok within (Nat.lt_of_le_of_lt summed budgetLt)
  have high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
    rcases highCases with same | le
    · rw [same]
      exact Nat.le_max_left _ _
    · omega
  obtain ⟨per, perOk, perLe⟩ :=
    getBaseRewardPerIncrement_le positive.increment fit.perIncrement low
  have ceilingLt := fit.baseRewardCeiling_lt positive.increment
  have largest := capped
  have baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state total index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling := fun index lt =>
    getBaseReward_le altair perOk perLe ceilingLt (Array.getElem?_eq_getElem lt)
      (largest _ (Array.getElem_mem lt))
  -- Each delta is added once to a zero entry, since each eligible index comes once.
  obtain ⟨flagDeltas, flagOk⟩ := mapM_exists_ok (f := getFlagIndexDeltas state altair)
    (xs := List.finRange PARTICIPATION_FLAG_WEIGHTS.length) fun flagIndex _ =>
      getFlagIndexDeltas_exists_ok altair positive.increment fit within summed finalized sized
        totalOk low high baseOk flagIndex
  obtain ⟨inactivity, inactivityOk⟩ :=
    getInactivityPenaltyDeltas_exists_ok altair positive configPositive.scoreBias fit within largest
      scored scoresMatch sized
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt within preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  -- A balance rises by at most the rewards of the three flags, which the budget leaves room for.
  have ceiled : ∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
      ((flagDeltas ++ [inactivity]).map
        fun delta => (delta.rewards.getD i 0).toNat).sum ≤ preset.rewardsCeiling budget :=
    fun i inside => by
      have inRegistry : i < state.validators.data.size := by
        unfold BalancesMatch at matched
        omega
      have rewards := sum_map_le_sum_map_of_mapM_ok
        (value := fun delta : RewardsAndPenalties =>
          (delta.rewards.getD i 0).toNat * WEIGHT_DENOMINATOR.toNat)
        (bound := fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
          preset.baseRewardCeiling * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
            preset.budgetIncrements budget)
        (fun flagIndex ⟨rewards, penalties⟩ computed =>
          getFlagIndexDeltas_reward_le positive.increment fit within summed sized totalOk low
            baseOk computed i inRegistry) flagOk
      rw [sum_map_mul_right (fun delta : RewardsAndPenalties => (delta.rewards.getD i 0).toNat),
        sum_map_mul_right (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
          preset.baseRewardCeiling * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat),
        sum_map_mul_left preset.baseRewardCeiling
          (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
            PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat), map_flag_weights] at rewards
      have balance := funded _ (Array.getElem_mem inside)
      have inactive := getInactivityPenaltyDeltas_rewards inactivityOk i
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, inactive, UInt64.toNat_zero]
      have quotient := (Nat.le_div_iff_mul_le (by decide : 0 < WEIGHT_DENOMINATOR.toNat)).mpr
        rewards
      unfold Preset.rewardsCeiling
      omega
  obtain ⟨after, applied, afterBounded⟩ := foldlM_applyAllDeltas_exists_ok
    (cap := preset.rewardsCeiling budget) (flagDeltas ++ [inactivity])
    state matched small (fun d mem => by
      rcases List.mem_append.mp mem with flag | inactive
      · obtain ⟨_, _, computed⟩ := mapM_ok_mem flagOk d flag
        exact getFlagIndexDeltas_size computed
      · obtain rfl := List.mem_singleton.mp inactive
        exact getInactivityPenaltyDeltas_size inactivityOk)
    (fun i inside => Nat.lt_of_le_of_lt (ceiled i inside) fit.flagRewards)
    ceiled
  refine ⟨after, ?_, afterBounded⟩
  simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte, flagOk,
    inactivityOk, bind, Except.bind]
  exact applied

end EthLib.Consensus
