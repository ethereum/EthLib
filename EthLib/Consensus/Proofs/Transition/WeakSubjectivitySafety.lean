module

public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Proofs: the weak subjectivity period keeps a slashable fraction of the stake

A node that starts from a weak subjectivity checkpoint trusts the active validators of its state.

Their effective balances are the stake of the Casper FFG model.

The trusted set is `V₀`.

Take two conflicting finalized checkpoints, and the justified sets between their epochs.

Measure the change of a set since `V₀` as the stake that joined plus twice the stake that left.

Assume each change is at most three times the churn times the epochs of churn of the period.

The epochs of churn are those of the period, less the delay before a validator can withdraw.

Then validators with at least `1/3 - SAFETY_DECAY/100` of the stake of `V₀` are slashable.

The state transition does not give that bound as stated, so it is an assumption.

The bound follows Gasper Theorem 8.3, [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.Ffg

variable {preset : Preset} {fork : Base.Fork} {β : Type*} [Preorder β]

open scoped Classical in
/-- From Electra: a slow change of the validator sets keeps a slashable fraction of the stake. -/
theorem accountable_safety_of_weakSubjectivityPeriod {config : Config}
    -- The state at the checkpoint is of Electra or a later fork.
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {period churn : UInt64}
    -- The weak subjectivity period of the state is `period`.
    (periodOk : computeWeakSubjectivityPeriod config state = .ok period)
    -- The value `churn` is the churn that the period uses.
    (churnOk :
      -- From Gloas, it is the churn of EIP-8061, section Churn computations.
      -- https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#churn-computations
      if .glamsterdam ≤ fork then
        -- That churn weighs exits two thirds, activations one third and consolidations one.
        gloasWeightedChurn config state = .ok churn
      -- Before Gloas, it is the balance churn of https://eips.ethereum.org/EIPS/eip-7251.
      else getBalanceChurnLimit config state = .ok churn)
    -- The trusted stake must be at least one increment, so that it is the total active balance.
    (large : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      -- The model fixes each weight at the effective balance at the checkpoint, 0 off the registry.
      stake (fun index => balanceAt state index.toNat)
        -- The trusted set is the active validators of the state at the checkpoint.
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex} {genesis : β}
    {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take a finalized checkpoint.
    (h₁ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₁)
    -- Take a second finalized checkpoint.
    (h₂ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₂)
    -- The blocks of the two finalized checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- Assume a bound on the change of the set of each justified checkpoint between them.
    (change :
      -- The queues carry unused churn to later epochs, so the bound can hold over a window only.
      ∀ c : Models.Ffg.Checkpoint β,
      -- The bound covers each checkpoint whose epoch lies between those of the finalized ones.
      min c₁.epoch c₂.epoch ≤ c.epoch →
      -- No model epoch is tied to the checkpoint's, so the assumed change carries the window.
      c.epoch ≤ max c₁.epoch c₂.epoch →
      -- That checkpoint is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes c →
      -- The change counts once the stake that joined its set since the trusted set.
      stake (fun index => balanceAt state index.toNat)
          -- From Electra, deposits take at most the churn `a ≤ churn` of activations and exits.
          (V c \ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) +
        -- The change counts twice the stake that left its set since the trusted set.
        2 * stake (fun index => balanceAt state index.toNat)
          -- Exits take at most `a` too; consolidations, whose sources leave, take the rest.
          ((getActiveValidatorIndices state (getCurrentEpoch state)).toFinset \ V c) ≤
        -- The epochs of churn are the period less the withdrawability delay; activations have none.
        (period.toNat -
            -- The rule spends that delay on slashable exits; the change over the rest is assumed.
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) *
          -- So an epoch adds at most `a` and removes at most `churn`: `a + 2 churn ≤ 3 churn`.
          (3 *
            -- From Gloas, rounding can add 4 Gwei to that at zero consolidation churn.
            churn.toNat)) :
    -- Then there are two checkpoints `l` and `r`.
    ∃ l r : Models.Ffg.Checkpoint β,
      -- The epoch of `l` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The checkpoint `l` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes l ∧
      -- The checkpoint `r` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes r ∧
      -- Slashable members of both sets hold at least `1/3 - SAFETY_DECAY/100` of the trusted stake.
      (100 - 3 * SAFETY_DECAY.toNat) *
          stake (fun index => balanceAt state index.toNat)
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
        300 * stake (fun index => balanceAt state index.toNat)
          {v ∈ V l ∩ V r | Slashable votes v} := by
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ :=
    accountable_safety_of_change h₁ h₂ hc _ _ change
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  obtain ⟨total, totalOk, periodOk⟩ :=
    balanceChurnPeriod_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk churnOk
  -- With at least one increment of stake, the total active balance is that stake.
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  rw [Nat.max_eq_right large] at totalEq
  rw [← totalEq] at bound ⊢
  exact safetyMargin_of_balanceChurnPeriod_eq_ok periodOk bound

open scoped Classical in
/-- From Electra: churn windows for activations and exits keep a slashable fraction of the stake. -/
theorem accountable_safety_of_weakSubjectivityPeriod_of_windows {config : Config}
    -- The state at the checkpoint is of Electra or a later fork.
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {period churn : UInt64}
    -- The weak subjectivity period of the state is `period`.
    (periodOk : computeWeakSubjectivityPeriod config state = .ok period)
    -- The churn is the one the period uses, weighted from Gloas and of balance before.
    (churnOk : if .glamsterdam ≤ fork then gloasWeightedChurn config state = .ok churn
      else getBalanceChurnLimit config state = .ok churn)
    -- The trusted stake must be at least one increment, so that it is the total active balance.
    (large : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      -- The model fixes each weight at the effective balance at the checkpoint, 0 off the registry.
      stake (fun index => balanceAt state index.toNat)
        -- The trusted set is the active validators of the state at the checkpoint.
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex} {genesis : β}
    {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take a finalized checkpoint.
    (h₁ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₁)
    -- Take a second finalized checkpoint.
    (h₂ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₂)
    -- The blocks of the two finalized checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- The stake that joined each set since the trusted set is at most one churn per epoch of churn.
    (activations :
      -- The windows of joins and leaves split the change assumption of the theorem above by source.
      ∀ c : Models.Ffg.Checkpoint β,
      -- Both windows hold for each justified checkpoint between the two finalized ones.
      min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun index => balanceAt state index.toNat) genesis votes c →
      -- Deposits fund joins, at most a churn of https://eips.ethereum.org/EIPS/eip-7251 per epoch.
      stake (fun index => balanceAt state index.toNat)
          -- A join counts once in the change, per EIP-8061.
          -- https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md
          (V c \ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) ≤
        (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat)
    -- The stake that left each set since the trusted set is at most one churn per epoch of churn.
    (exits : ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun index => balanceAt state index.toNat) genesis votes c →
      -- Exits drain leaves, at most a churn of https://eips.ethereum.org/EIPS/eip-7251 per epoch.
      stake (fun index => balanceAt state index.toNat)
          -- A leave counts twice in the change, per EIP-8061.
          -- https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md
          ((getActiveValidatorIndices state (getCurrentEpoch state)).toFinset \ V c) ≤
        (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat) :
    -- Then there are two checkpoints `l` and `r`.
    ∃ l r : Models.Ffg.Checkpoint β,
      -- The epoch of `l` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The checkpoint `l` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes l ∧
      -- The checkpoint `r` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes r ∧
      -- Slashable members of both sets hold at least `1/3 - SAFETY_DECAY/100` of the trusted stake.
      (100 - 3 * SAFETY_DECAY.toNat) *
          stake (fun index => balanceAt state index.toNat)
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
        300 * stake (fun index => balanceAt state index.toNat)
          {v ∈ V l ∩ V r | Slashable votes v} :=
  -- The change is the join plus twice the leave, so three windows of churn bound it.
  accountable_safety_of_weakSubjectivityPeriod electra periodOk churnOk large h₁ h₂ hc
    fun c lo hi hj => by
      have joined := activations c lo hi hj
      have left := exits c lo hi hj
      have fold : (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) *
          (3 * churn.toNat) =
          3 * ((period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat) :=
        Nat.mul_left_comm _ 3 _
      omega

/-! ## Phase 0 to Deneb -/

open scoped Classical in
/-- Phase 0 to Deneb: slowly changing validator sets keep a slashable fraction of the stake. -/
theorem accountable_safety_of_weakSubjectivityPeriod_of_lt_electra {config : Config}
    -- The state at the checkpoint is of a fork before Electra.
    {state : BeaconState preset fork} (before : fork < .pectra) {period total : UInt64}
    -- The weak subjectivity period of the state is `period`.
    (periodOk : computeWeakSubjectivityPeriod config state = .ok period)
    -- The total active balance of the state is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The churn of validators in one epoch is `delta`.
    {delta : UInt64} (deltaOk : getValidatorChurnLimit config state = .ok delta)
    -- The trusted stake must be at least one increment, so that it is the total active balance.
    (large : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      -- The model fixes each weight at the effective balance at the checkpoint, 0 off the registry.
      stake (fun index => balanceAt state index.toNat)
        -- The trusted set is the active validators of the state at the checkpoint.
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- Assume each balance at most the largest effective balance.
    (capped : ∀ index, balanceAt state index ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- That largest effective balance is a whole number `T` of ether.
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The rule counts `N` validators active in the current epoch of the state.
    {N t T : ℕ} (hN : N = (getActiveValidatorIndices state (getCurrentEpoch state)).length)
    -- The average balance `t` is in ether, rounded down.
    (ht : t = total.toNat / N / ETH_TO_GWEI.toNat)
    -- The largest balance `T` is in ether.
    (hT : T = preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat)
    -- Assume large balances, `230 T < 320 t`, where the rule takes its epochs for churn,
    (largeOrSlowChurn : 230 * T < 320 * t ∨
      -- Or a slow churn, `3 delta T ≤ Delta (T - t)`, with `Delta` deposits per epoch.
      3 * delta.toNat * T ≤ preset.MAX_DEPOSITS.toNat * preset.SLOTS_PER_EPOCH.toNat * (T - t))
    -- The model has no top-up, which raises the balance of a validator that already exists.
    {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex} {genesis : β}
    {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take a finalized checkpoint.
    (h₁ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₁)
    -- Take a second finalized checkpoint.
    (h₂ : Finalized V (fun index => balanceAt state index.toNat) genesis votes c₂)
    -- The blocks of the two finalized checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- Assume the sets gain and lose at most `delta` validators per epoch of churn.
    (change :
      -- The bound holds for each justified checkpoint between the two finalized ones.
      ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun index => balanceAt state index.toNat) genesis votes c →
      -- At most the churn of validators per epoch of churn joined its set since the trusted set.
      (V c \ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset).card ≤
          -- The epochs of churn leave out the withdrawal delay, as from Electra.
          (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) *
            -- The assumption uses the churn at the checkpoint for all epochs; later churn can grow.
            delta.toNat ∧
        -- At most as many validators left its set since the trusted set.
        ((getActiveValidatorIndices state (getCurrentEpoch state)).toFinset \ V c).card ≤
          -- The epochs of churn again leave out the withdrawal delay.
          (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) *
            -- With each stake at most `T`, the change is at most `3 delta T` per epoch of churn.
            delta.toNat) :
    -- Then there are two checkpoints `l` and `r`.
    ∃ l r : Models.Ffg.Checkpoint β,
      -- The epoch of `l` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between the epochs of the two finalized checkpoints.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The checkpoint `l` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes l ∧
      -- The checkpoint `r` is justified.
      Justified V (fun index => balanceAt state index.toNat) genesis votes r ∧
      -- Slashable members of both sets hold at least `1/3 - SAFETY_DECAY/100` of the trusted stake.
      (100 - 3 * SAFETY_DECAY.toNat) *
          stake (fun index => balanceAt state index.toNat)
            (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
        300 * stake (fun index => balanceAt state index.toNat)
          {v ∈ V l ∩ V r | Slashable votes v} := by
  -- With at least one increment of stake, the total active balance is that stake.
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  rw [Nat.max_eq_right large] at totalEq
  -- A set of validators weighs at most the largest effective balance for each of them.
  have perValidator : ∀ S : Finset ValidatorIndex,
      stake (fun index => balanceAt state index.toNat) S ≤
        S.card * preset.MAX_EFFECTIVE_BALANCE.toNat := fun S =>
    Finset.sum_le_card_nsmul S (fun index => balanceAt state index.toNat)
      preset.MAX_EFFECTIVE_BALANCE.toNat fun index _ => capped index.toNat
  -- The total is at most the largest balance for each active validator.
  have activeLe : total.toNat ≤ (getActiveValidatorIndices state (getCurrentEpoch state)).length *
      preset.MAX_EFFECTIVE_BALANCE.toNat := by
    rw [totalEq]
    exact (perValidator _).trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
  subst hN ht hT
  -- Either way, the epochs of the period less the delay move at most a twentieth of the total.
  have moved := churn_le_of_computeWeakSubjectivityPeriod_lt_electra before periodOk totalOk
    deltaOk wholeEther activeLe largeOrSlowChurn
  -- Each justified set changes by at most `3 n δ` largest balances.
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ :=
    accountable_safety_of_change h₁ h₂ hc
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset
      (3 * ((period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * delta.toNat *
        preset.MAX_EFFECTIVE_BALANCE.toNat))
      fun c lo hi hj => by
        obtain ⟨joined, left⟩ := change c lo hi hj
        have := (perValidator _).trans (Nat.mul_le_mul_right _ joined)
        have := (perValidator _).trans (Nat.mul_le_mul_right _ left)
        omega
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  have hD : SAFETY_DECAY.toNat = 10 := rfl
  rw [hD, ← totalEq]
  omega

end EthLib.Consensus
