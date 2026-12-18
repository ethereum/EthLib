module

public import EthLib.Consensus.Proofs.DirectSafety.ActiveSetChange
public import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Penalties
import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Proofs: the margin of the weak subjectivity period under active-set change

From Electra and before Gloas, the departures of every run from `x` fit a budget read at `x`.

So the accountable safety bound on active sets keeps the margin of the period, less an excess.

The period is the withdrawal delay plus the epochs of churn that it allows.

In them the balance churn of EIP-7251 spends at most `SAFETY_DECAY` percent of half the total.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models Models.Ffg Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Electra and before Gloas, under the guard, the departures of a run fit a budget at `x`. -/
theorem departureCharges_le_departureBudgetAt_of_guard {g x y : ForkedBeaconState preset}
    -- A run from `g` reaches `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The preset aligns its largest balances to whole increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is from Electra.
    (electra : .pectra ≤ x.fork)
    -- A run leads from `x` to `y`, at any epoch.
    (tail : Run config checks x y)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The guard of the window through `high + 1` holds at `x`.
    {high : Nat} (guard : aprioriGuardAt config x high) :
    -- The charges of the run at exit epochs up to `high` sum to at most the budget at `x`.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      departureBudgetAt (config := config) x high := by
  -- The steps after epoch `high` charge only later exits.
  obtain ⟨m, cut, rest, rfl, inside, -, later, -⟩ := window_cut tail early high
  have cutEarly : m.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
  have after : ((rest.departureCharges.filter fun c => c.epoch ≤ high).map
      (·.amount)).sum = 0 := by
    rw [List.filter_eq_nil_iff.mpr fun c member => by simpa using later c member]
    rfl
  rw [Run.departureCharges_append, List.filter_append, List.map_append, List.sum_append, after,
    Nat.add_zero]
  -- An empty cut charges nothing.
  cases cut with
  | nil => simp [Run.departureCharges]
  | @snoc u _ pre step =>
    -- The cut ends by epoch `high + 1`, the end of the window of the budget.
    have endpoint : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
      (step.chainStep.epoch_le_succ).trans (by have := inside step (.last pre step); omega)
    have beforePq : x.fork < .pq := Nat.lt_trans
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps (pre.snoc step).chainSteps) cutEarly)
      (by decide)
    have unit := ceiling_unit_of_guard shared genesis beforePq aligned electra guard
    have budget := departures_le_budget shared (pre.snoc step) genesis caps cutEarly high guard
      -- From Electra no step of the cut is before Electra.
      (fun s member _ before => by
        obtain ⟨front, -, -⟩ := (pre.snoc step).contains_split s member
        exact absurd (Nat.le_trans electra (fork_le_of_chainSteps front.chainSteps))
          (Nat.not_le_of_lt before))
      -- The consolidation churn of each step is at most that of the last stake ceiling.
      (fun s member _ _ rate computed => by
        obtain ⟨total, read⟩ := consolidationChurnLimit_total_any_fork computed
        have ceiling := stepTotal_le_ceiling shared genesis (pre.snoc step) electra false
          (fun _ => cutEarly) high endpoint guard aligned unit
          (fun head headFlag pqWithin within _ ok =>
            have headPq : _ < Fork.pq := Nat.lt_trans (headFlag rfl) (by decide)
            otherCredit_le_allowanceWith_electra shared genesis head caps aligned electra false
              headFlag pqWithin (shared.not_legacyKeyCollision_of_lt_pq beforePq)
              (fun late => absurd headPq (Nat.not_lt_of_le late))
              (fun late => absurd headPq (Nat.not_lt_of_le late)) twoSlots high within guard ok)
          (fun head headFlag before total read => floor_all_runs_electra shared genesis
            parameters caps aligned guard electra twoSlots head (headFlag rfl) (by omega) total
            read)
          s member (.of_lt_pq (Nat.lt_trans cutEarly (by decide))) read
        have flag : false = false → _ := fun _ => Nat.lt_of_le_of_lt
          (by obtain ⟨-, post, -⟩ := (pre.snoc step).contains_split s member
              exact Nat.le_trans s.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps))
          cutEarly
        refine (consolidationChurnLimit_le_consolidationChurnFor flag read computed).trans ?_
        have mono := consolidationChurnFor_mono (preset := preset) (config := config) false
          (ceiling.trans (ceilingAtWith_mono electra false high
            (show _ ≤ driftHorizon x high + 1 by
              have := inside s member; unfold driftHorizon; omega)))
        simpa only [consolidationChurnFor_false, stakeCeilingAtWith, stakeCeiling] using mono)
    -- The charges by epoch `high` are among those by epoch `high + 1`.
    have fewer : (((pre.snoc step).departureCharges.filter fun c => c.epoch ≤ high).map
        (·.amount)).sum ≤
        (((pre.snoc step).departureCharges.filter fun c => c.epoch ≤ high + 1).map
          (·.amount)).sum :=
      ((List.monotone_filter_right _ fun c le => by
        simp only [decide_eq_true_eq] at le ⊢; omega).map _).sum_le_sum fun _ _ => Nat.zero_le _
    exact fewer.trans budget

/-- The excess of the period margin under active-set change, read at `x` for sets up to `high`.

It is the stake waiting at `x`, plus twice the drop and the departures above `churn` per epoch. -/
noncomputable def activeSetPeriodExcess (x : ForkedBeaconState preset) (high drop churn : Nat) :
    Nat :=
  -- The validators waiting for activation at `x`, which the theorem bounds by no churn.
  preActiveStake x +
    -- The drop of effective balances, which no churn bounds either.
    2 * (drop +
      -- The exits scheduled at `x` and the departure budget, above the churn of the window.
      --
      -- The budget holds the carry of the queues at `x` and twice the largest effective balance.
      --
      -- Its rates are those of the last stake ceiling, and its exit rate is the churn cap.
      --
      -- So this part grows with the window when those rates exceed `churn`.
      (scheduledExitStake x (high - (getCurrentEpoch x.state).toNat - 1) +
          departureBudgetAt (config := config) x high -
        driftHorizon x high * churn))

open scoped Classical in
/-- From Electra and before Gloas, active-set change keeps the period's margin, less an excess. -/
theorem accountable_safety_of_activeSetRuns_of_period {β : Type*} [Preorder β]
    {g x : ForkedBeaconState preset} {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    {genesisBlock : β} {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- The checkpoint `c₁` is finalized, with the stake weighed at `x`.
    (h₁ : Finalized V (fun i => balanceAt x.state i.toNat) genesisBlock votes c₁)
    -- The checkpoint `c₂` is finalized, with the stake weighed at `x`.
    (h₂ : Finalized V (fun i => balanceAt x.state i.toNat) genesisBlock votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- A run from `g` reaches `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The state `x` is from Electra.
    (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The preset aligns its largest balances to whole increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume the sets have epochs up to `E`, below the far future.
    {E : Epoch} (notFar : E < FAR_FUTURE_EPOCH)
    -- Assume the guard of the window through `E + 1` holds at `x`.
    (guard : aprioriGuardAt config x E.toNat)
    -- Take the period, the total active balance `T` and the balance churn at `x`.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The balance churn limit at `x` is `churn`.
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- Assume the window fits in the period less the withdrawal delay.
    (within : driftHorizon x E.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {drop : ℕ}
    -- Assume each justified checkpoint between them has a run from `x` as below.
    (runs : ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes c →
      -- The run ends at `y`, and the epoch `e` of the set is chosen per checkpoint.
      ∃ (y : ForkedBeaconState preset) (tail : Run config checks x y) (e : Epoch),
        -- The run ends before Gloas.
        y.fork < .glamsterdam ∧
        -- The epoch `e` is from that of `x` to `E`.
        getCurrentEpoch x.state ≤ e ∧ e ≤ E ∧
        -- The set of the checkpoint is the active set of the last state `y` at `e`.
        V c = (getActiveValidatorIndices y.state e).toFinset ∧
        -- The run's drop at exit epochs at most `e` is at most `drop`.
        tail.departureDrop (· ≤ e.toNat) ≤ drop) :
    -- Two checkpoints `l` and `r` exist with the facts below.
    ∃ l r : Models.Ffg.Checkpoint β,
      -- The epoch of `l` is between the epochs of `c₁` and `c₂`.
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` is between the epochs of `c₁` and `c₂`.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The checkpoint `l` is justified, with the stake weighed at `x`.
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes l ∧
      -- The checkpoint `r` is justified, with the stake weighed at `x`.
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes r ∧
      -- One hundred times the active stake `U` of `x`, weighed at `x`, is at most the sum below.
      100 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset ≤
        -- The first summand is 300 times the stake `s` of the slashable validators of both sets.
        300 * stake (fun i => balanceAt x.state i.toNat)
            {v ∈ V l ∩ V r | Models.Ffg.Slashable votes v} +
          -- The second is the decay: twice `SAFETY_DECAY` times the total active balance `T`.
          2 * SAFETY_DECAY.toNat * total.toNat +
          -- The third is 200 times the excess `X` of the margin, read at `x`.
          200 * activeSetPeriodExcess (config := config) x E.toNat drop churn.toNat := by
  -- The first finalized checkpoint is justified, so a run from `x` ends before Gloas.
  have notGloas : x.fork < .glamsterdam := by
    obtain ⟨y, tail, -, early, -⟩ := runs c₁ (min_le_left _ _) (le_max_left _ _) h₁.justifiedBy
    exact Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ := accountable_safety_of_activeSetRuns h₁ h₂ hc
    notFar (charges := departureBudgetAt (config := config) x E.toNat) (drop := drop)
    fun c low high justified => by
      obtain ⟨y, tail, e, early, after, atMost, setEq, dropLe⟩ := runs c low high justified
      refine ⟨y, tail, e, early, after, atMost, setEq, ?_, dropLe⟩
      -- The charges by `e` are among those by `E`, which fit the budget.
      have byE : e.toNat ≤ E.toNat := UInt64.le_iff_toNat_le.mp atMost
      refine le_trans ?_ (departureCharges_le_departureBudgetAt_of_guard shared genesis
        parameters caps aligned twoSlots electra tail early guard)
      exact ((List.monotone_filter_right _ fun c le => by
        simp only [decide_eq_true_eq] at le ⊢; omega).map _).sum_le_sum fun _ _ => Nat.zero_le _
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  -- Before Gloas, the period at `x` counts the balance churn.
  have before : ¬ Base.Fork.glamsterdam ≤ x.fork := Nat.not_le_of_lt notGloas
  -- The window spends at most `SAFETY_DECAY` percent of half the total.
  have spent := churn_le_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk totalOk
    (by simp only [before, ↓reduceIte]; exact churnOk) within
  have twice := Nat.mul_assoc 2 SAFETY_DECAY.toNat total.toNat
  unfold activeSetPeriodExcess
  -- Four charges of the churn of each epoch are at most twice `SAFETY_DECAY` percent of the total.
  omega

end EthLib.Consensus.DirectSafety
