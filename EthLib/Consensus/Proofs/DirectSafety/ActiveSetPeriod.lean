module

public import EthLib.Consensus.Proofs.DirectSafety.ActiveSetChange
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Ledger
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Branch
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Penalties
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Whistleblower
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Proofs: the margin of the weak subjectivity period under active-set change

From Electra, the departures of every run from `x` fit a budget read at `x`, under the guard.

So the accountable safety bound on active sets keeps the margin of the period, less an excess.

The period is the withdrawal delay plus the epochs of churn that it allows.

In them the balance churn of EIP-7251 spends at most `SAFETY_DECAY` percent of half the total.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models Models.Ffg Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Electra and before Gloas, under the guard, the departures of a run fit a budget at `x`.

The charges are those of exit epochs up to `high`.

The run may end at any epoch. -/
theorem departureCharges_le_budget_of_guard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (electra : .pectra ≤ x.fork) (tail : Run config checks x y) (early : y.fork < .glamsterdam)
    {high : Nat} (guard : aprioriGuardAt config x high) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      departureBudgetAt (config := config) x high +
        duePartialWithdrawals x (driftHorizon x high) := by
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
  obtain ⟨events, replayed⟩ := (pre.snoc step).balanceEvents_ok cutEarly high
  have joint := run_joint_departures_budget_of_ceiling shared genesis (pre.snoc step) electra
    false (fun _ => cutEarly) high endpoint guard aligned
    (ceiling_unit_of_guard shared genesis aligned electra guard)
    (fun head headFlag within _ ok => otherCredit_le_allowanceWith_electra shared genesis head
      caps aligned electra false headFlag twoSlots high within guard ok)
    (fun head _ headFlag before total read => floor_all_runs_electra shared genesis parameters
      caps aligned guard electra twoSlots head (headFlag rfl) (by omega) total read)
    replayed
  -- The charges by epoch `high` are among those by epoch `high + 1`.
  have fewer : (((pre.snoc step).departureCharges.filter fun c => c.epoch ≤ high).map
      (·.amount)).sum ≤
      (((pre.snoc step).departureCharges.filter fun c => c.epoch ≤ high + 1).map
        (·.amount)).sum :=
    ((List.monotone_filter_right _ fun c le => by
      simp only [decide_eq_true_eq] at le ⊢; omega).map _).sum_le_sum fun _ _ => Nat.zero_le _
  exact fewer.trans ((Nat.le_add_right _ _).trans joint)

/-- The excess of the period margin under active-set change, read at `x` for sets up to `high`.

It holds the stake of the validators waiting for activation at `x`, which no churn bounds.

It holds twice the exits scheduled at `x` by `high`, the drop and the budget above `churn`.

That budget part holds the carry of the queues at `x` and two largest effective balances.

It also holds two epochs past the window when a queue is open at `x`, and the partials due.

It also holds the rates of the last stake ceiling above `churn` in each epoch.

The exit rate there is the cap on the activation and exit churn.

So the excess grows with the window when the balance churn at `x` is below that cap. -/
noncomputable def activeSetPeriodExcess (x : ForkedBeaconState preset) (high drop churn : Nat) :
    Nat :=
  preActiveStake x +
    2 * (scheduledExitStake x (high - (getCurrentEpoch x.state).toNat - 1) + drop +
      (departureBudgetAt (config := config) x high + duePartialWithdrawals x (driftHorizon x high) -
        driftHorizon x high * churn))

open scoped Classical in
/-- From Electra, the change of active sets keeps the margin of the period, less an excess.

Take two conflicting finalized checkpoints, weighed at `x`, and a window that fits in the period.

Let `s` be the stake of the slashable validators of two justified sets between them.

Then `100 U ≤ 300 s + 2 SAFETY_DECAY T + 200 X`, with `U` the active stake and `T` the total at `x`.

The excess `X` holds the validators waiting at `x`, the exits set there and the drop.

It also holds the budget above the churn of the period.

It assumes each justified set is an active set of a run from `x`.

It does not take the sets from the chain. -/
theorem accountable_safety_of_activeSetRuns_of_period {β : Type*} [Preorder β]
    {g x : ForkedBeaconState preset} {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    {genesisBlock : β} {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take two finalized checkpoints whose blocks conflict, weighed at `x`.
    (h₁ : Finalized V (fun i => balanceAt x.state i.toNat) genesisBlock votes c₁)
    (h₂ : Finalized V (fun i => balanceAt x.state i.toNat) genesisBlock votes c₂)
    (hc : Conflicting c₁.block c₂.block)
    -- A run from genesis reaches `x`, from Electra.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (electra : .pectra ≤ x.fork)
    -- The preset meets the parameters, orders its caps and aligns its largest balances.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume the sets have epochs up to `E`, below the far future.
    {E : Epoch} (notFar : E < FAR_FUTURE_EPOCH)
    -- Assume the guard of the window through `E + 1` holds at `x`.
    (guard : aprioriGuardAt config x E.toNat)
    -- Take the period, the total active balance and the balance churn at `x`.
    {period total churn : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- Assume the window fits in the period less the withdrawal delay.
    (within : driftHorizon x E.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Assume each justified set between them is an active set of the last state of a run from `x`.
    --
    -- The run ends before Gloas, and the epoch of the set is from that of `x` to `E`.
    --
    -- Assume its drop by that epoch is at most `drop`.
    {drop : ℕ}
    (runs : ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes c →
      ∃ (y : ForkedBeaconState preset) (tail : Run config checks x y) (e : Epoch),
        y.fork < .glamsterdam ∧ getCurrentEpoch x.state ≤ e ∧ e ≤ E ∧
        V c = (getActiveValidatorIndices y.state e).toFinset ∧
        tail.departureDrop (· ≤ e.toNat) ≤ drop) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes l ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesisBlock votes r ∧
      100 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset ≤
        300 * stake (fun i => balanceAt x.state i.toNat)
            {v ∈ V l ∩ V r | Models.Ffg.Slashable votes v} +
          2 * SAFETY_DECAY.toNat * total.toNat +
          200 * activeSetPeriodExcess (config := config) x E.toNat drop churn.toNat := by
  -- The first finalized checkpoint is justified, so a run from `x` ends before Gloas.
  have notGloas : x.fork < .glamsterdam := by
    obtain ⟨y, tail, -, early, -⟩ := runs c₁ (min_le_left _ _) (le_max_left _ _) h₁.justifiedBy
    exact Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, bound⟩ := accountable_safety_of_activeSetRuns h₁ h₂ hc
    notFar (charges := departureBudgetAt (config := config) x E.toNat +
      duePartialWithdrawals x (driftHorizon x E.toNat)) (drop := drop)
    fun c low high justified => by
      obtain ⟨y, tail, e, early, after, atMost, setEq, dropLe⟩ := runs c low high justified
      refine ⟨y, tail, e, early, after, atMost, setEq, ?_, dropLe⟩
      -- The charges by `e` are among those by `E`, which fit the budget.
      have byE : e.toNat ≤ E.toNat := UInt64.le_iff_toNat_le.mp atMost
      refine le_trans ?_ (departureCharges_le_budget_of_guard shared genesis parameters caps
        aligned twoSlots electra tail early guard)
      exact ((List.monotone_filter_right _ fun c le => by
        simp only [decide_eq_true_eq] at le ⊢; omega).map _).sum_le_sum fun _ _ => Nat.zero_le _
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  -- Before Gloas, the period at `x` is the Electra rule with the balance churn.
  have before : ¬ Base.Fork.glamsterdam ≤ x.fork := Nat.not_le_of_lt notGloas
  obtain ⟨total', totalOk', periodOk'⟩ := balanceChurnPeriod_of_computeWeakSubjectivityPeriod_eq_ok
    electra periodOk (by simp only [before, ↓reduceIte]; exact churnOk)
  rw [totalOk, Except.ok.injEq] at totalOk'
  subst totalOk'
  -- The period spends `SAFETY_DECAY` percent of the total on its epochs of churn.
  have spent := churn_le_of_balanceChurnPeriod_eq_ok periodOk'
  have fits : driftHorizon x E.toNat * churn.toNat ≤
      (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat :=
    Nat.mul_le_mul_right _ within
  have twice := Nat.mul_assoc 2 SAFETY_DECAY.toNat total.toNat
  unfold activeSetPeriodExcess
  -- Four charges of the churn of each epoch are at most twice `SAFETY_DECAY` percent of the total.
  omega

end EthLib.Consensus.DirectSafety
