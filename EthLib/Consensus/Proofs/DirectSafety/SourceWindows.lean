module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.GloasChurn

/-!
# Source windows with or without Gloas

The windows of the source bounds charge each epoch a churn of the funded stake.

Each window here takes a flag: without it, it charges the churns of Electra.

With it, it charges the churn envelopes that also hold from Gloas on.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The deposit balance left at `x` and the deposit cap of each epoch up to `high + 1`. -/
def depositWindowWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    driftHorizon x high * Apriori.depositCapFor config gloas

/-- Without Gloas, the deposit window charges the cap of the activation and exit churn. -/
theorem depositWindowWith_false (x : ForkedBeaconState preset) (high : Nat) :
    depositWindowWith (config := config) false x high = depositWindow (config := config) x high :=
  rfl

/-- Active stake is funded initially, by the deposit window, or by non-transfer credits.

With a withdrawal delay below two epochs, it is the registry window times the largest balance. -/
def activeStakeWindowWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
    fundedStake x + depositWindowWith (config := config) gloas x high +
      (events.map fundingCredit).sum
  else registryWindow x high * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- Without Gloas, the active stake window charges the deposit window of Electra. -/
theorem activeStakeWindowWith_false (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) :
    activeStakeWindowWith (config := config) false x high events =
      activeStakeWindow (config := config) x high events :=
  rfl

/-- The exit churn envelope of the funded window.

It bounds the exit churn where each step of a run starts. -/
def exitChurnRateWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  Apriori.exitChurnFor preset config gloas
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeStakeWindowWith (config := config) gloas x high events))

/-- The activation churn envelope of the funded window.

It bounds the deposit churn where each step of a run starts. -/
def activationRateWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  Apriori.activationChurnFor preset config gloas
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeStakeWindowWith (config := config) gloas x high events))

/-- The exit churn that the departure window charges in each epoch where the exit queue is open.

From Electra at `x` it is the exit churn envelope of the funded window.

A window that starts before Electra charges the exit cap envelope of the funded window.

That is the cap of the activation and exit churn, and with Gloas also the Gloas exit churn. -/
def exitRateWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if .pectra ≤ x.fork then exitChurnRateWith (config := config) gloas x high events
  else Apriori.exitCapFor preset config gloas
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeStakeWindowWith (config := config) gloas x high events))

/-- A bound on the consolidation churn for an active balance of at most `stake`.

With Gloas it is also at least the Gloas consolidation churn of EIP-8061. -/
def consolidationRateWith (gloas : Bool) (stake : Nat) : Nat :=
  if gloas then
    max (consolidationRate (preset := preset) (config := config) stake)
      (Apriori.gloasConsolidationChurn preset config
        (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat stake))
  else consolidationRate (preset := preset) (config := config) stake

/-- Without Gloas, the consolidation rate is that of Electra. -/
theorem consolidationRateWith_false (stake : Nat) :
    consolidationRateWith (preset := preset) (config := config) false stake =
      consolidationRate (preset := preset) (config := config) stake :=
  rfl

/-- The deposit balance left at `x` and the activation churn envelope of each epoch of the window.

From Electra, the pending deposits of a run credit at most this much. -/
def depositChurnWindowWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    driftHorizon x high * activationRateWith (config := config) gloas x high events

/-! ## Monotonicity -/

/-- The active stake window grows with the replayed events. -/
theorem activeStakeWindowWith_le_append (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) (before rest : List (BalanceEvent preset)) :
    activeStakeWindowWith (config := config) gloas x high before ≤
      activeStakeWindowWith (config := config) gloas x high (before ++ rest) := by
  unfold activeStakeWindowWith
  split
  · simp only [List.map_append, List.sum_append]
    omega
  · exact Nat.le_refl _

/-- The consolidation rate grows with the stake. -/
theorem consolidationRateWith_mono (gloas : Bool) {low high : Nat} (le : low ≤ high) :
    consolidationRateWith (preset := preset) (config := config) gloas low ≤
      consolidationRateWith (preset := preset) (config := config) gloas high := by
  have electra : consolidationRate (preset := preset) (config := config) low ≤
      consolidationRate (preset := preset) (config := config) high :=
    Nat.sub_le_sub_right (max_le_max_left _ (Nat.div_le_div_right (max_le_max_left _ le))) _
  cases gloas
  · exact electra
  · exact max_le_max electra (Apriori.gloasConsolidationChurn_mono (max_le_max_left _ le))

/-! ## The funded window -/

/-- Active stake fits the funded window, with a withdrawal delay of at least two epochs. -/
theorem funding_window_of_stepsWith {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, and the Gloas flag `gloas` of the deposit cap.
    (tail : Run config checks x y) (gloas : Bool)
    -- The flag must be set from Gloas on.
    (flag : gloas = false → y.fork < .glamsterdam)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The registry of `y` fits 64-bit positions.
    (indexable : y.state.RegistryIndexable)
    -- The keys of the registry of `y` are distinct.
    (unique : PubkeysDistinct y.state)
    -- The run ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Each step after `x` that meets the flag, with its events `added`, meets the bound below.
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), (gloas = false → b.fork < .glamsterdam) →
      b.fork ≤ y.fork → ∀ added, step.balanceEvents = .ok added →
      -- The funded stake and the deposit carry grow by at most a deposit cap per epoch passed.
      fundedStake b + fundingCarry b ≤ fundedStake a + fundingCarry a +
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          Apriori.depositCapFor config gloas +
        -- They may also grow by the funding credits of the step.
        (added.map fundingCredit).sum) :
    -- The active stake of `y` is at most the window from the funded stake and carry of `x`.
    Models.stake (effectiveWeight y.state) (activeKeys y.state) ≤
      -- The window adds a deposit cap per epoch up to `high + 1` and the funding credits.
      activeStakeWindowWith (config := config) gloas x high events := by
  have bound := funding_run_bound (fun s => fundedStake s + fundingCarry s) (fun _ => 0)
    fundingCredit tail gloas flag high endEpoch events replayed
    (fun pre step flag reach added ok => by simpa using stepBound pre step flag reach added ok)
  rw [show ∀ l : List (BalanceEvent preset), (l.map fun _ => 0).sum = 0 by simp,
    Nat.add_zero] at bound
  have active := funding_active_le y indexable unique
  have count : (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by unfold driftHorizon; omega
  have larger := Nat.mul_le_mul_right (Apriori.depositCapFor config gloas) count
  simp only [activeStakeWindowWith, delay, ↓reduceIte, depositWindowWith, fundingCarry] at *
  omega

/-- Before Gloas, active stake fits the funded window of Electra. -/
theorem funding_window_of_steps {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The keys of the registry of `y` are distinct.
    (unique : PubkeysDistinct y.state)
    -- The run ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The run records `events` for its steps that start by the epoch `high + 1`.
    (events : List (BalanceEvent preset)) (replayed : tail.balanceEvents high = .ok events)
    -- Each step after `x` that ends before Gloas, with its events `added`, meets the bound below.
    (stepBound : ∀ {a b : ForkedBeaconState preset}, Run config checks x a →
      ∀ (step : Step config checks a b), b.fork < .glamsterdam →
      ∀ added, step.balanceEvents = .ok added →
      -- The funded stake and the deposit carry grow by at most a churn cap per epoch passed.
      fundedStake b + fundingCarry b ≤ fundedStake a + fundingCarry a +
        ((getCurrentEpoch b.state).toNat - (getCurrentEpoch a.state).toNat) *
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
        -- They may also grow by the funding credits of the step.
        (added.map fundingCredit).sum) :
    -- The active stake of `y` is at most the window from the funded stake and carry of `x`.
    Models.stake (effectiveWeight y.state) (activeKeys y.state) ≤
      -- The window adds a churn cap per epoch up to `high + 1` and the funding credits.
      activeStakeWindow (config := config) x high events :=
  funding_window_of_stepsWith tail false (fun _ => early) delay
    (BeaconState.RegistryWithinLimit.indexable (y.state.validators.size_le early)) unique high
    endEpoch events replayed
    (fun pre step before _ added ok => stepBound pre step (before rfl) added ok)

end

end EthLib.Consensus.DirectSafety
