module

public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
public import EthLib.Consensus.Proofs.DirectSafety.LossBudgetFork
public import EthLib.Consensus.Proofs.DirectSafety.SourceSafety
public import EthLib.Consensus.Proofs.WeakSubjectivity
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import Batteries.Data.UInt

/-!
# Direct safety within the weak subjectivity period

From Electra, the source envelope is at most three envelope rates per epoch plus an excess.

When its window fits in the period less the withdrawal delay, the margin holds less the excess.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, and it loses two thirds of the excess.

The consolidation charge stays read from the events.

A bound read at `x` alone would charge each consolidating key its whole balance.

A source of 2048 ether that drains to 32 through the exit churn, then consolidates, moves 32.

A bound read at `x` counts its 2048.

The Electra beacon chain specification sets both balances, §Presets, Gwei values.

Past Gloas the margin holds less two thirds of the a priori drift beyond three churns per epoch.

From a state at Gloas, the source envelope gives the margin less a small excess.

Under the flagged guard, the flagged loss budget bounds the losses in that excess.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The largest churn that the source envelope charges in one epoch, from Electra.

It is the activation and exit churn plus the consolidation rate, both of the funded window.

Their sum is the balance churn of the funded window, up to the rounding to an increment. -/
def envelopeRate (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  activationExitRate (config := config) x high events +
    consolidationRate (preset := preset) (config := config)
      (activeStakeWindow (config := config) x high events)

/-- The exits scheduled at `x` and the queue balances left there, from Electra.

It is net of the exit rate and the consolidation rate of each epoch before each queue opens. -/
def exitCarryExcess (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  scheduledExitCarry x high + queueCarry x high -
    ((driftHorizon x high - exitHorizon (config := config) x high) *
        activationExitRate (config := config) x high events +
      (driftHorizon x high - consolidationHorizon (config := config) x high) *
        consolidationRate (preset := preset) (config := config)
          (activeStakeWindow (config := config) x high events))

/-- The terms of the source envelope beyond `churn` three times per epoch, from Electra.

The losses of the reference keys enter through `loss`: their correction, or a budget above it.

The exit carry enters through `carry`: the carry itself, or a bound above it.

The consolidations enter through `transfer`: their charge, or a bound above it. -/
def envelopeExcess (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn loss carry transfer : Nat) : Nat :=
  -- The exits already scheduled at `x` and the queue balances left there, charged twice.
  --
  -- The epochs before each queue opens are not charged churn, so this excess is net of them.
  2 * carry +
    -- A bound on the non-slashing losses of the reference keys, charged twice.
    2 * loss +
    -- The validators that wait for activation at `x`, and the deposit balance left there.
    activationCarry x +
    (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    -- The balance above the effective balance at `x`.
    initialExcess x +
    -- The credits of other sources, such as rewards, and the deposits of a window before the fork.
    (events.map (residualCredit (config := config) high)).sum +
    depositHeadroom (config := config) x high events +
    -- The consolidations beyond the consolidation rate of each epoch of the window.
    (transfer -
      driftHorizon x high * consolidationRate (preset := preset) (config := config)
        (activeStakeWindow (config := config) x high events)) +
    -- The largest exit cohort of one epoch, charged twice.
    2 * boundary +
    -- The rate of the envelope above `churn`, three times per epoch of the window.
    3 * (driftHorizon x high * (envelopeRate (config := config) x high events - churn))

/-- From Electra, the source envelope is three envelope rates per epoch of its window, plus excess.

Exits take two rates per epoch, and deposits and the consolidation charge share the third. -/
theorem sourceDrift_le_envelope {x : ForkedBeaconState preset} (electra : .pectra ≤ x.fork)
    (high boundary churn : Nat) (events : List (BalanceEvent preset)) :
    sourceDrift (config := config) x high boundary events ≤
      3 * (driftHorizon x high * churn) +
        envelopeExcess (config := config) x high boundary events churn
          (lossCorrection x events) (exitCarryExcess (config := config) x high events)
          (consolidationCharge x events) := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_le electra
  -- The rate is the deposit churn plus the consolidation rate, in each epoch.
  have rate : driftHorizon x high * envelopeRate (config := config) x high events =
      driftHorizon x high * activationExitRate (config := config) x high events +
        driftHorizon x high * consolidationRate (preset := preset) (config := config)
          (activeStakeWindow (config := config) x high events) := by
    rw [← Nat.mul_add]
    rfl
  -- The rate is `churn` plus its excess above `churn`.
  have split : driftHorizon x high * envelopeRate (config := config) x high events ≤
      driftHorizon x high * churn +
        driftHorizon x high * (envelopeRate (config := config) x high events - churn) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  -- Each queue is open on at most the epochs of the window.
  have exitOpen : exitHorizon (config := config) x high ≤ driftHorizon x high := by
    unfold exitHorizon driftHorizon
    omega
  have consolidationOpen :
      consolidationHorizon (config := config) x high ≤ driftHorizon x high := by
    unfold consolidationHorizon driftHorizon
    omega
  -- The window splits into the epochs before each queue opens and those after.
  have exitSplit := Nat.sub_mul (driftHorizon x high) (exitHorizon (config := config) x high)
    (activationExitRate (config := config) x high events)
  have consolidationSplit := Nat.sub_mul (driftHorizon x high)
    (consolidationHorizon (config := config) x high)
    (consolidationRate (preset := preset) (config := config)
      (activeStakeWindow (config := config) x high events))
  have exitLe :=
    Nat.mul_le_mul_right (activationExitRate (config := config) x high events) exitOpen
  have consolidationLe := Nat.mul_le_mul_right (consolidationRate (preset := preset)
    (config := config) (activeStakeWindow (config := config) x high events)) consolidationOpen
  unfold envelopeRate at rate split
  unfold sourceDrift exitWindow activationWindow depositChurnWindow envelopeExcess envelopeRate
    exitCarryExcess exitRate
  simp only [electra, notBefore, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
  split_ifs <;> omega

open Classical in
/-- From Electra, two conflicting finalized checkpoints keep the margin of the period at `x`. -/
theorem source_safety_of_weakSubjectivityPeriod {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is at least two epochs, so the funded window bounds the active stake.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The reference state is from Electra.
    (electra : .pectra ≤ x.fork)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The balance churn limit at `x` is `churn`.
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- At decay 10, no excess and no slashing, at least `7/30` of the total is accountable.
          --
          -- The Phase 0 weak subjectivity guide sets the decay at 10, §Configs.
          3 * SAFETY_DECAY.toNat * total.toNat +
          -- Two thirds of the larger excess of the two runs are added.
          200 * max
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
              (lossCorrection x eventsA)
              (exitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              (consolidationCharge x eventsA))
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
                churn.toNat (lossCorrection x eventsB)
                (exitCarryExcess (config := config) x
                  b.state.finalizedCheckpoint.epoch.toNat eventsB)
                (consolidationCharge x eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ := source_safety shared left right
    parameters genesis (by omega) twoSlots caps aligned earlyA earlyB startEpoch enoughA enoughB
    ordered conflict
  refine ⟨eventsA, eventsB, replayedA, replayedB, ?_⟩
  rcases bound with bound | hashes
  swap
  · exact .inr hashes
  -- Before Gloas, the period at `x` is the Electra rule with the balance churn.
  have notGloas : ¬ Base.Fork.glamsterdam ≤ x.fork :=
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) earlyA)
  -- The window spends at most `SAFETY_DECAY` percent of half the total.
  have spent := churn_le_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk totalOk
    (by simp only [notGloas, ↓reduceIte]; exact churnOk) within
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay] at spent ⊢
  have envelopeA := sourceDrift_le_envelope (config := config) electra
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) churn.toNat eventsA
  have envelopeB := sourceDrift_le_envelope (config := config) electra
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) churn.toNat eventsB
  refine .inl ?_
  -- Three churns per epoch, twice, are at most three times `SAFETY_DECAY` percent of the total.
  rcases le_total
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB) with order | order
  · rw [max_eq_right order] at bound
    have := le_max_right
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
        (lossCorrection x eventsA)
        (exitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsA)
        (consolidationCharge x eventsA))
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat
        (lossCorrection x eventsB)
        (exitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsB)
        (consolidationCharge x eventsB))
    omega
  · rw [max_eq_left order] at bound
    have := le_max_left
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
        (lossCorrection x eventsA)
        (exitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsA)
        (consolidationCharge x eventsA))
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat
        (lossCorrection x eventsB)
        (exitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsB)
        (consolidationCharge x eventsB))
    omega

/-- A larger bound on the losses gives a larger excess, from Electra. -/
theorem envelopeExcess_mono_loss (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn : Nat) {loss bound carry transfer : Nat}
    (le : loss ≤ bound) :
    envelopeExcess (config := config) x high boundary events churn loss carry transfer ≤
      envelopeExcess (config := config) x high boundary events churn bound carry transfer := by
  unfold envelopeExcess
  omega

/-- A larger bound on the exit carry gives a larger excess. -/
theorem envelopeExcess_mono_carry (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn loss : Nat) {carry bound transfer : Nat}
    (le : carry ≤ bound) :
    envelopeExcess (config := config) x high boundary events churn loss carry transfer ≤
      envelopeExcess (config := config) x high boundary events churn loss bound transfer := by
  unfold envelopeExcess
  omega

/-- A larger bound on the consolidations gives a larger excess. -/
theorem envelopeExcess_mono_transfer (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn loss carry : Nat) {transfer bound : Nat}
    (le : transfer ≤ bound) :
    envelopeExcess (config := config) x high boundary events churn loss carry transfer ≤
      envelopeExcess (config := config) x high boundary events churn loss carry bound := by
  unfold envelopeExcess
  omega

open Classical in
/-- From Electra, under the guard, the margin of the period holds less an excess of budgets. -/
theorem source_safety_of_weakSubjectivityPeriod_of_guard {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is at least two epochs, so the funded window bounds the active stake.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The reference state is from Electra.
    (electra : .pectra ≤ x.fork)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAt config x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    -- The period at `x`, its total active balance and its churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The balance churn limit at `x` is `churn`.
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
              -- The loss budget through two past the later finalized epoch bounds the losses.
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (exitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              -- Both runs keep the consolidation charge of the events; no bound from `x` is proved.
              (consolidationCharge x eventsA))
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (exitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsB)
              (consolidationCharge x eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ := source_safety_of_weakSubjectivityPeriod
    shared left right parameters genesis delay twoSlots caps aligned electra earlyA earlyB
    startEpoch enoughA enoughB ordered conflict periodOk totalOk churnOk within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- Each run is cut after its last step from epoch `high + 1`, where its losses fit the budget.
  have lossA := lossCorrection_le_lossBudget_of_guard shared left genesis parameters caps aligned
    earlyA startEpoch guard twoSlots bands replayedA
  have lossB := lossCorrection_le_lossBudget_of_guard shared right genesis parameters caps aligned
    earlyB startEpoch guard twoSlots bands replayedB
  gcongr
  · exact envelopeExcess_mono_loss _ _ _ _ _ lossA
  · exact envelopeExcess_mono_loss _ _ _ _ _ lossB

/-! ## From Electra, also past Gloas -/

/-- The a priori drift of a window beyond `churn` three times per epoch, at every fork.

The a priori drift charges departures twice and gains three times.

Each is read at the churns of the stake ceiling `T_plus`.

From Gloas that is at least five exit churns and five consolidation churns per epoch.

It adds penalties and rounding that grow faster with the window.

Three weighted churns are about two exit, one activation and three consolidation churns.

So while the guard holds, this excess grows with the window.

It can pass the budget of the period.

When the guard fails, it is the unslashed stake less the churns, and the margin says nothing.
-/
noncomputable def aprioriExcess (x : ForkedBeaconState preset) (high churn : Nat) : Nat :=
  Apriori.forkDrift (config := config) x high - 3 * (driftHorizon x high * churn)

open Classical in
/-- From Electra, also past Gloas, conflicting finalized checkpoints keep the period's margin. -/
theorem source_safety_of_weakSubjectivityPeriod_gloas {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The reference state is from Electra.
    (electra : .pectra ≤ x.fork)
    -- From Gloas, the registry at the end of the left run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry at the end of the right run has at most `2^40` keys.
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- From Gloas the churn is the weighted churn, and before it the balance churn.
    (churnOk : if .glamsterdam ≤ x.fork then gloasWeightedChurn config x.state = .ok churn
      else getBalanceChurnLimit config x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
    100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the a priori excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          -- Two thirds of the a priori excess, the bound beyond three churns per epoch, is added.
          200 * aprioriExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
            churn.toNat ∨
      -- Otherwise the hashes of the runs show evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  -- The conflict puts `x` at or before the earlier finalized epoch.
  have start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have early := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  rcases (accountable_safety shared left right parameters genesis enoughA enoughB ordered
    conflict).aprioriFork genesis parameters caps aligned twoSlots roomA roomB start with
    bound | hashes
  swap
  · exact .inr hashes
  refine .inl ?_
  -- The window spends at most `SAFETY_DECAY` percent of half the total.
  have spent := churn_le_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk totalOk churnOk
    within
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay] at spent ⊢
  unfold aprioriExcess
  omega

/-! ## From Gloas, with the source envelope -/

/-- The churns that the flagged source envelope charges in one epoch, from Electra.

Exits take two exit churns, deposits one activation churn and consolidations three churns.

Each churn is the larger of its Electra and Gloas envelopes, at the funded window.

From Gloas these are at least `2E + A + 3C` of the window, and exactly that on mainnet. -/
def gloasEnvelopeRate (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  2 * exitChurnRateWith (config := config) true x high events +
    activationRateWith (config := config) true x high events +
    3 * consolidationRateWith (preset := preset) (config := config) true
      (activeStakeWindowWith (config := config) true x high events)

/-- The exits scheduled at `x` and the queue balances left there, with the Gloas flag.

It is net of the exit and consolidation envelopes of each epoch before each queue opens. -/
def gloasExitCarryExcess (x : ForkedBeaconState preset) (high : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  scheduledExitCarry x high + queueCarry x high -
    ((driftHorizon x high - exitHorizon (config := config) x high) *
        exitChurnRateWith (config := config) true x high events +
      (driftHorizon x high - consolidationHorizon (config := config) x high) *
        consolidationRateWith (preset := preset) (config := config) true
          (activeStakeWindowWith (config := config) true x high events))

/-- The terms of the flagged source envelope beyond three churns per epoch, from Electra.

The losses of the reference keys enter through `loss`, the exit carry through `carry`.

The consolidations enter through `transfer`: their charge, or a bound above it.

The rate of the envelope beyond three churns enters through `rate`, once per epoch. -/
def gloasEnvelopeExcess (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (loss carry transfer rate : Nat) : Nat :=
  -- The exits already scheduled at `x` and the queue balances left there, charged twice.
  2 * carry +
    -- The non-slashing losses of the reference keys, the penalties, charged twice.
    2 * loss +
    -- The validators that wait for activation at `x`, and the deposit balance left there.
    activationCarry x +
    (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    -- The balance above the effective balance at `x`.
    initialExcess x +
    -- The credits of other sources, such as rewards, and the deposits of a window before the fork.
    (events.map (residualCredit (config := config) high)).sum +
    depositHeadroom (config := config) x high events +
    -- The consolidations beyond the consolidation envelope of each epoch of the window.
    (transfer -
      driftHorizon x high * consolidationRateWith (preset := preset) (config := config) true
        (activeStakeWindowWith (config := config) true x high events)) +
    -- The largest exit cohort of one epoch, charged twice.
    2 * boundary +
    -- The rate of the envelope beyond three churns, once per epoch of the window.
    driftHorizon x high * rate

/-- From Electra, the flagged source envelope is three churns per epoch of its window, plus excess.

The excess charges the rate of the envelope beyond the three churns once per epoch. -/
theorem sourceDriftWith_le_gloasEnvelope {x : ForkedBeaconState preset}
    (electra : .pectra ≤ x.fork) (high boundary churn : Nat) (events : List (BalanceEvent preset)) :
    sourceDriftWith (config := config) true x high boundary events ≤
      3 * (driftHorizon x high * churn) +
        gloasEnvelopeExcess (config := config) x high boundary events (lossCorrection x events)
          (gloasExitCarryExcess (config := config) x high events) (consolidationCharge x events)
          (gloasEnvelopeRate (config := config) x high events - 3 * churn) := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_le electra
  -- Each queue is open on at most the epochs of the window.
  have exitOpen : exitHorizon (config := config) x high ≤ driftHorizon x high := by
    unfold exitHorizon driftHorizon
    omega
  have consolidationOpen :
      consolidationHorizon (config := config) x high ≤ driftHorizon x high := by
    unfold consolidationHorizon driftHorizon
    omega
  unfold sourceDriftWith exitWindowWith activationWindowWith depositChurnWindowWith
    gloasEnvelopeExcess gloasExitCarryExcess gloasEnvelopeRate exitRateWith
  simp only [electra, notBefore, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
  generalize exitChurnRateWith (config := config) true x high events = exit
  generalize activationRateWith (config := config) true x high events = activation
  generalize consolidationRateWith (preset := preset) (config := config) true
    (activeStakeWindowWith (config := config) true x high events) = consolidation
  generalize driftHorizon x high = epochs at *
  generalize exitHorizon (config := config) x high = exitEpochs at *
  generalize consolidationHorizon (config := config) x high = consolidationEpochs at *
  -- The window splits into the epochs before each queue opens and those after.
  have exitSplit := Nat.sub_mul epochs exitEpochs exit
  have consolidationSplit := Nat.sub_mul epochs consolidationEpochs consolidation
  have exitLe := Nat.mul_le_mul_right exit exitOpen
  have consolidationLe := Nat.mul_le_mul_right consolidation consolidationOpen
  -- The rate of each epoch is three churns plus its excess.
  have rate : epochs * (2 * exit + activation + 3 * consolidation) =
      2 * (epochs * exit) + epochs * activation + 3 * (epochs * consolidation) := by
    ring
  have excess : epochs * (2 * exit + activation + 3 * consolidation - 3 * churn) =
      epochs * (2 * exit + activation + 3 * consolidation) - 3 * (epochs * churn) := by
    rw [Nat.mul_sub, Nat.mul_left_comm]
  split_ifs <;> omega

/-- A larger bound on the rate beyond three churns gives a larger excess. -/
theorem gloasEnvelopeExcess_mono_rate (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (loss carry transfer : Nat) {rate bound : Nat}
    (le : rate ≤ bound) :
    gloasEnvelopeExcess (config := config) x high boundary events loss carry transfer rate ≤
      gloasEnvelopeExcess (config := config) x high boundary events loss carry transfer bound := by
  unfold gloasEnvelopeExcess
  have := Nat.mul_le_mul_left (driftHorizon x high) le
  omega

open Classical in
/-- From Gloas, conflicting finalized checkpoints keep the margin of the period less an excess. -/
theorem source_safety_of_weakSubjectivityPeriod_gloasEnvelope {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The reference state is from Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its weighted churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn config x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              (lossCorrection x eventsA)
              (gloasExitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              (consolidationCharge x eventsA)
              -- The rate beyond three weighted churns of EIP-8061 per epoch is excess.
              (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat
                eventsA - 3 * churn.toNat))
            (gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (lossCorrection x eventsB)
              (gloasExitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsB)
              (consolidationCharge x eventsB)
              (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat
                eventsB - 3 * churn.toNat)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) gloas
  -- The conflict puts `x` at or before the earlier finalized epoch.
  have start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have early := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  -- With the flag set, no run must end before Gloas, and no run crosses from before Electra.
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ := source_safetyWith shared left right
    parameters genesis delay twoSlots caps aligned true (fun off => by simp at off)
    (fun off => by simp at off) (fun before _ => absurd before (Nat.not_lt_of_le electra)) start
    enoughA enoughB ordered conflict
  refine ⟨eventsA, eventsB, replayedA, replayedB, ?_⟩
  rcases bound with bound | hashes
  swap
  · exact .inr hashes
  refine .inl ?_
  -- From Gloas, the window spends at most `SAFETY_DECAY` percent of half the total.
  have spent := churn_le_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk totalOk
    (by simp only [gloas, ↓reduceIte]; exact churnOk) within
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay] at spent ⊢
  have envelopeA := sourceDriftWith_le_gloasEnvelope (config := config) electra
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) churn.toNat eventsA
  have envelopeB := sourceDriftWith_le_gloasEnvelope (config := config) electra
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) churn.toNat eventsB
  -- Three churns per epoch, twice, are at most three times `SAFETY_DECAY` percent of the total.
  generalize gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
    (lossCorrection x eventsA)
    (gloasExitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsA)
    (consolidationCharge x eventsA)
    (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsA -
      3 * churn.toNat) = excessA at *
  generalize gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
    (lossCorrection x eventsB)
    (gloasExitCarryExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsB)
    (consolidationCharge x eventsB)
    (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat eventsB -
      3 * churn.toNat) = excessB at *
  have := le_max_left excessA excessB
  have := le_max_right excessA excessB
  rcases max_choice
    (sourceDriftWith (config := config) true x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
    (sourceDriftWith (config := config) true x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB) with same | same <;>
    rw [same] at bound <;> omega

/-- A larger bound on the losses gives a larger excess, from Gloas. -/
theorem gloasEnvelopeExcess_mono_loss (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) {loss bound : Nat} (carry transfer rate : Nat)
    (le : loss ≤ bound) :
    gloasEnvelopeExcess (config := config) x high boundary events loss carry transfer rate ≤
      gloasEnvelopeExcess (config := config) x high boundary events bound carry transfer rate := by
  unfold gloasEnvelopeExcess
  omega

open Classical in
/-- From Gloas, under the flagged guard, the margin of the period holds less a budget excess. -/
theorem source_safety_of_weakSubjectivityPeriod_gloasEnvelope_of_guard
    {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The reference state is from Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The registry at the end of the left run has at most `2^40` keys.
    (roomA : a.state.validators.data.size ≤ 2 ^ 40)
    -- The registry at the end of the right run has at most `2^40` keys.
    (roomB : b.state.validators.data.size ≤ 2 ^ 40)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The flagged guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAtWith config true x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    -- The period at `x`, its total active balance and its weighted churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn config x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              -- The flagged budget through two past the later finalized epoch bounds the losses.
              (lossBudgetWith (config := config) true x
                (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (gloasExitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              -- Both runs keep the consolidation charge of the events; no bound from `x` is proved.
              (consolidationCharge x eventsA)
              (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat
                eventsA - 3 * churn.toNat))
            (gloasEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (lossBudgetWith (config := config) true x
                (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (gloasExitCarryExcess (config := config) x
                b.state.finalizedCheckpoint.epoch.toNat eventsB)
              (consolidationCharge x eventsB)
              (gloasEnvelopeRate (config := config) x b.state.finalizedCheckpoint.epoch.toNat
                eventsB - 3 * churn.toNat)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  -- The conflict puts `x` at or before the earlier finalized epoch.
  have start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have early := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  -- The guard asks for a withdrawal delay of at least two epochs.
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
    omega
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ :=
    source_safety_of_weakSubjectivityPeriod_gloasEnvelope shared left right parameters genesis
      delay twoSlots caps aligned gloas enoughA enoughB ordered conflict periodOk totalOk churnOk
      within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- Each run is cut after its last step from epoch `high + 1`, where its losses fit the budget.
  have lossA := lossCorrection_le_lossBudgetWith_of_guard shared left genesis parameters caps
    aligned true (fun off => by simp at off) (fun _ => roomA) start guard twoSlots bands replayedA
  have lossB := lossCorrection_le_lossBudgetWith_of_guard shared right genesis parameters caps
    aligned true (fun off => by simp at off) (fun _ => roomB) start guard twoSlots bands replayedB
  gcongr
  · exact gloasEnvelopeExcess_mono_loss _ _ _ _ _ _ _ lossA
  · exact gloasEnvelopeExcess_mono_loss _ _ _ _ _ _ _ lossB

/-! ## The weighted churn -/

/-- A quotient of `s` passes that of `t` by at most the quotient of their difference, and one. -/
private theorem div_le_div_add_div_sub_add_one (s t q : Nat) :
    s / q ≤ t / q + (s - t) / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | positive
  · simp
  -- Each of `t` and `s - t` is below the next multiple of `q` after its quotient.
  have below := Nat.lt_mul_div_succ t positive
  have belowRest := Nat.lt_mul_div_succ (s - t) positive
  have split : s ≤ t + (s - t) := by omega
  have : s / q < t / q + (s - t) / q + 2 := by
    rw [Nat.div_lt_iff_lt_mul positive]
    generalize t / q = a at *
    generalize (s - t) / q = b at *
    generalize s - t = d at *
    have sum : (a + b + 2) * q = q * (a + 1) + q * (b + 1) := by
      rw [Nat.mul_comm, ← Nat.mul_add]
      congr 1
      omega
    rw [sum]
    omega
  omega

/-- The linear step of the Gloas envelope rate, with each churn and constant as a number. -/
private theorem gloasRate_linear {least cap gloasCap unit exit consolidation windowElectra
    windowExit windowConsolidation share exitGrowth consolidationGrowth w : Nat}
    -- The window exit churn, floored at `least`, is at most `exit` plus a share and `unit`.
    (exits : max least windowExit ≤ exit + exitGrowth + unit)
    -- The window consolidation churn is at most `consolidation` plus a share and `unit`.
    (consolidations : windowConsolidation ≤ consolidation + consolidationGrowth + unit)
    -- The Electra churn of the window is at most its Gloas exit churn.
    (electraExits : windowElectra ≤ windowExit)
    -- The Electra consolidation churn of the window is at most its Gloas one.
    (electraConsolidations : max least share - cap ≤ windowConsolidation)
    -- The Electra cap is at most the Gloas activation cap.
    (caps : cap ≤ gloasCap)
    -- The weighted churn `w` is `2 * exit / 3 + min(gloasCap, exit) / 3 + consolidation`.
    (value : w = 2 * exit / 3 + min gloasCap exit / 3 + consolidation) :
    -- The first term is twice the exit churn of the window, the larger of its two forms.
    2 * max (min cap (max least windowElectra)) (max least windowExit) +
        -- The second term is the activation churn of the window, the larger of its two forms.
        max (min cap (max least windowElectra)) (min gloasCap (max least windowExit)) +
        -- The third term is three consolidation churns of the window; `3 * w` comes off the sum.
        3 * max (max least share - cap) windowConsolidation - 3 * w ≤
      -- The sum is at most three shares of each kind, six increments `unit` and 4.
      3 * exitGrowth + 3 * consolidationGrowth + 6 * unit + 4 := by
  omega

/-- From Gloas, the envelope rate is three weighted churns plus an excess, for any config.

The excess is three shares of the window's growth over the total at each of two quotients.

Those are the Gloas exit quotient and the consolidation quotient.

Six churns add one increment of rounding each, and the weighted churn rounds down by up to 4.

The five order premises let each Gloas churn of the window bound its Electra churn.

They hold in the mainnet and minimal configs. -/
theorem gloasEnvelopeRate_sub_le {x : ForkedBeaconState preset}
    -- The state `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {total churn : UInt64}
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn config x.state = .ok churn)
    -- The Gloas exit quotient is at most the Electra one, so its churn is at least as large.
    (exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≤ config.CHURN_LIMIT_QUOTIENT)
    -- The Gloas consolidation quotient is at most the Electra one.
    (consolidationQuotient :
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≤ config.CHURN_LIMIT_QUOTIENT)
    -- The least Electra churn is at most the Electra activation and exit cap.
    (leastCap : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA ≤
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- One increment is at most that cap.
    (incrementCap : preset.EFFECTIVE_BALANCE_INCREMENT ≤
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- That cap is at most the Gloas activation cap.
    (activationCap : config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT ≤
      config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS)
    -- An epoch `high` and any list `events` of balance events.
    (high : Nat) (events : List (BalanceEvent preset)) :
    -- The envelope rate passes three weighted churns by at most the excess below.
    gloasEnvelopeRate (config := config) x high events - 3 * churn.toNat ≤
      -- Three shares of the growth of the funded window over the total, at the exit quotient.
      3 * ((activeStakeWindowWith (config := config) true x high events - total.toNat) /
          config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) +
        -- Three shares of that growth at the consolidation quotient.
        3 * ((activeStakeWindowWith (config := config) true x high events - total.toNat) /
          config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat) +
        -- Six churns add one increment of rounding each, and the weighted churn up to 4 Gwei.
        6 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 4 := by
  -- The three churns at `x` follow from its total active balance.
  obtain ⟨exit, activation, consolidation, exitOk, activationOk, consolidationOk, -, -, value⟩ :=
    gloasWeightedChurn_eq_ok_iff.mp churnOk
  simp only [getActivationChurnLimit, exitOk, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at activationOk
  obtain ⟨_, totalExit, exitNonzero, exitValue⟩ := getExitChurnLimit_ok_iff.mp exitOk
  cases totalOk.symm.trans totalExit
  obtain ⟨_, totalConsolidation, consolidationNonzero, consolidationValue⟩ :=
    (getConsolidationChurnLimit_ok_iff_of_gloas gloas).mp consolidationOk
  cases totalOk.symm.trans totalConsolidation
  subst activationOk
  -- The increment and the two Gloas quotients are not zero, since the churns compute.
  have positive := Nat.pos_of_ne_zero fun zero =>
    (roundToIncrement_ok_iff.mp exitValue).1 (UInt64.toNat_inj.mp zero)
  have exitPositive := Nat.pos_of_ne_zero fun zero => exitNonzero (UInt64.toNat_inj.mp zero)
  have consolidationPositive :=
    Nat.pos_of_ne_zero fun zero => consolidationNonzero (UInt64.toNat_inj.mp zero)
  simp only [UInt64.toNat_min, toNat_roundToIncrement exitValue,
    toNat_roundToIncrement consolidationValue, UInt64.toNat_max, UInt64.toNat_div] at value
  -- The total is at least one increment.
  have floor := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)).2.2
  -- Read each churn of the envelope at the funded window.
  unfold gloasEnvelopeRate exitChurnRateWith activationRateWith consolidationRateWith
    Apriori.exitChurnFor Apriori.activationChurnFor Apriori.gloasExitChurn
    Apriori.gloasConsolidationChurn Apriori.activationExitChurn Apriori.balanceChurn
    consolidationRate
  simp only [↓reduceIte]
  rw [UInt64.le_iff_toNat_le] at exitQuotient consolidationQuotient leastCap
  rw [UInt64.le_iff_toNat_le] at incrementCap activationCap
  generalize activeStakeWindowWith (config := config) true x high events = stake
  generalize total.toNat = t at *
  generalize churn.toNat = w at *
  generalize config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat = q at *
  generalize config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = k at *
  generalize config.CHURN_LIMIT_QUOTIENT.toNat = e at *
  generalize config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = m at *
  generalize config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat = cap at *
  generalize config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat = gcap at *
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = u at *
  -- The total is at least one increment, so the growth from the rounded window is at most that.
  have least : u ≤ t := floor ▸ Nat.le_max_left _ _
  have grow : max u stake - t ≤ stake - t := by omega
  generalize max u stake = s at *
  -- Each Gloas churn of the window passes its churn at `x` by a share of the growth and one unit.
  have exitShare := div_le_div_add_div_sub_add_one s t q
  have consolidationShare := div_le_div_add_div_sub_add_one s t k
  have exitGrow : (s - t) / q ≤ (stake - t) / q := Nat.div_le_div_right grow
  have consolidationGrow : (s - t) / k ≤ (stake - t) / k := Nat.div_le_div_right grow
  have exitRound := Nat.div_mul_le_self (s / q) u
  have consolidationRound := Nat.div_mul_le_self (s / k) u
  have exitMod := Nat.mod_lt (max m (t / q)) positive
  have consolidationMod := Nat.mod_lt (t / k) positive
  have exitRestLe := Nat.mod_le (max m (t / q)) u
  have consolidationRestLe := Nat.mod_le (t / k) u
  -- The Electra share of the window is at most each Gloas share, by the order of the quotients.
  have electraRound := Nat.div_add_mod' (s / e) u
  have electraMod := Nat.mod_lt (s / e) positive
  have electraExits : s / e / u * u ≤ s / q / u * u :=
    Nat.mul_le_mul_right u (Nat.div_le_div_right (Nat.div_le_div_left exitQuotient exitPositive))
  have electraConsolidations : s / e / u * u ≤ s / k / u * u :=
    Nat.mul_le_mul_right u
      (Nat.div_le_div_right (Nat.div_le_div_left consolidationQuotient consolidationPositive))
  generalize s / e / u * u = windowElectra at *
  generalize s / q / u * u = windowExit at *
  generalize s / k / u * u = windowConsolidation at *
  generalize max m (t / q) % u = exitRest at *
  generalize t / k % u = consolidationRest at *
  generalize s / e % u = electraRest at *
  generalize (stake - t) / q = exitGrowth at *
  generalize (stake - t) / k = consolidationGrowth at *
  generalize (s - t) / q = exitStep at *
  generalize (s - t) / k = consolidationStep at *
  generalize s / q = exitShareOf at *
  generalize s / k = consolidationShareOf at *
  generalize t / q = exitAt at *
  generalize t / k = consolidationAt at *
  -- So each Gloas churn of the window is its churn at `x`, a share of the growth and one unit.
  have exits : max m windowExit ≤ (max m exitAt - exitRest) + exitGrowth + u := by
    omega
  have consolidations :
      windowConsolidation ≤ (consolidationAt - consolidationRest) + consolidationGrowth + u := by
    omega
  -- The Electra consolidation churn is the Electra share less the cap, so below the Gloas churn.
  have electraConsolidations : max m (s / e) - cap ≤ windowConsolidation := by
    omega
  exact gloasRate_linear exits consolidations electraExits electraConsolidations activationCap
    value

/-- On mainnet, from Gloas, the envelope rate is three weighted churns plus a small excess. -/
theorem gloasEnvelopeRate_sub_le_mainnet {x : ForkedBeaconState Preset.mainnet}
    -- The state `x` is at Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {total churn : UInt64}
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn Config.mainnet x.state = .ok churn)
    -- An epoch `high` and any list `events` of balance events.
    (high : Nat) (events : List (BalanceEvent Preset.mainnet)) :
    -- The envelope rate passes three weighted churns by at most the excess below.
    gloasEnvelopeRate (config := Config.mainnet) x high events - 3 * churn.toNat ≤
      -- The excess is `9/65536` of the growth of the funded window over the total at `x`.
      9 * (activeStakeWindowWith (config := Config.mainnet) true x high events - total.toNat) /
        65536 +
        -- Six churns add one increment of rounding each, and the weighted churn up to 4 Gwei.
        6 * 10 ^ 9 + 4 := by
  have general := gloasEnvelopeRate_sub_le gloas totalOk churnOk (by decide) (by decide)
    (by decide) (by decide) (by decide) high events
  have exitQuotient : Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS.toNat = 32768 := by decide
  have consolidationQuotient :
      Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat = 65536 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := by decide
  rw [exitQuotient, consolidationQuotient, increment] at general
  -- Three shares of `1/32768` and three of `1/65536` make `9/65536`.
  omega

open Classical in
/-- On mainnet, from Gloas, conflicting finalized checkpoints keep the margin of the period. -/
theorem source_safety_of_weakSubjectivityPeriod_gloasEnvelope_mainnet
    {g x a b : ForkedBeaconState Preset.mainnet}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run Config.mainnet checks g x) (left : Run Config.mainnet checks x a)
    (right : Run Config.mainnet checks x b)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis Config.mainnet checks g)
    -- The reference state is from Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its weighted churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod Config.mainnet x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn Config.mainnet x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (gloasEnvelopeExcess (config := Config.mainnet) x
              b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              (lossCorrection x eventsA)
              (gloasExitCarryExcess (config := Config.mainnet) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              -- Both runs keep the consolidation charge of the events; no bound from `x` is proved.
              (consolidationCharge x eventsA)
              -- The rate past three weighted churns is at most `9/65536` of the window's growth.
              (9 * (activeStakeWindowWith (config := Config.mainnet) true x
                b.state.finalizedCheckpoint.epoch.toNat eventsA - total.toNat) / 65536 +
                  -- It adds six ether and 4 Gwei; the growth is the funded window less the total.
                  6 * 10 ^ 9 + 4))
            (gloasEnvelopeExcess (config := Config.mainnet) x
              b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (lossCorrection x eventsB)
              (gloasExitCarryExcess (config := Config.mainnet) x
                b.state.finalizedCheckpoint.epoch.toNat eventsB)
              (consolidationCharge x eventsB)
              (9 * (activeStakeWindowWith (config := Config.mainnet) true x
                b.state.finalizedCheckpoint.epoch.toNat eventsB - total.toNat) / 65536 +
                  6 * 10 ^ 9 + 4)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ :=
    source_safety_of_weakSubjectivityPeriod_gloasEnvelope shared left right
      ⟨by decide, by decide, by decide⟩ genesis (by decide) (by decide) CapOrder.mainnet
      maxEffectiveBalancesAligned_mainnet gloas enoughA enoughB ordered conflict periodOk totalOk
      churnOk within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- On mainnet the rate beyond three weighted churns fits its bound, in each run.
  have rateA := gloasEnvelopeRate_sub_le_mainnet gloas totalOk churnOk
    b.state.finalizedCheckpoint.epoch.toNat eventsA
  have rateB := gloasEnvelopeRate_sub_le_mainnet gloas totalOk churnOk
    b.state.finalizedCheckpoint.epoch.toNat eventsB
  gcongr
  · exact gloasEnvelopeExcess_mono_rate _ _ _ _ _ _ _ rateA
  · exact gloasEnvelopeExcess_mono_rate _ _ _ _ _ _ _ rateB

open Classical in
/-- On mainnet, from Gloas, under the flagged guard, the period's margin holds less an excess. -/
theorem source_safety_of_weakSubjectivityPeriod_gloasEnvelope_mainnet_of_guard
    {g x a b : ForkedBeaconState Preset.mainnet}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run Config.mainnet checks g x) (left : Run Config.mainnet checks x a)
    (right : Run Config.mainnet checks x b)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis Config.mainnet checks g)
    -- The reference state is from Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The registry at the end of the left run has at most `2^40` keys.
    (roomA : a.state.validators.data.size ≤ 2 ^ 40)
    -- The registry at the end of the right run has at most `2^40` keys.
    (roomB : b.state.validators.data.size ≤ 2 ^ 40)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The flagged guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAtWith Config.mainnet true x
      (b.state.finalizedCheckpoint.epoch.toNat + 1))
    -- The period at `x`, its total active balance and its weighted churn.
    {period total churn : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod Config.mainnet x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The weighted churn of EIP-8061 at `x` is `churn`.
    (churnOk : gloasWeightedChurn Config.mainnet x.state = .ok churn)
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (gloasEnvelopeExcess (config := Config.mainnet) x
              b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              -- The flagged budget through two past the later finalized epoch bounds the losses.
              (lossBudgetWith (config := Config.mainnet) true x
                (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (gloasExitCarryExcess (config := Config.mainnet) x
                b.state.finalizedCheckpoint.epoch.toNat eventsA)
              -- Both runs keep the consolidation charge of the events; no bound from `x` is proved.
              (consolidationCharge x eventsA)
              -- The rate past three weighted churns is at most `9/65536` of the window's growth.
              (9 * (activeStakeWindowWith (config := Config.mainnet) true x
                b.state.finalizedCheckpoint.epoch.toNat eventsA - total.toNat) / 65536 +
                  -- It adds six ether and 4 Gwei; the growth is the funded window less the total.
                  6 * 10 ^ 9 + 4))
            (gloasEnvelopeExcess (config := Config.mainnet) x
              b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (lossBudgetWith (config := Config.mainnet) true x
                (b.state.finalizedCheckpoint.epoch.toNat + 1))
              (gloasExitCarryExcess (config := Config.mainnet) x
                b.state.finalizedCheckpoint.epoch.toNat eventsB)
              (consolidationCharge x eventsB)
              (9 * (activeStakeWindowWith (config := Config.mainnet) true x
                b.state.finalizedCheckpoint.epoch.toNat eventsB - total.toNat) / 65536 +
                  6 * 10 ^ 9 + 4)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  have start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have early := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ :=
    source_safety_of_weakSubjectivityPeriod_gloasEnvelope_mainnet shared left right genesis gloas
      enoughA enoughB ordered conflict periodOk totalOk churnOk within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- Each run is cut after its last step from epoch `high + 1`, where its losses fit the budget.
  have lossA := lossCorrection_le_lossBudgetWith_of_guard shared left genesis
    ⟨by decide, by decide, by decide⟩ CapOrder.mainnet maxEffectiveBalancesAligned_mainnet true
    (fun off => by simp at off) (fun _ => roomA) start guard (by decide)
    Preset.incrementWithinUpwardBand_mainnet replayedA
  have lossB := lossCorrection_le_lossBudgetWith_of_guard shared right genesis
    ⟨by decide, by decide, by decide⟩ CapOrder.mainnet maxEffectiveBalancesAligned_mainnet true
    (fun off => by simp at off) (fun _ => roomB) start guard (by decide)
    Preset.incrementWithinUpwardBand_mainnet replayedB
  gcongr
  · exact gloasEnvelopeExcess_mono_loss _ _ _ _ _ _ _ lossA
  · exact gloasEnvelopeExcess_mono_loss _ _ _ _ _ _ _ lossB

/-! ## Phase 0 to Deneb -/

/-- The terms of the source envelope beyond `churn` three times per epoch, before Electra.

The losses of the reference keys enter through `loss`, as from Electra. -/
noncomputable def countEnvelopeExcess (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn loss : Nat) : Nat :=
  -- The exits already scheduled at `x`, charged twice.
  2 * scheduledExitCarry x high +
    -- A bound on the non-slashing losses of the reference keys, charged twice.
    2 * loss +
    -- The validators that wait for activation at `x`.
    activationCarry x +
    -- A window that reaches the Electra fork epoch: its exit churn from there, twice, and more.
    2 * (exitHorizon (config := config) x high * exitRate (config := config) x high events +
      consolidationHorizon (config := config) x high *
        consolidationRate (preset := preset) (config := config)
          (activeStakeWindow (config := config) x high events)) +
    -- Such a window charges the deposit churn of every epoch and the initial excess.
    (if config.ELECTRA_FORK_EPOCH.toNat ≤ high + 1 then
      depositChurnWindow (config := config) x high events + initialExcess x else 0) +
    -- The credits of the events and the consolidation charge.
    (events.map (residualCredit (config := config) high)).sum + consolidationCharge x events +
    -- The deposits of a window before the fork.
    depositHeadroom (config := config) x high events +
    -- The largest exit cohort of one epoch, charged twice.
    2 * boundary +
    -- The count churn of the window above `churn`, three times per epoch of the window.
    3 * (driftHorizon x high *
      (max 1 (countChurn (config := config) x high) * preset.MAX_EFFECTIVE_BALANCE.toNat - churn))

/-- Before Electra, the source envelope is three churns per epoch of its window, plus excess.

Exits take two count churns per epoch, and activations the third. -/
theorem sourceDrift_le_countEnvelope {x : ForkedBeaconState preset} (before : x.fork < .pectra)
    (high boundary churn : Nat) (events : List (BalanceEvent preset)) :
    sourceDrift (config := config) x high boundary events ≤
      3 * (driftHorizon x high * churn) +
        countEnvelopeExcess (config := config) x high boundary events churn
          (lossCorrection x events) := by
  have notElectra : ¬ .pectra ≤ x.fork := Nat.not_le_of_lt before
  unfold sourceDrift exitWindow activationWindow countEnvelopeExcess queueCarry
  simp only [notElectra, ↓reduceDIte, before, ↓reduceIte, Nat.add_zero]
  generalize countChurn (config := config) x high = count
  -- The count churn of an epoch, weighed at the largest balance, is `churn` plus its excess.
  have split : driftHorizon x high * (max 1 count * preset.MAX_EFFECTIVE_BALANCE.toNat) ≤
      driftHorizon x high * churn +
        driftHorizon x high * (max 1 count * preset.MAX_EFFECTIVE_BALANCE.toNat - churn) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have lower : driftHorizon x high * count * preset.MAX_EFFECTIVE_BALANCE.toNat ≤
      driftHorizon x high * (max 1 count * preset.MAX_EFFECTIVE_BALANCE.toNat) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  split_ifs <;> omega

/-- Before Electra, the total active balance is at most one cap per active validator. -/
private theorem total_le_count_cap {g x : ForkedBeaconState preset}
    -- A run from `g` to `x`.
    (shared : Run config checks g x)
    -- The run starts at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The state `x` is before Electra.
    (before : x.fork < .pectra)
    -- The preset has a positive `MAX_EFFECTIVE_BALANCE`.
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- Some validator is active at the current epoch of `x`.
    (someActive : 0 < (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length)
    -- The total active balance at `x` is `total`.
    {total : UInt64} (totalOk : getTotalActiveBalance x.state = .ok total) :
    -- That total is at most `MAX_EFFECTIVE_BALANCE` for each validator active at `x`.
    total.toNat ≤ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length *
      preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  have capped := shared.effectiveBalance_capped genesis caps
  have notElectra : ¬ Fork.pectra ≤ x.fork := Nat.not_le_of_lt before
  -- Each active validator weighs at most the largest effective balance.
  have each : ∀ index : ValidatorIndex,
      balanceAt x.state index.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
    intro index
    unfold balanceAt
    cases found : x.state.validators.data[index.toNat]? with
    | none => exact Nat.zero_le _
    | some v =>
      have bound := capped v (Array.mem_of_getElem? found)
      simpa [maxEffectiveBalanceAtFork, getMaxEffectiveBalance, notElectra] using
        UInt64.le_iff_toNat_le.mp bound
  have stakeLe := (Finset.sum_le_card_nsmul _ (fun index => balanceAt x.state index.toNat)
    preset.MAX_EFFECTIVE_BALANCE.toNat fun index _ => each index).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le
        (getActiveValidatorIndices x.state (getCurrentEpoch x.state))))
  -- One increment divides the largest balance, so it is at most that balance.
  have increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat := by
    have divides := congrArg UInt64.toNat aligned.1
    rw [UInt64.toNat_mod] at divides
    exact Nat.le_of_dvd positive (Nat.dvd_of_mod_eq_zero divides)
  rw [totalEq]
  refine max_le (increment.trans ?_) (by simpa [Models.stake] using stakeLe)
  exact Nat.le_mul_of_pos_left _ someActive

open Classical in
/-- Before Electra, two conflicting finalized checkpoints keep the margin of the period at `x`. -/
theorem source_safety_of_weakSubjectivityPeriod_before_electra
    {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The largest effective balance before Electra is a whole number of ether.
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The reference state is before Electra.
    (before : x.fork < .pectra)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn of validators.
    {period total delta : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The validator churn limit at `x` is `delta`, the churn that the period counts.
    (deltaOk : getValidatorChurnLimit config x.state = .ok delta)
    -- Balances are large: `230 T < 320 t` in ether, with `T` the largest effective balance.
    (largeBalances : 230 * (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat) <
      -- Here `t` is the average balance of the active validators at `x`, in ether.
      320 * (total.toNat / (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length /
        ETH_TO_GWEI.toNat))
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- At decay 10, no excess and no slashing, at least `7/30` of the total is accountable.
          --
          -- The Phase 0 weak subjectivity guide sets the decay at 10, §Configs.
          3 * SAFETY_DECAY.toNat * total.toNat +
          -- Two thirds of the larger excess of the two runs are added.
          200 * max
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              -- The churn of each epoch is `delta` validators of the largest effective balance.
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsA))
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ := source_safety shared left right
    parameters genesis delay twoSlots caps aligned earlyA earlyB startEpoch enoughA enoughB
    ordered conflict
  refine ⟨eventsA, eventsB, replayedA, replayedB, ?_⟩
  rcases bound with bound | hashes
  swap
  · exact .inr hashes
  refine .inl ?_
  -- The period spends `SAFETY_DECAY` percent of the total on three churns per epoch, twice.
  have spent : 20 * (driftHorizon x b.state.finalizedCheckpoint.epoch.toNat * delta.toNat *
      preset.MAX_EFFECTIVE_BALANCE.toNat) ≤ total.toNat := by
    by_cases positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat
    · -- With large balances, some validator is active.
      have someActive :
          0 < (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length := by
        apply Nat.pos_of_ne_zero
        intro none
        rw [none, Nat.div_zero, Nat.zero_div] at largeBalances
        omega
      have moved := churn_le_of_computeWeakSubjectivityPeriod_lt_electra before periodOk totalOk
        deltaOk wholeEther
        (total_le_count_cap shared genesis caps aligned before positive someActive totalOk)
        (.inl largeBalances)
      refine Nat.le_trans (Nat.mul_le_mul_left 20 ?_) moved
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ within)
    · simp only [Nat.not_lt, Nat.le_zero] at positive
      simp [positive]
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay]
  have envelopeA := sourceDrift_le_countEnvelope (config := config) before
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left)
    (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) eventsA
  have envelopeB := sourceDrift_le_countEnvelope (config := config) before
    b.state.finalizedCheckpoint.epoch.toNat
    (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right)
    (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) eventsB
  have assoc : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat *
      (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) =
        driftHorizon x b.state.finalizedCheckpoint.epoch.toNat * delta.toNat *
          preset.MAX_EFFECTIVE_BALANCE.toNat := (Nat.mul_assoc _ _ _).symm
  rw [assoc] at envelopeA envelopeB
  have := le_max_left
    (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
      (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsA))
    (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
      (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsB))
  have := le_max_right
    (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
      (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsA))
    (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
      (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsB))
  have := le_max_left
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB)
  have := le_max_right
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB)
  rcases max_choice
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
    (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
      (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB) with same | same <;>
    rw [same] at bound <;> omega

/-- A larger bound on the losses gives a larger excess, before Electra. -/
theorem countEnvelopeExcess_mono_loss (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn : Nat) {loss bound : Nat} (le : loss ≤ bound) :
    countEnvelopeExcess (config := config) x high boundary events churn loss ≤
      countEnvelopeExcess (config := config) x high boundary events churn bound := by
  unfold countEnvelopeExcess
  omega

open Classical in
/-- Before Electra, under the guard, the margin of the period holds less an excess of budgets. -/
theorem source_safety_of_weakSubjectivityPeriod_before_electra_of_guard
    {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The largest effective balance before Electra is a whole number of ether.
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The reference state is before Electra.
    (before : x.fork < .pectra)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the later finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past the later finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAt config x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    -- The period at `x`, its total active balance and its churn of validators.
    {period total delta : UInt64}
    -- The weak subjectivity period at `x` is `period`.
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    -- The total active balance at `x` is `total`.
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- The validator churn limit at `x` is `delta`, the churn that the period counts.
    (deltaOk : getValidatorChurnLimit config x.state = .ok delta)
    -- Balances are large: `230 T < 320 t` in ether, with `T` the largest effective balance.
    (largeBalances : 230 * (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat) <
      -- Here `t` is the average balance of the active validators at `x`, in ether.
      320 * (total.toNat / (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length /
        ETH_TO_GWEI.toNat))
    -- The epochs from `x` to one past the later finalized epoch fit in the period less the delay.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the steps of its run that start by one past the later finalized epoch.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the later finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past the later finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- It is at most the accountable stake plus two thirds of the larger excess.
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat)
              -- The loss budget through two past the later finalized epoch bounds the losses.
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1)))
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat)
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, eventsB, replayedA, replayedB, bound⟩ :=
    source_safety_of_weakSubjectivityPeriod_before_electra shared left right parameters genesis
      delay twoSlots caps aligned wholeEther before earlyA earlyB startEpoch enoughA enoughB
      ordered conflict periodOk totalOk deltaOk largeBalances within
  refine ⟨eventsA, eventsB, replayedA, replayedB, bound.imp_left fun margin => margin.trans ?_⟩
  -- Each run is cut after its last step from epoch `high + 1`, where its losses fit the budget.
  have lossA := lossCorrection_le_lossBudget_of_guard shared left genesis parameters caps aligned
    earlyA startEpoch guard twoSlots bands replayedA
  have lossB := lossCorrection_le_lossBudget_of_guard shared right genesis parameters caps aligned
    earlyB startEpoch guard twoSlots bands replayedB
  gcongr
  · exact countEnvelopeExcess_mono_loss _ _ _ _ _ lossA
  · exact countEnvelopeExcess_mono_loss _ _ _ _ _ lossB

end EthLib.Consensus.DirectSafety
