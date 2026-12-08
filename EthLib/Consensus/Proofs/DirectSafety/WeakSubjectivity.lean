module

public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
public import EthLib.Consensus.Proofs.DirectSafety.LeakBudget
public import EthLib.Consensus.Proofs.DirectSafety.SourceSafety
public import EthLib.Consensus.Proofs.WeakSubjectivity
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Direct safety within the weak subjectivity period

From Electra, the source envelope is at most three envelope rates per epoch plus an excess.

When its window fits in the period less the withdrawal delay, the margin holds less the excess.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, and it loses two thirds of the excess.

The consolidation charge stays read from the events.

A bound read at `x` alone would charge each consolidating key its whole balance.

Past Gloas the margin holds less two thirds of the a priori drift beyond three churns per epoch.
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
/-- From Electra, two conflicting finalized checkpoints keep the margin of the period at `x`.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, less two thirds of the excess of an envelope.

Its window, from `x` to one epoch past the later finalized epoch, fits in the period less the delay.

Otherwise the hashes of the runs show evidence. -/
theorem source_safety_of_weakSubjectivityPeriod {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the parameters.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The withdrawal delay is at least two epochs, so the funded window bounds the active stake.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch and orders its caps.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The reference state is from Electra, and each run ends before Gloas.
    (electra : .pectra ≤ x.fork)
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- Each run keeps enough active stake through one epoch past its finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The runs finalize conflicting checkpoints, and the right one is no earlier.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn.
    {period total churn : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    -- The epochs from `x` to one epoch past the later finalized epoch are epochs of churn.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the balance replay of its run up to the later finalized epoch.
    ∃ eventsA eventsB,
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      --
      -- It is at most the accountable stake plus two thirds of the larger excess.
      --
      -- Take `SAFETY_DECAY` at 10, no excess, and an unslashed stake equal to the total.
      --
      -- Then the accountable stake is at least `7/30` of the total.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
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
  obtain ⟨total', totalOk', periodOk'⟩ := balanceChurnPeriod_of_computeWeakSubjectivityPeriod_eq_ok
    electra periodOk (by simp only [notGloas, ↓reduceIte]; exact churnOk)
  rw [totalOk, Except.ok.injEq] at totalOk'
  subst totalOk'
  -- The period spends `SAFETY_DECAY` percent of the total on its epochs of churn.
  have spent := churn_le_of_balanceChurnPeriod_eq_ok periodOk'
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay] at spent ⊢
  have fits : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat * churn.toNat ≤
      (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat :=
    Nat.mul_le_mul_right _ within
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
/-- From Electra, under the guard, the margin of the period holds less an excess of budgets.

In the excess, the loss budget through two epochs past the later finalized epoch bounds the losses.

Otherwise the hashes of the runs show evidence. -/
theorem source_safety_of_weakSubjectivityPeriod_of_guard {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork)
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAt config x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    {period total churn : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    (churnOk : getBalanceChurnLimit config x.state = .ok churn)
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∃ eventsA eventsB,
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat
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
/-- From Electra, also past Gloas, conflicting finalized checkpoints keep the margin of the period.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, less two thirds of the a priori excess.

Its window, from `x` to one epoch past the later finalized epoch, fits in the period less the delay.

From Gloas, the period counts the weighted churn of EIP-8061.

It is the a priori bound with three churns per epoch charged to the budget of the period.

So the margin is whole only when the excess is zero.

Otherwise the hashes of the runs show evidence. -/
theorem source_safety_of_weakSubjectivityPeriod_gloas {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the parameters.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The preset has at least two slots per epoch and orders its caps.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The reference state is from Electra.
    (electra : .pectra ≤ x.fork)
    -- Assume that from Gloas the registry at the end of each run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Both runs end before PQ.
    (beforePqA : a.fork < .pq) (beforePqB : b.fork < .pq)
    -- Each run keeps enough active stake through one epoch past its finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The runs finalize conflicting checkpoints, and the right one is no earlier.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn.
    {period total churn : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    -- From Gloas the churn is the weighted churn, and before it the balance churn.
    (churnOk : if .glamsterdam ≤ x.fork then gloasWeightedChurn config x.state = .ok churn
      else getBalanceChurnLimit config x.state = .ok churn)
    -- The epochs from `x` to one epoch past the later finalized epoch are epochs of churn.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
    --
    -- It is at most the accountable stake plus two thirds of the a priori excess.
    100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * aprioriExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
            churn.toNat ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  -- The conflict puts `x` at or before the earlier finalized epoch.
  have start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have early := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  rcases (accountable_safety_of_lt_pq shared left right parameters genesis beforePqA beforePqB
    enoughA enoughB ordered
    conflict).aprioriFork genesis parameters caps aligned twoSlots roomA roomB beforePqA beforePqB
    start with bound | hashes
  swap
  · exact .inr hashes
  refine .inl ?_
  -- The period at `x` is the balance churn period of its churn.
  obtain ⟨total', totalOk', periodOk'⟩ :=
    balanceChurnPeriod_of_computeWeakSubjectivityPeriod_eq_ok electra periodOk churnOk
  rw [totalOk, Except.ok.injEq] at totalOk'
  subst totalOk'
  -- The period spends `SAFETY_DECAY` percent of the total on its epochs of churn.
  have spent := churn_le_of_balanceChurnPeriod_eq_ok periodOk'
  have decay : SAFETY_DECAY.toNat = 10 := rfl
  rw [decay] at spent ⊢
  have fits : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat * churn.toNat ≤
      (period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) * churn.toNat :=
    Nat.mul_le_mul_right _ within
  unfold aprioriExcess
  omega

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

/-- Before Electra, the total active balance is at most `T` per active validator.

Here `T` is `MAX_EFFECTIVE_BALANCE`.

The preset must have a positive `MAX_EFFECTIVE_BALANCE`, a whole number of increments. -/
private theorem total_le_count_cap {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (before : x.fork < .pectra) (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    (someActive : 0 < (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length)
    {total : UInt64} (totalOk : getTotalActiveBalance x.state = .ok total) :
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
      simpa [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, notElectra] using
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
/-- Before Electra, two conflicting finalized checkpoints keep the margin of the period at `x`.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, less two thirds of the excess of an envelope.

Its window, from `x` to one epoch past the later finalized epoch, fits in the period less the delay.

Otherwise the hashes of the runs show evidence. -/
theorem source_safety_of_weakSubjectivityPeriod_before_electra
    {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the parameters.
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch and orders its caps.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The largest effective balance before Electra is a whole number of ether.
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The reference state is before Electra, and each run ends before Gloas.
    (before : x.fork < .pectra)
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- Each run keeps enough active stake through one epoch past its finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The runs finalize conflicting checkpoints, and the right one is no earlier.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The period at `x`, its total active balance and its churn of validators.
    {period total delta : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    (deltaOk : getValidatorChurnLimit config x.state = .ok delta)
    -- Large balances, `230 T < 320 t` in ether, where the period counts the churn of validators.
    --
    -- Here `T` is the largest effective balance and `t` the average of the active validators.
    (largeBalances : 230 * (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat) <
      320 * (total.toNat / (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length /
        ETH_TO_GWEI.toNat))
    -- The epochs from `x` to one epoch past the later finalized epoch are epochs of churn.
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each excess reads the balance replay of its run up to the later finalized epoch.
    ∃ eventsA eventsB,
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- A third of the unslashed stake, less `SAFETY_DECAY` percent of the total, is bounded.
      --
      -- It is at most the accountable stake plus two thirds of the larger excess.
      --
      -- The churn of each epoch is `delta` validators of the largest effective balance.
      --
      -- Take `SAFETY_DECAY` at 10, no excess, and an unslashed stake equal to the total.
      --
      -- Then the accountable stake is at least `7/30` of the total.
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsA))
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat) (lossCorrection x eventsB)) ∨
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
        largeBalances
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
/-- Before Electra, under the guard, the margin of the period holds less an excess of budgets.

In the excess, the loss budget through two epochs past the later finalized epoch bounds the losses.

Otherwise the hashes of the runs show evidence. -/
theorem source_safety_of_weakSubjectivityPeriod_before_electra_of_guard
    {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (wholeEther : preset.MAX_EFFECTIVE_BALANCE.toNat % ETH_TO_GWEI.toNat = 0)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    (before : x.fork < .pectra)
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The guard of the window through two epochs past the later finalized epoch.
    (guard : Apriori.aprioriGuardAt config x (b.state.finalizedCheckpoint.epoch.toNat + 1))
    {period total delta : UInt64}
    (periodOk : computeWeakSubjectivityPeriod config x.state = .ok period)
    (totalOk : getTotalActiveBalance x.state = .ok total)
    (deltaOk : getValidatorChurnLimit config x.state = .ok delta)
    (largeBalances : 230 * (preset.MAX_EFFECTIVE_BALANCE.toNat / ETH_TO_GWEI.toNat) <
      320 * (total.toNat / (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).length /
        ETH_TO_GWEI.toNat))
    (within : driftHorizon x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∃ eventsA eventsB,
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      (100 * Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          3 * SAFETY_DECAY.toNat * total.toNat +
          200 * max
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat)
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1)))
            (countEnvelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
              (delta.toNat * preset.MAX_EFFECTIVE_BALANCE.toNat)
              (lossBudget (config := config) x (b.state.finalizedCheckpoint.epoch.toNat + 1))) ∨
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
