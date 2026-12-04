module

public import EthLib.Consensus.Proofs.DirectSafety.SourceSafety
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Direct safety within the weak subjectivity period

From Electra, the source envelope is at most three envelope rates per epoch plus an excess.

When its window fits in the period less the withdrawal delay, the margin holds less the excess.

The margin is `1/3 - SAFETY_DECAY/100` of the stake, and it loses two thirds of the excess.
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

/-- The credit of an event that the envelope charges, when the event is a consolidation. -/
def consolidationCredit (high : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .consolidations then residualCredit (config := config) high event else 0

/-- The credit of an event that the envelope charges, when the event is not a consolidation. -/
def otherCredit (high : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .consolidations then 0 else residualCredit (config := config) high event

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

/-- The terms of the source envelope beyond `churn` three times per epoch, from Electra. -/
def envelopeExcess (x : ForkedBeaconState preset) (high boundary : Nat)
    (events : List (BalanceEvent preset)) (churn : Nat) : Nat :=
  -- The exits already scheduled at `x` and the queue balances left there, charged twice.
  --
  -- The epochs before each queue opens are not charged churn, so this excess is net of them.
  2 * exitCarryExcess (config := config) x high events +
    -- The non-slashing losses of the reference keys beyond their headroom, charged twice.
    2 * lossCorrection x events +
    -- The validators that wait for activation at `x`, and the deposit balance left there.
    activationCarry x +
    (if electra : .pectra ≤ x.fork then (x.state.depositBalanceToConsume electra).toNat else 0) +
    -- The balance above the effective balance at `x`.
    initialExcess x +
    -- The credits of other sources, such as rewards, and the deposits of a window before the fork.
    (events.map (otherCredit (config := config) high)).sum +
    depositHeadroom (config := config) x high events +
    -- The consolidation credits beyond the consolidation rate of each epoch of the window.
    ((events.map (consolidationCredit (config := config) high)).sum -
      driftHorizon x high * consolidationRate (preset := preset) (config := config)
        (activeStakeWindow (config := config) x high events)) +
    -- The largest exit cohort of one epoch, charged twice.
    2 * boundary +
    -- The rate of the envelope above `churn`, three times per epoch of the window.
    3 * (driftHorizon x high * (envelopeRate (config := config) x high events - churn))

/-- The credits of the envelope are the consolidation credits plus the other credits. -/
theorem residualCredit_sum_eq (high : Nat) (events : List (BalanceEvent preset)) :
    (events.map (residualCredit (config := config) high)).sum =
      (events.map (consolidationCredit (config := config) high)).sum +
        (events.map (otherCredit (config := config) high)).sum := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, consolidationCredit, otherCredit]
    split <;> omega

/-- From Electra, the source envelope is three envelope rates per epoch of its window, plus excess.

Exits take two rates per epoch, and deposits and consolidation credits share the third. -/
theorem sourceDrift_le_envelope {x : ForkedBeaconState preset} (electra : .pectra ≤ x.fork)
    (high boundary churn : Nat) (events : List (BalanceEvent preset)) :
    sourceDrift (config := config) x high boundary events ≤
      3 * (driftHorizon x high * churn) +
        envelopeExcess (config := config) x high boundary events churn := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_le electra
  have credits := residualCredit_sum_eq (config := config) high events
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
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat)
            (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB
                churn.toNat) ∨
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
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat)
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat)
    omega
  · rw [max_eq_left order] at bound
    have := le_max_left
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA churn.toNat)
      (envelopeExcess (config := config) x b.state.finalizedCheckpoint.epoch.toNat
        (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB churn.toNat)
    omega

end EthLib.Consensus.DirectSafety
