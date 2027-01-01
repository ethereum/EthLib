module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun
public import Mathlib.Analysis.Complex.Exponential
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: the decay of offline stake in an inactivity leak, from Altair

In a leak, each epoch charges an absent validator a penalty that grows with its score.

The stake of the offline validators still active falls by a factor, up to an allowance for each.

[Pavloff et al.][pat], Section 4.3, item 3, gives the stake `s0 * exp(-t^2 / 2^25)` in a model.

[pat]: https://arxiv.org/abs/2404.16363v2
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- One penalty step contracts the balance above the gap, up to one Gwei of rounding. -/
private theorem balance_le_exp_of_penalty {b e z score bias q t gap start : Nat}
    (biasPos : 0 < bias) (qPos : 0 < q) (scored : bias * (t + 1) ≤ score)
    (paid : z ≤ b - e * score / (bias * q)) (near : b ≤ e + gap)
    (prior : (b : ℝ) ≤ start * Real.exp (-((t : ℝ) * (t + 1)) / (2 * q)) + (gap + t : Nat)) :
    (z : ℝ) ≤ start * Real.exp (-(((t : ℝ) + 1) * (t + 1 + 1)) / (2 * q)) +
      (gap + (t + 1) : Nat) := by
  by_cases empty : z = 0
  · rw [empty, Nat.cast_zero]
    positivity
  -- A positive remainder rules out truncation at zero in the natural number subtraction.
  have covers : z + e * score / (bias * q) ≤ b := by omega
  have floorLoss := Nat.lt_mul_div_succ (e * score) (Nat.mul_pos biasPos qPos)
  have h : e * (t + 1) < q * (e * score / (bias * q) + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := bias)
    rw [← Nat.mul_assoc bias q, Nat.mul_left_comm bias e]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ scored) floorLoss
  have cost : z * q + e * (t + 1) ≤ b * q + q := by
    rw [Nat.mul_succ q, Nat.mul_comm q] at h
    have upper := Nat.mul_le_mul_right q covers
    rw [Nat.add_mul] at upper
    omega
  have cast : (z : ℝ) * q + e * ((t : ℝ) + 1) ≤ b * (q : ℝ) + q := by exact_mod_cast cost
  let r := ((t : ℝ) + 1) / q
  have pos : 0 < (q : ℝ) := by exact_mod_cast qPos
  have one : (z : ℝ) + e * r ≤ b + (1 : ℝ) := by
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [add_mul, mul_assoc, show r * q = (t : ℝ) + 1 from div_mul_cancel₀ _ pos.ne',
      add_mul, one_mul]
    exact cast
  -- The comparison 1 - exp(-r) <= r also holds for r greater than one.
  have small : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have low := Real.add_one_le_exp (-r)
  have delta := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-r) ≤ r by linarith)
    (Nat.cast_nonneg (α := ℝ) e)
  have deficit := mul_le_mul_of_nonneg_right
    (show (b : ℝ) ≤ e + (gap : ℝ) by exact_mod_cast near) (sub_nonneg.mpr small)
  push_cast at prior ⊢
  have discounted := mul_le_mul_of_nonneg_right prior (Real.exp_pos (-r)).le
  have error := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) t)
  have next : -(((t : ℝ) + 1) * (t + 1 + 1)) / (2 * q) =
      -((t : ℝ) * (t + 1)) / (2 * q) + -r := by
    dsimp [r]
    field_simp
    ring
  rw [next, Real.exp_add]
  linarith only [one, delta, deficit, discounted, error]

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {states slotted : Nat → BeaconState preset fork} {n gap : Nat} {i : ValidatorIndex}
  {v : Validator}

/-- Between two visited states, the registry keeps its entries and the slot does not fall. -/
private theorem registryLifecycle_of_leakRun
    (slots : ∀ t < n, advanceSlot config checks (states t) = .ok (slotted t))
    (quiet : ∀ t < n, Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey)
      (slotted t) (states (t + 1)))
    {l r : Nat} (le : l ≤ r) (bound : r ≤ n) :
    RegistryLifecycle (states l) (states r) ∧ (states l).slot.toNat ≤ (states r).slot.toNat := by
  induction le with
  | refl => exact ⟨.refl _, le_rfl⟩
  | @step k _ ih =>
    obtain ⟨life, time⟩ := ih (by omega)
    have one := slots k bound
    have rest : ∀ x,
        Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) (slotted k) x →
        RegistryLifecycle (slotted k) x ∧ (slotted k).slot.toNat ≤ x.slot.toNat := by
      intro x steps
      induction steps with
      | refl => exact ⟨.refl _, le_rfl⟩
      | tail _ step kept =>
        cases step with
        | slot ok _ =>
          exact ⟨kept.1.trans (registryLifecycle_advanceSlot ok),
            kept.2.trans (by rw [advanceSlot_slot ok]; omega)⟩
        | block _ _ ok _ _ _ =>
          exact ⟨kept.1.trans (registryLifecycle_processBlock ok),
            by rw [processBlock_slot ok]; exact kept.2⟩
    obtain ⟨part, later⟩ := rest _ (quiet k bound)
    rw [advanceSlot_slot one] at later
    exact ⟨(life.trans (registryLifecycle_advanceSlot one)).trans part,
      time.trans ((Nat.le_succ _).trans later)⟩

/-- A validator active at the end was active before, so the score update includes it. -/
private theorem isEligibleValidator_of_active_later {u w : Validator}
    {x y z : BeaconState preset fork}
    -- At the first state it was activated by the previous epoch.
    (early : v.activationEpoch ≤ getPreviousEpoch x)
    -- The registry holds it at the first state.
    (start : x.validators.data[i.toNat]? = some v)
    -- The registry holds it at the middle state.
    (mid : y.validators.data[i.toNat]? = some u)
    -- The registry holds it at the last state.
    (last : z.validators.data[i.toNat]? = some w)
    -- It is active at the last state.
    (active : isActiveValidator w (getCurrentEpoch z))
    -- The registry keeps its entries and the slot does not fall, to the middle state.
    (first : RegistryLifecycle x y ∧ x.slot.toNat ≤ y.slot.toNat)
    -- The same holds from the middle state to the last.
    (second : RegistryLifecycle y z ∧ y.slot.toNat ≤ z.slot.toNat) :
    -- It is eligible at the previous epoch of the middle state.
    isEligibleValidator (getPreviousEpoch y) u = .ok true := by
  obtain ⟨u', atU, life⟩ := first.1.validators _ _ start
  obtain ⟨w', atW, later⟩ := second.1.validators _ _ mid
  rw [mid, Option.some.injEq] at atU
  rw [last, Option.some.injEq] at atW
  subst u' w'
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  have xy : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch y).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right first.2
  have yz : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch z).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right second.2
  have starts := UInt64.le_iff_toNat_le.mp early
  rw [getPreviousEpoch_toNat] at starts
  have prev := getPreviousEpoch_toNat y
  have fixed := life.activationEpoch (by
    intro same
    rw [same, show FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 from rfl] at starts
    have := (getCurrentEpoch x).toNat_lt
    omega)
  have exit : w.exitEpoch ≤ u.exitEpoch := by
    by_cases set : u.exitEpoch = FAR_FUTURE_EPOCH
    · rw [set]; exact le_farFuture _
    · exact UInt64.le_of_eq (later.exitEpoch set)
  have live : isActiveValidator u (getPreviousEpoch y) = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, fixed]
    rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le active.2 exit)
    constructor <;> omega
  rw [isEligibleValidator_getPreviousEpoch, live, Bool.true_or]

/-- A switch to compounding cannot lower the cap. -/
private theorem maxEffectiveBalanceAtFork_le_of_quietSteps {x y : BeaconState preset fork}
    {u w : Validator}
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Electra, the activation balance is at most the compounding cap.
    (order : .pectra ≤ fork → preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Only steps that credit nothing to the validator lead from the first state to the last.
    (quiet : Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) x y)
    -- At the first state the registry holds it with its key.
    (start : x.validators.data[i.toNat]? = some u) (key : u.pubkey = v.pubkey)
    -- At the first state it has a balance.
    (held : i.toNat < x.balances.data.size)
    -- The registry holds it at the last state.
    (last : y.validators.data[i.toNat]? = some w) :
    -- Its cap at the end is at least its cap at the start.
    maxEffectiveBalanceAtFork preset fork u ≤ maxEffectiveBalanceAtFork preset fork w := by
  by_cases electra : .pectra ≤ fork
  · obtain ⟨w', found, -, same⟩ :=
      quietSteps_switch apart electra (by simp) quiet start key held u start
    rw [last, Option.some.injEq] at found
    subst w'
    rcases same with kept | ⟨plain, -⟩
    · rw [maxEffectiveBalanceAtFork_of_compounding kept]
      exact UInt64.le_refl _
    · simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance, electra, plain,
        Bool.false_eq_true, ↓reduceIte]
      split
      · exact order electra
      · exact UInt64.le_refl _
  · simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte]
    exact UInt64.le_refl _

/-- One increment covers rounding when the update changes the effective balance. -/
private theorem balance_le_min_add_gap_of_update {b z next e updated old new : Gwei}
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (room : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ gap)
    (near : b.toNat ≤ (min e old).toNat + gap)
    (update : updatedEffectiveBalance preset old z e = .ok updated)
    (debit : z ≤ b) (down : next ≤ z) (capLe : old ≤ new) :
    next.toNat ≤ (min updated new).toNat + gap := by
  rw [UInt64.toNat_min] at near ⊢
  rw [UInt64.le_iff_toNat_le] at debit down capLe
  rcases updatedEffectiveBalance_cases update with same | changed
  · rw [same]; omega
  · rw [changed, UInt64.toNat_min, toNat_rounded (preset := preset)]
    have := Nat.mod_lt z.toNat inc
    omega

-- In the model of Pavloff et al., the stake is `s0 * exp(-t^2 / 2^25)` after `t` epochs.
--
-- That model is continuous and ignores rounding and the hysteresis of effective balances.
--
-- The Bellatrix beacon chain specification sets `q` to `2^24`, §Presets, Rewards and penalties.
--
-- So from Bellatrix on mainnet, at `t = n` the factor here is at most theirs, whatever the bias.
/-- From Altair, a leak shrinks the active offline stake by a factor, up to an allowance. -/
theorem stake_le_exp_of_leakRun
    -- The run stays at one fork from Altair on.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Electra, the activation balance is at most the compounding cap.
    (order : .pectra ≤ fork → preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The score bias is positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The penalty quotient is positive.
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The increment is positive.
    (incrementPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The allowance for the initial excess covers one increment of rounding.
    (incrementLeGap : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ gap)
    -- Each visited state is at the last slot of an epoch.
    (ends : ∀ t < n, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- Advancing one slot from it succeeds, which runs the epoch transition.
    (slots : ∀ t < n, advanceSlot config checks (states t) = .ok (slotted t))
    -- From Gloas, the registry meets its limit at the end.
    (limit : .glamsterdam ≤ fork → (states n).RegistryWithinLimit)
    -- Each epoch transition starts in a leak.
    (leak : ∀ t < n, isInInactivityLeak (states t) = .ok true)
    -- No epoch transition raises the finalized epoch.
    (stalled : ∀ t < n,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch)
    -- The offline validators to bound.
    (offline : Finset ValidatorIndex)
    -- At the start, each one is in the registry with a balance.
    (offlineRun : ∀ i ∈ offline, ∃ v b,
      (states 0).validators.data[i.toNat]? = some v ∧ (states 0).balances.data[i.toNat]? = some b ∧
      -- It was activated by the previous epoch of the start.
      v.activationEpoch ≤ getPreviousEpoch (states 0) ∧
      -- Its balance is at most its capped effective balance plus the gap.
      b.toNat ≤ (min v.effectiveBalance (maxEffectiveBalanceAtFork preset fork v)).toNat + gap ∧
      ∀ t < n,
        -- Between epoch transitions, only steps that credit nothing to it run.
        Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) (slotted t)
          (states (t + 1)) ∧
        -- Its previous flags lack the timely target.
        (∀ flags, ((states t).previousEpochParticipation altair).data[i.toNat]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) ∧
        -- From Electra, no pending deposit carries its key.
        (∀ electra : .pectra ≤ fork, ∀ d ∈ ((states t).pendingDeposits electra).data,
          d.pubkey ≠ v.pubkey) ∧
        -- From Electra, no pending consolidation targets it.
        (∀ electra : .pectra ≤ fork, ∀ c ∈ ((states t).pendingConsolidations electra).data,
          c.targetIndex ≠ i)) :
    -- Count only the offline validators active in the last state.
    let active := (getActiveValidatorIndices (states n) (getCurrentEpoch (states n))).toFinset
    -- The penalty quotient of the fork, cast to a real number.
    let q : ℝ := (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
    -- Their stake at the end is at most their stake at the start times the factor.
    (Models.stake (fun i => balanceAt (states n) i.toNat) (offline ∩ active) : ℝ) ≤
      (Models.stake (fun i => balanceAt (states 0) i.toNat) (offline ∩ active) : ℝ) *
        Real.exp (-((n : ℝ) * (n + 1)) / (2 * q)) +
      -- Each adds the gap and the downward band once, and one Gwei for each penalty division.
      ((offline ∩ active).card : ℝ) * ((gap + preset.downwardBand + n : Nat) : ℝ) := by
  have within : (states n).RegistryWithinLimit := if later : .glamsterdam ≤ fork then limit later
    else BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le later) _
  let active := (getActiveValidatorIndices (states n) (getCurrentEpoch (states n))).toFinset
  let q := (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
  let factor := fun t : Nat => Real.exp (-((t : ℝ) * (t + 1)) / (2 * q))
  let error := fun t : Nat => gap + preset.downwardBand + t
  have single : ∀ i ∈ offline ∩ active, (balanceAt (states n) i.toNat : ℝ) ≤
      balanceAt (states 0) i.toNat * factor n + error n := by
    intro i member
    obtain ⟨off, live⟩ := Finset.mem_inter.mp member
    obtain ⟨w, last, stillActive⟩ := (mem_getActiveValidatorIndices within).mp
      (List.mem_toFinset.mp live)
    obtain ⟨v, b, start, held, activated, near, steps⟩ := offlineRun i off
    have chain := fun {l r : Nat} (le : l ≤ r) (bound : r ≤ n) =>
      registryLifecycle_of_leakRun slots (i := i) (v := v) (fun t h => (steps t h).1) le bound
    have track : ∀ t ≤ n, ∃ u bal,
        (states t).validators.data[i.toNat]? = some u ∧ u.pubkey = v.pubkey ∧
        (states t).balances.data[i.toNat]? = some bal ∧
        bal.toNat ≤ (min u.effectiveBalance (maxEffectiveBalanceAtFork preset fork u)).toNat + gap ∧
        (∀ score, ((states t).inactivityScores altair).data[i.toNat]? = some score →
          config.INACTIVITY_SCORE_BIAS.toNat * t ≤ score.toNat) ∧
        (bal.toNat : ℝ) ≤ v.effectiveBalance.toNat * factor t + (gap + t : Nat) ∧
        (u.effectiveBalance.toNat : ℝ) ≤ v.effectiveBalance.toNat * factor t + error t := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [factor, error, Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero,
          mul_one, Nat.add_zero]
        have nearMin := near
        rw [UInt64.toNat_min] at nearMin
        exact ⟨v, b, start, rfl, held, near, fun _ _ => Nat.zero_le _,
          by exact_mod_cast (show b.toNat ≤ v.effectiveBalance.toNat + gap by omega),
          by exact_mod_cast Nat.le_add_right _ _⟩
      | succ t ih =>
        intro bound
        obtain ⟨u, bal, found, key, atBal, close, scores, prev, -⟩ := ih (by omega)
        obtain ⟨quiet, miss, unnamed, untargeted⟩ := steps t bound
        have suffixLife := chain (l := t) (r := n) (by omega) le_rfl
        have eligibleNow := isEligibleValidator_of_active_later activated start found last
          stillActive (chain (Nat.zero_le t) (by omega)) suffixLife
        have fits : (states t).RegistryWithinLimit := suffixLife.1.size_le.trans within
        obtain ⟨before, settled, effective, now, read, atSettled, debit, updated, atNow, eff,
          nowKey, creds, guard⟩ := leakEpoch_advanceSlot altair (slots t bound) (ends t bound)
            fits (leak t bound) (stalled t bound) found (key ▸ unnamed)
            (fun electra c mem eq => untargeted electra c mem (UInt64.toNat_inj.mp eq))
        rw [atBal, Option.some.injEq] at read
        subst before
        obtain ⟨score, after, atScore, atAfter, rise, paid⟩ := guard eligibleNow miss
        have grows : config.INACTIVITY_SCORE_BIAS.toNat * (t + 1) ≤ after.toNat := by
          rw [rise, Nat.mul_succ]
          exact Nat.add_le_add_right (scores score atScore) _
        have heldNow := (Array.getElem?_eq_some_iff.mp atSettled).1
        obtain ⟨later, atLater, laterKey, laterEff, heldLater, lowered, kept⟩ :=
          quietSteps_kept apart quiet atNow (nowKey.trans key) heldNow
        have capLe := maxEffectiveBalanceAtFork_le_of_quietSteps (i := i) (v := v) apart order
          quiet atNow (nowKey.trans key) heldNow atLater
        rw [maxEffectiveBalanceAtFork_of_credentials creds] at capLe
        obtain ⟨next, atNext⟩ : ∃ next, (states (t + 1)).balances.data[i.toNat]? = some next :=
          ⟨_, Array.getElem?_eq_getElem heldLater⟩
        obtain ⟨z, atZ, low⟩ := lowered next atNext
        rw [atSettled, Option.some.injEq] at atZ
        subst z
        have bLe : bal.toNat ≤ u.effectiveBalance.toNat + gap := by
          rw [UInt64.toNat_min] at close
          omega
        have loss : (settled.toNat : ℝ) ≤ v.effectiveBalance.toNat * factor (t + 1) +
            (gap + (t + 1) : Nat) := by
          simp only [factor, Nat.cast_add, Nat.cast_one]
          simpa only [Nat.cast_add, Nat.cast_one] using
            balance_le_exp_of_penalty (start := v.effectiveBalance.toNat) biasPos quotientPos
              grows paid bLe prev
        refine ⟨later, next, atLater, laterKey, atNext, ?_, ?_, ?_, ?_⟩
        · rw [laterEff, eff]
          exact balance_le_min_add_gap_of_update incrementPos incrementLeGap close updated debit low
            capLe
        · intro score readScore
          rw [kept altair, atAfter, Option.some.injEq] at readScore
          exact readScore ▸ grows
        · exact le_trans (Nat.cast_le.mpr (UInt64.le_iff_toNat_le.mp low)) loss
        · rw [laterEff, eff]
          -- The update reads the settled balance before the quiet steps can lower it.
          have upper := updatedEffectiveBalance_le_add updated
          have band : (effective.toNat : ℝ) ≤ settled.toNat + (preset.downwardBand : ℝ) := by
            exact_mod_cast upper
          unfold error
          simp only [Nat.cast_add] at loss ⊢
          linarith only [band, loss]
    obtain ⟨u, _, found, -, -, -, -, -, low⟩ := track n le_rfl
    simp only [balanceAt, found, start, Option.map_some, Option.getD_some]
    exact low
  have sum := Finset.sum_le_sum single
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at sum
  simp only [Models.stake, Nat.cast_sum]
  exact sum

end EthLib.Consensus
