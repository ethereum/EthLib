module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun
public import Mathlib.Analysis.Complex.Exponential
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: exponential decay of offline active stake in an inactivity leak

Each leak epoch charges an absent validator a penalty from its growing score and effective balance.

Over any positive number of leak epochs, the active stake of an offline set falls exponentially.

The additive allowance covers the initial gap, the downward band and one Gwei per epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- One penalty step contracts the balance above the gap, up to one Gwei of rounding. -/
private theorem contract {b e z score bias q t gap start : Nat}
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
  {s a : Nat → BeaconState preset fork} {n gap : Nat} {i : ValidatorIndex} {v : Validator}

/-- Compare the registry and time at any two epoch boundaries. -/
private theorem between
    (slots : ∀ t < n, advanceSlot config checks (s t) = .ok (a t))
    (quiet : ∀ t < n,
      Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) (a t) (s (t + 1)))
    {l r : Nat} (le : l ≤ r) (bound : r ≤ n) :
    RegistryLifecycle (s l) (s r) ∧ (s l).slot.toNat ≤ (s r).slot.toNat := by
  induction le with
  | refl => exact ⟨.refl _, le_rfl⟩
  | @step k _ ih =>
    obtain ⟨life, time⟩ := ih (by omega)
    have one := slots k bound
    have rest : ∀ x, Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) (a k) x →
        RegistryLifecycle (a k) x ∧ (a k).slot.toNat ≤ x.slot.toNat := by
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

/-- Activity at the end rules out an earlier exit, so the score update includes this index. -/
private theorem eligible {u w : Validator} {x y z : BeaconState preset fork}
    (early : v.activationEpoch ≤ getPreviousEpoch x)
    (start : x.validators.data[i.toNat]? = some v) (mid : y.validators.data[i.toNat]? = some u)
    (last : z.validators.data[i.toNat]? = some w) (active : isActiveValidator w (getCurrentEpoch z))
    (first : RegistryLifecycle x y ∧ x.slot.toNat ≤ y.slot.toNat)
    (second : RegistryLifecycle y z ∧ y.slot.toNat ≤ z.slot.toNat) :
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
private theorem cap {x y : BeaconState preset fork} {u w : Validator}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (order : .pectra ≤ fork → preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (quiet : Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) x y)
    (start : x.validators.data[i.toNat]? = some u) (key : u.pubkey = v.pubkey)
    (held : i.toNat < x.balances.data.size) (last : y.validators.data[i.toNat]? = some w) :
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
private theorem gapKept {b z next e updated old new : Gwei}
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

/-- The active stake of an offline set in an inactivity leak has an exponential upper bound.

The exponent charges the growing score against the changing effective balance. -/
theorem stake_le_exp_of_leakRun
    -- The run stays at one fork from Altair on.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A switch to compounding may raise the cap.
    (order : .pectra ≤ fork → preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- An eligible validator that misses the target gains the bias in a leak.
    (bias : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The penalty divides by a positive quotient.
    (quotient : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- At least one epoch must update the effective balances.
    (positive : 0 < n)
    -- The increment for rounding must be positive.
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The bound on the initial excess covers one increment of rounding.
    (room : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ gap)
    -- Each step starts at the last slot of an epoch.
    (ends : ∀ t < n, ((s t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- The slot runs the epoch transition.
    (slots : ∀ t < n, advanceSlot config checks (s t) = .ok (a t))
    -- From Gloas the registry must meet its limit at the end.
    (limit : .glamsterdam ≤ fork → (s n).RegistryWithinLimit)
    -- Each epoch starts its transition in a leak.
    (leak : ∀ t < n, isInInactivityLeak (s t) = .ok true)
    -- Finality does not advance at any transition.
    (stalled : ∀ t < n, (a t).finalizedCheckpoint.epoch ≤ (s t).finalizedCheckpoint.epoch)
    -- The offline validators to bound.
    (offline : Finset ValidatorIndex)
    -- Each index was activated by the first previous epoch and starts within the given gap.
    (absent : ∀ i ∈ offline, ∃ v b,
      (s 0).validators.data[i.toNat]? = some v ∧ (s 0).balances.data[i.toNat]? = some b ∧
      v.activationEpoch ≤ getPreviousEpoch (s 0) ∧
      b.toNat ≤ (min v.effectiveBalance (maxEffectiveBalanceAtFork preset fork v)).toNat + gap ∧
      -- Each stretch is quiet for this index, and its previous flags lack the timely target.
      ∀ t < n,
        Relation.ReflTransGen (QuietStep config checks i.toNat v.pubkey) (a t) (s (t + 1)) ∧
        (∀ flags, ((s t).previousEpochParticipation altair).data[i.toNat]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) ∧
        (∀ electra : .pectra ≤ fork, ∀ d ∈ ((s t).pendingDeposits electra).data,
          d.pubkey ≠ v.pubkey) ∧
        (∀ electra : .pectra ≤ fork, ∀ c ∈ ((s t).pendingConsolidations electra).data,
          c.targetIndex ≠ i)) :
    -- Count only the offline validators active in the last state.
    let active := (getActiveValidatorIndices (s n) (getCurrentEpoch (s n))).toFinset
    -- The penalty quotient of the fork, cast to a real number.
    let q : ℝ := (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
    -- Active offline stake decays exponentially in the number of leak epochs.
    (Models.stake (fun i => balanceAt (s n) i.toNat) (offline ∩ active) : ℝ) ≤
      (Models.stake (fun i => balanceAt (s 0) i.toNat) offline : ℝ) *
        Real.exp (-((n : ℝ) * (n + 1)) / (2 * q)) +
      -- Allow the gap and downward band once, and one Gwei for each penalty division.
      (offline.card : ℝ) * ((gap + preset.downwardBand + n : Nat) : ℝ) := by
  have within : (s n).RegistryWithinLimit := if later : .glamsterdam ≤ fork then limit later
    else BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le later) _
  let active := (getActiveValidatorIndices (s n) (getCurrentEpoch (s n))).toFinset
  let q := (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat
  let factor := fun t : Nat => Real.exp (-((t : ℝ) * (t + 1)) / (2 * q))
  let error := fun t : Nat => gap + preset.downwardBand + t
  have single : ∀ i ∈ offline ∩ active, (balanceAt (s n) i.toNat : ℝ) ≤
      balanceAt (s 0) i.toNat * factor n + error n := by
    intro i member
    obtain ⟨off, live⟩ := Finset.mem_inter.mp member
    obtain ⟨w, last, stillActive⟩ := (mem_getActiveValidatorIndices within).mp
      (List.mem_toFinset.mp live)
    obtain ⟨v, b, start, held, activated, near, steps⟩ := absent i off
    have chain := fun {l r : Nat} (le : l ≤ r) (bound : r ≤ n) =>
      between slots (i := i) (v := v) (fun t h => (steps t h).1) le bound
    have track : ∀ t ≤ n, ∃ u bal,
        (s t).validators.data[i.toNat]? = some u ∧ u.pubkey = v.pubkey ∧
        (s t).balances.data[i.toNat]? = some bal ∧
        bal.toNat ≤ (min u.effectiveBalance (maxEffectiveBalanceAtFork preset fork u)).toNat + gap ∧
        (∀ score, ((s t).inactivityScores altair).data[i.toNat]? = some score →
          config.INACTIVITY_SCORE_BIAS.toNat * t ≤ score.toNat) ∧
        (bal.toNat : ℝ) ≤ v.effectiveBalance.toNat * factor t + (gap + t : Nat) ∧
        (0 < t → (u.effectiveBalance.toNat : ℝ) ≤
          v.effectiveBalance.toNat * factor t + error t) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨v, b, start, rfl, held, near, fun _ _ => Nat.zero_le _, ?_,
          fun h => (Nat.lt_irrefl 0 h).elim⟩
        simp only [factor, Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one,
          Nat.add_zero]
        rw [UInt64.toNat_min] at near
        exact_mod_cast (show b.toNat ≤ v.effectiveBalance.toNat + gap by omega)
      | succ t ih =>
        intro bound
        obtain ⟨u, bal, found, key, atBal, close, scores, prev, -⟩ := ih (by omega)
        obtain ⟨quiet, miss, unnamed, untargeted⟩ := steps t bound
        have suffixLife := chain (l := t) (r := n) (by omega) le_rfl
        have eligibleNow := eligible activated start found last stillActive
          (chain (Nat.zero_le t) (by omega)) suffixLife
        have fits : (s t).RegistryWithinLimit := suffixLife.1.size_le.trans within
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
        have capLe := cap (i := i) (v := v) apart order quiet atNow (nowKey.trans key)
          heldNow atLater
        rw [maxEffectiveBalanceAtFork_of_credentials creds] at capLe
        obtain ⟨next, atNext⟩ : ∃ next, (s (t + 1)).balances.data[i.toNat]? = some next :=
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
            contract (start := v.effectiveBalance.toNat) bias quotient grows paid bLe prev
        refine ⟨later, next, atLater, laterKey, atNext, ?_, ?_, ?_, ?_⟩
        · rw [laterEff, eff]
          exact gapKept inc room close updated debit low capLe
        · intro score readScore
          rw [kept altair, atAfter, Option.some.injEq] at readScore
          exact readScore ▸ grows
        · exact le_trans (Nat.cast_le.mpr (UInt64.le_iff_toNat_le.mp low)) loss
        · intro _
          rw [laterEff, eff]
          -- The update reads the settled balance before the quiet steps can lower it.
          have upper := updatedEffectiveBalance_le_add updated
          have h : (effective.toNat : ℝ) ≤ settled.toNat + (preset.downwardBand : ℝ) := by
            exact_mod_cast upper
          unfold error
          simp only [Nat.cast_add] at loss ⊢
          linarith only [h, loss]
    obtain ⟨u, _, found, -, -, -, -, -, low⟩ := track n le_rfl
    simp only [balanceAt, found, start, Option.map_some, Option.getD_some]
    exact low positive
  have sum := Finset.sum_le_sum single
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at sum
  have sub : offline ∩ active ⊆ offline := Finset.inter_subset_left
  simp only [Models.stake, Nat.cast_sum]
  refine sum.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
      (Nat.cast_nonneg _)

end EthLib.Consensus
