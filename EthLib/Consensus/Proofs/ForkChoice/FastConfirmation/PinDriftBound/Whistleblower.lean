module

import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import Mathlib.Data.Nat.ModEq
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import Mathlib.Algebra.Order.Floor.Div
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.HeaderSupplies

/-! The pin reserve: whistleblower envelopes, rows and flow funding bounds. -/

@[expose] public section

namespace EthLib.Consensus.Models.Network
namespace PinDrift

open Base Uint64 Models DirectSafety
open DirectSafety.Apriori.Internal (recordBalance_single)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

section Terms
variable {g : ForkedBeaconState preset} {split fin pulled anc counted : BeaconState preset fork}
  {V : Finset ValidatorIndex}

namespace Internal

/-- The whistleblower credits of a set of keys over a run fit the limits of its slashing events. -/
private theorem whistC_sum_le_limits {g m y : ForkedBeaconState preset}
    (shared : Run config checks g m) (genesis : Genesis config checks g)
    (tail : Run config checks m y) (high : ℕ)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (S : Finset ValidatorIndex) :
    ∑ v ∈ S, Internal.whistC tail high v.toNat ≤
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
  obtain ⟨found, foundOk, bounded⟩ := Run.balanceEvents_bounded_any_fork shared tail genesis high
  rw [replayed] at foundOk
  cases foundOk
  simpa [Internal.whistC] using Internal.creditScan_sum_le S UInt64.toNat (fun s => decide (s =
    .slashings))
    (fun _ => false) high (fun e => e.creditLimit) tail replayed fun e member _ =>
      Internal.sum_keyCredit_le_creditLimit S e (bounded e member).1

/-- The positions of the keys slashed on C's branch after the split.

They are unslashed at the split and slashed at C. -/
def slashedOnC (split counted : BeaconState preset fork) : Finset ℕ :=
  (Finset.range counted.validators.data.size).filter fun i =>
    (split.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (counted.validators.data[i]?.map (·.slashed)).getD false = true

/-- The bound on the effective balance of a key of R's registry that R's call reads. -/
def whistleEnv (t : PinTerms preset) (pulled anc fin : BeaconState preset fork) (i : ℕ) :
    ℕ :=
  -- If R's branch slashes the key, the bound is its balance, rise and dropped increments.
  --
  -- It is also at least the key's effective balance at the finalized state.
  --
  -- A prefix state of the finalized epoch can reach that balance.
  --
  -- R's branch budget supplies that bound and those increments to cover the slashing penalty.
  if t.slashedRB i = true then
    max (balanceAt pulled i + t.rise i + t.slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (balanceAt fin i)
  -- For slashable exits, start with the balance at R.
  --
  -- Add the key's rise to it.
  --
  -- Take the larger of that sum and the finalized balance.
  --
  -- The finalized side includes the rounded bound for early exits.
  --
  -- From Electra, this charge omits the general effective-balance ceiling, which can be higher.
  else if PinTerms.exitedSlashable anc pulled i = true then
    -- Before Electra, a block deposit can top up an exited key on C's branch, up to its cap.
    max (max (balanceAt pulled i + t.rise i) (max (t.bF i) (balanceAt fin i)))
      (PinTerms.exitedCap anc pulled i)
  -- Charged late or pending keys use the same bound without the cap.
  --
  -- They omit the general effective-balance ceiling, which can be higher.
  else if t.tight = false ∧ (t.lateB i = true ∨ t.pendingRB i = true) then
    max (balanceAt pulled i + t.rise i) (max (t.bF i) (balanceAt fin i))
  -- The remaining keys use that ceiling if it is higher.
  else max (max (t.ebUp i) (balanceAt pulled i + t.rise i)) (t.bF i)

/-- The reward budget's stake bound plus any slack covers the finalized effective balance.

The slashed, exiting, late and pending cases include the finalized effective balance directly.

The other cases include it through the general effective-balance ceiling. -/
private theorem short_end (i : ℕ)
    {X : ℕ} (hfin : X ≤ balanceAt fin i) (slack : ℕ) :
    X ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i + slack := by
  have up : balanceAt fin i ≤ (pinTerms config pulled anc fin).ebUp i :=
    Internal.effective_fin_le_ebUp i
  unfold Internal.whistleEnv
  split_ifs <;> omega

/-- The reward stake bound applies on C's run within the epoch of the starting state `c`. -/
theorem short_in_fin
    -- The finalized state is the case `c = fin`.
    {c : BeaconState preset fork}
    -- A run leads from `c` to the split state.
    (fromC : Run config checks ⟨fork, c⟩ ⟨fork, split⟩)
    -- C's run leads from the split state to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- Take a step from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step lies on C's run.
    (member : tailC.Contains step)
    -- The key `i` is in the registry at `c`.
    (i : ℕ) (inside : i < c.validators.data.size)
    -- Assume the effective balance at `c` is within the finalized bound, for any slack `slack`.
    (left : effectiveAt (⟨fork, c⟩ : ForkedBeaconState preset) i ≤ balanceAt fin i) (slack : ℕ)
    -- The run from `c` to the step stays in one epoch.
    (sameEpoch : (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch c).toNat) :
    -- Before the step, the key's effective balance stays within that bound plus the slack.
    effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i + slack
      := by
  obtain ⟨pre, post, -⟩ := tailC.contains_split step member
  have forward : (getCurrentEpoch c).toNat ≤ (getCurrentEpoch a.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (fromC.append pre).chainSteps)
  have same : getCurrentEpoch a.state = getCurrentEpoch c :=
    UInt64.toNat_inj.mp (by omega)
  -- So a key of the registry at `c` keeps its effective balance there.
  have kept := (fromC.append pre).effectiveKept_of_same_epoch same i inside
  exact short_end i (by rw [kept]; exact left) slack

/-- The credits that raise the effective balance of a key of R's registry on C's branch. -/
def whistleSlackBase (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {x' y' : ForkedBeaconState preset}
    (rrun : Run config checks x' y') (highC high : ℕ)
    (eventsC eventsF events : List (BalanceEvent preset)) (fin : BeaconState preset fork)
    (i : ℕ) : ℕ :=
  -- The credits are taken at eleven tenths, rounded up.
  --
  -- The credits hold the key's own whistleblower credits.
  --
  -- The seat debits are those of the two runs that R shares with C.
  (11 * (Internal.propN tail highC i + Internal.depPreAt tail highC eventsC i +
    Internal.whistC tail highC i + Internal.syncCr eventsC i +
    Internal.consAmt eventsC i + Internal.syncD eventsF i + Internal.syncD events i) + 9) / 10 +
      -- The bands of credits and seat debits come on top.
      Internal.bandC tail highC i +
    Internal.bandX fin highC i + Internal.bandR (eventsF ++ events) i +
    -- Its unit of gain and the leak that its sync debits induce on R's run come on top, unscaled.
    Internal.unitK t tail highC eventsC events eventsF i + Internal.inducedR t rrun i +
  -- A key that exited before the finalized state also holds its credits on the shared segment.
  --
  -- A sync credit there has the band of its rounding.
  if t.exitBeforeFin i = true then
    (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX fin
      high i +
      (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0)
  else 0

/-- The reward allowance adds gain units to the credit slack when R slashes the key.

They are one unit for each increment that R's slashing penalty can tip in the joint floor. -/
def whistleSlack (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {x' y' : ForkedBeaconState preset}
    (rrun : Run config checks x' y') (highC high : ℕ)
    (eventsC eventsF events : List (BalanceEvent preset)) (fin : BeaconState preset fork)
    (i : ℕ) : ℕ :=
  Internal.whistleSlackBase t tail rrun highC high eventsC eventsF events fin i +
    (if 0 < Internal.slashW t i then t.slashUnits * t.unitGain else 0)

/-- What a created key's charge adds to the effective balance of the key at an earlier exit.

It is the band, the gains at the largest rate and the key's credits on C's branch. -/
private def whistleExtra (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : ℕ) (eventsC : List (BalanceEvent preset)) (i : ℕ) :
    ℕ :=
  preset.upwardBand + t.depth * t.gainRateMax +
    (Internal.credC tail high i + Internal.whistC tail high i + Internal.syncCr eventsC i)

/-- The bound on the effective balance at its slashing of a key of the split's registry.

The slashing starts the key's exit, or finds the exit that an earlier charge started. -/
private def whistleRead (t : PinTerms preset) (pulled anc counted : BeaconState preset fork)
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {x' y' : ForkedBeaconState preset} (rrun : Run config checks x' y')
    {x'' y'' : ForkedBeaconState preset} (pre : Run config checks x'' y'') (highC high : ℕ)
    (eventsC eventsF events eventsP : List (BalanceEvent preset)) (fin : BeaconState preset fork)
    (i : ℕ) : ℕ :=
  -- A key that is not active at C may have a departure charge on C's branch.
  --
  -- It is then also read at its charge.
  if ¬ isActiveAt counted (getCurrentEpoch counted) i = true ∧
      (tail.departureCharges.any fun c => c.index == i) = true then
    min (Internal.whistleEnv t pulled anc fin i +
        Internal.whistleSlack t tail rrun highC high eventsC eventsF events fin i)
      -- That reading is the charge, the key's rise after it, and the slack.
      --
      -- A charge in the split's own epoch reads the balance before the credits of `pre`.
      --
      -- So the key's proposer, whistleblower and sync credits over `pre` are read too.
      (Internal.chargeAmt tail i + Internal.riseQ tail highC i + (Internal.propN pre highC i +
        Internal.whistC pre highC i +
        Internal.syncCr eventsP i) + Internal.whistleSlack t tail rrun highC high eventsC eventsF
          events fin i)
  else
    Internal.whistleEnv t pulled anc fin i + Internal.whistleSlack t tail rrun highC high eventsC
      eventsF events fin i

/-- The bound on the effective balance at its slashing of a key created after the split.

The key is active at C.

At a high gain rate it is the largest cap of the fork.

Otherwise it is the key's credits, their gains over the window, and a band. -/
private def createdCeil (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : ℕ) (eventsC : List (BalanceEvent preset)) (i : ℕ) :
    ℕ :=
  let credits := Internal.credC tail high i + Internal.whistC tail high i + Internal.syncCr eventsC
    i
  let rate := t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
  if t.gainHigh = true then drawCap preset y.fork
  else
    credits + t.depth * (11 * credits / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * rate /
      WEIGHT_DENOMINATOR.toNat) + t.depth * (rate / WEIGHT_DENOMINATOR.toNat + 2) +
        preset.downwardBand

/-- A created key's credits and base stake gain at most the gain of its flows and a unit. -/
private theorem created_gain_arith (I WD F P D e0 S Cr Z β : ℕ)
    -- The rate is low: eleven times `D * P * F` is less than `WD * I`.
    (key : 11 * D * (P * F) < WD * I)
    -- The effective balance `e0` is at most the balance `S` plus the band `β`.
    (start : e0 ≤ S + β)
    -- The key's base stake is credits, so with the credits `Cr` it sits in the flows `Z`.
    (flows : Cr + S ≤ Z)
    -- Eleven times the sum of the band `β` and the depth `D` is less than ten increments.
    (small : 11 * (β + D) < 10 * I) :
    -- With `q = e0 / I * P * F / WD`, `Cr`, `S - e0`, `D * q` and `D` compound at 11/10.
    D * (11 * (Cr + (S - e0) + D * (e0 / I * P * F / WD) + D) / (10 * I) * P * F / WD) +
        -- The base gain `D * q` and `D` are added once more.
        (D * (e0 / I * P * F / WD) + D) ≤
      -- The floors then lose one increment against the floor of the flows, which the unit pays.
      D * (11 * Z / (10 * I) * P * F / WD) + D * (P * F / WD + 2) := by
  have hWD : 0 < WD := Nat.pos_of_ne_zero fun zero => by
    rw [zero] at key
    omega
  simp only [Nat.mul_assoc]
  obtain ⟨a, ha⟩ : ∃ a, a = P * F := ⟨_, rfl⟩
  rw [← ha] at key ⊢
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = e0 / I := ⟨_, rfl⟩
  rw [← hN2]
  obtain ⟨q, hq⟩ : ∃ q, q = N2 * a / WD := ⟨_, rfl⟩
  rw [← hq]
  -- A key whose rate is low has `11 * D * q ≤ e0`, so its base gain is at most an eleventh of it.
  have baseGain : 11 * (D * q) ≤ e0 := by
    have floor : q * WD ≤ N2 * a := by rw [hq]; exact Nat.div_mul_le_self _ _
    have step : 11 * D * q * WD ≤ WD * I * N2 := by
      calc 11 * D * q * WD = 11 * D * (q * WD) := by ring
        _ ≤ 11 * D * (N2 * a) := Nat.mul_le_mul_left _ floor
        _ = N2 * (11 * D * a) := by ring
        _ ≤ N2 * (WD * I) := Nat.mul_le_mul_left _ key.le
        _ = WD * I * N2 := by ring
    have cancel : 11 * D * q ≤ I * N2 := by
      refine Nat.le_of_mul_le_mul_right (c := WD) ?_ hWD
      calc 11 * D * q * WD ≤ WD * I * N2 := step
        _ = I * N2 * WD := by ring
    have rounded : I * N2 ≤ e0 := by rw [hN2]; exact Nat.mul_div_le _ _
    calc 11 * (D * q) = 11 * D * q := by ring
      _ ≤ e0 := Nat.le_trans cancel rounded
  obtain ⟨X, hX⟩ : ∃ X, X = Cr + (S - e0) + D * q + D := ⟨_, rfl⟩
  rw [← hX]
  have total : 11 * X + 10 * e0 ≤ 11 * Z + 11 * (β + D) := by omega
  -- the floors of the stake and of the credits add to one floor
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = 11 * X / (10 * I) := ⟨_, rfl⟩
  obtain ⟨N3, hN3⟩ : ∃ N3, N3 = 11 * Z / (10 * I) := ⟨_, rfl⟩
  rw [← hN1, ← hN3]
  have joint : N1 + N2 ≤ N3 + 1 := by
    have n2 : N2 = 10 * e0 / (10 * I) := by
      rw [hN2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 10)]
    have add := Nat.div_add_div_le_add_div (x := 11 * X) (y := 10 * e0) (z := 10 * I)
    have mono := Nat.div_le_div_right (c := 10 * I) total
    have more := Nat.add_div_le_div_add_div_add_one (11 * Z) (11 * (β + D)) (10 * I)
    have none : 11 * (β + D) / (10 * I) = 0 := Nat.div_eq_of_lt small
    omega
  have gains : N1 * a / WD + N2 * a / WD ≤ N3 * a / WD + a / WD + 1 := by
    have add := Nat.div_add_div_le_add_div (x := N1 * a) (y := N2 * a) (z := WD)
    have mono : (N1 + N2) * a / WD ≤ (N3 + 1) * a / WD :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ joint)
    have more := Nat.add_div_le_div_add_div_add_one (N3 * a) a WD
    rw [Nat.add_mul] at mono
    rw [Nat.add_mul, Nat.one_mul] at mono
    omega
  have scaled := Nat.mul_le_mul_left D gains
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at scaled
  rw [← hq] at scaled
  rw [Nat.mul_add D (a / WD) 2]
  omega

/-- The deposits and consolidations that a run credits to a key are among its non-reward credits. -/
private theorem scan_deposits_consolidations_le (v high : ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v high run) +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .consolidations)) v high run) ≤
        (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v high run) := by
  have named := Internal.creditScan_or (fun _ => false) (fun s => decide (s ≠ .rewards))
    (fun _ => false) (fun _ => false)
    (fun s => decide (s = .deposits ∨ s = .consolidations))
    (fun s => decide (s ≠ .rewards ∧ s ≠ .deposits ∧ s ≠ .consolidations))
    (fun _ => rfl) (fun s => by cases s <;> decide) (fun _ => by simp)
    (fun s => by cases s <;> decide) v high run
  have pair := Internal.creditScan_or (fun _ => false)
    (fun s => decide (s = .deposits ∨ s = .consolidations)) (fun _ => false) (fun _ => false)
    (fun s => decide (s = .deposits)) (fun s => decide (s = .consolidations))
    (fun _ => rfl) (fun s => by cases s <;> decide) (fun _ => by simp)
    (fun s => by cases s <;> decide) v high run
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The effective balance of a key created on C's branch is at most its credits and their gains. -/
theorem created_ceiling
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- At the counted state, key `v` has a set activation epoch, at most the current epoch.
    {v : ValidatorIndex} (activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted)
    -- The key `v` is beyond the registry of the split.
    (absent : split.validators.data.size ≤ v.toNat) (P : ℕ)
    -- The number `P` is the base reward per increment at a quarter of the pulled total balance.
    (hP : P = ((getBaseRewardPerIncrement preset
      (if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          ((getTotalActiveBalance pulled).toOption.getD 0).toNat then
        (getTotalActiveBalance pulled).toOption.getD 0 / 4
      -- Below 18 increments of total balance, it is read at a fifth of an increment instead.
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5)).toOption.getD 0).toNat)
    -- The rate premise of the low regime holds, read at the depth of the call.
    (key : 11 * (min (pinTerms config pulled anc fin).depth
      ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
      (P * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
        WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    -- The flows `Z` of the key are its credits and whistleblower credits on C's run.
    let Z := Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat +
      -- The flows also hold the key's sync credits over the events of C's run.
      Internal.syncCr eventsC v.toNat
    -- The run from the split reaches a state `z`, and it then reaches C.
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks ⟨fork, split⟩ z)
      (post : Run config checks z ⟨fork, counted⟩),
      -- C's run is the run to `z` followed by the run from `z`.
      tailC = pre.append post ∧
      -- The flows are positive.
      0 < Z ∧
      -- At each state of the run to `z`, take the key's validator `w`.
      (∀ p ∈ pre.balancePath, ∀ w : Validator, p.state.validators.data[v.toNat]? = some w →
        -- Assume that its activation epoch is set.
        w.activationEpoch ≠ FAR_FUTURE_EPOCH →
        -- Then that activation epoch is more than one epoch after the current epoch.
        (getCurrentEpoch p.state).toNat + 1 < w.activationEpoch.toNat) ∧
      -- The bound holds at every state of C's run after `z`, and at C.
      ∀ p ∈ post.balancePath, effectiveAt p v.toNat ≤ Z +
        -- The depth's gains on eleven tenths of `Z`, in increments, at the rate `P` are added.
        (min (pinTerms config pulled anc fin).depth
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
          (11 * Z / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * P *
            (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) +
        -- The depth adds gains of one increment at the rate `P`, plus two per epoch of depth.
        (min (pinTerms config pulled anc fin).depth
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
          (P * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat + 2) +
        -- The downward band of hysteresis adds to the bound.
        preset.downwardBand := by
  classical
  intro Z
  obtain ⟨z, pre, post, splitEq, zFork, zCounted, inside, funded, hysteresis, reserve,
    walk, -, ahead⟩ := Internal.created_start h tailC highC endEpochC
      activated absent
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have shared : Run config checks g ⟨fork, split⟩ := toFin.append fromFin
  have flows : Internal.grossScan v.toNat highC tailC +
      (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC tailC) +
        Internal.topUpC tailC highC v.toNat ≤ Z :=
    (Internal.credits_le_sources shared h.genesis tailC
      (.of_lt_pq (h.beforePq)) v.toNat highC replayedC).1
  have alignedMax := (Internal.cap_values_aligned h.aligned).2
  obtain ⟨P', hP', rate⟩ := Internal.key_rate_pre h tailC h.near
  obtain rfl : P = P' := hP.trans hP'.symm
  have inRun : ∀ p ∈ post.balancePath, p ∈ tailC.balancePath := fun p member => by
    obtain ⟨front, last⟩ := Run.balancePath_last pre
    obtain ⟨rest, head⟩ := Run.balancePath_head post
    rw [head] at member
    rw [splitEq, Run.balancePath_append, last, head]
    rcases List.mem_cons.mp member with rfl | - <;> simp [*]
  have backZ : (⟨fork, counted⟩ : ForkedBeaconState preset).fork ≤ z.fork := by
    have := fork_le_of_chainSteps pre.chainSteps
    exact this
  have capCeil : ∀ p ∈ post.balancePath, PinTerms.capAt p v.toNat ≤
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := fun _ _ =>
    Internal.capAt_le_capMax h.caps v.toNat
  have splitZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have near := h.near
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    epoch_le_of_slot_le fin.slot split.slot (Run.slot_le fromFin)
  obtain ⟨D, hD⟩ : ∃ D, D = min (pinTerms config pulled anc fin).depth
    ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) := ⟨_, rfl⟩
  rw [← hD] at key ⊢
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = effectiveAt z v.toNat := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = actualBalanceAt z v.toNat := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr, Cr = Internal.netScan v.toNat highC post +
    (Internal.creditScan (fun _ => false) (fun s => decide (s ≠ .rewards)) v.toNat highC post) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = S - e0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = e0 / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * P *
      (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (11 * (Cr + W + D * q + D) / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :=
    ⟨_, rfl⟩
  have alignedE0 : e0 % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    rw [he0]
    exact ((shared.append pre).invariant h.genesis.invariant).effective_aligned h.aligned v.toNat
  -- C's run stays at one fork from Altair, so the ceiling holds at every fork of the setting.
  have core := Internal.c_ceiling_abstract post h.countedIndexable (h.beforePq)
    (.inr ⟨Nat.le_trans h.altair backZ, backZ⟩)
    v.toNat inside highC P
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat alignedMax
    (Internal.effectiveAt_le_capMax (shared.append pre) h.genesis h.caps v.toNat)
    capCeil
    (fun {p _} _ src => .inr (rate p (inRun p (Run.source_mem_balancePath src))))
    endEpochC D Cr Cr e0 C S W (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum q rfl hq
    alignedE0 hC (by simp only at splitZ ⊢; omega) (by rw [hS]; exact Nat.min_le_left _ _)
    (by omega) (le_of_eq hCr.symm) key (by omega)
  obtain ⟨gc, rfl, -, bound, -⟩ := core
  -- the credits, the base stake and the gains of the key
  have beforeZ : S ≤ Internal.grossScan v.toNat highC pre +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC pre) +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .consolidations)) v.toNat highC
        pre) + Internal.topUpScan pre highC v.toNat := by
    rw [hS]
    omega
  have splitScans := scan_deposits_consolidations_le v.toNat highC pre
  subst splitEq
  rw [Internal.grossScan_append, Internal.creditScan_append (fun _ => false) (fun s => decide (s ≠
    .rewards))
    v.toNat highC pre post] at flows
  obtain ⟨e2, ok2⟩ := post.balanceEvents_ok_any_fork highC
  have netLe := (Internal.credits_le_sources (shared.append pre) h.genesis post
    (.of_lt_pq (h.beforePq)) v.toNat highC ok2).2.1
  -- Before Electra the block deposits before and after `z` both count.
  have topUps : Internal.topUpScan (pre.append post) highC v.toNat =
      Internal.topUpScan pre highC v.toNat + Internal.topUpScan post highC v.toNat := by
    unfold Internal.topUpScan
    rw [Internal.creditScan_append]
  rcases Internal.topUpC_eq_or_pre (pre.append post) highC v.toNat with
    fits | ⟨before, capped⟩
  swap
  · -- the cut is active only before Electra, where the cap bounds the effective balance
    refine ⟨z, pre, post, rfl, ?_, ahead, fun p member => ?_⟩
    · have := Internal.maxEffectiveBalance_pos h
      omega
    obtain ⟨r1, r2, -⟩ := Internal.balancePath_endpoint post
      (Run.nil : Run config checks ⟨fork, counted⟩ ⟨fork, counted⟩) backZ member
    have pFork : p.fork < .pectra := Nat.lt_of_le_of_lt (fork_le_of_chainSteps r2.chainSteps) before
    have := Internal.effective_le_max_pre (shared.append (pre.append r1)) h.genesis h.caps pFork
      v.toNat
    omega
  -- The key's base stake is credits, so one floor of the flows pays its gain.
  have credited : Cr + S ≤ Z := by omega
  -- the key's rate is low against an increment, so the depth is small
  have weights : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum = 54 := by decide
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  have quarter := h.facts.quarterBand
  have four : 4 ≤ P := by
    rw [hP]
    exact Internal.four_le_perIncrement h
  have small : 11 * (preset.downwardBand + D) < 10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rw [weights, denominator] at key
    have scaled := Nat.mul_le_mul_left D (show 4 * 54 ≤ P * 54 by omega)
    have regroup : 11 * D * (P * 54) = 11 * (D * (P * 54)) := by ring
    omega
  have arith := created_gain_arith preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    WEIGHT_DENOMINATOR.toNat (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum P D e0 S Cr Z
    preset.downwardBand key (by rw [he0, hS]; exact hysteresis) credited small
  rw [← hq, ← hW] at arith
  refine ⟨z, pre, post, rfl, ?_, ahead, fun p member => ?_⟩
  · have := Internal.maxEffectiveBalance_pos h
    omega
  obtain ⟨r1, r2, cut⟩ := Internal.balancePath_endpoint post
    (Run.nil : Run config checks ⟨fork, counted⟩ ⟨fork, counted⟩) backZ member
  have prefixPath : ∀ z' ∈ r1.balancePath, z' ∈ post.balancePath := fun z' mem => by
    have joined : post.balancePath = r1.balancePath ++ r2.balancePath.tail := by
      rw [← Run.balancePath_append]
      exact congrArg Run.balancePath cut.symm
    rw [joined]
    exact List.mem_append_left _ mem
  have ceiling := Internal.Run.effective_ceiling_of_balance_ceiling r1
    ((registryGrows_of_chainSteps r2.chainSteps).trans h.countedIndexable)
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps r2.chainSteps) (h.beforePq))
    (.inr ⟨Nat.le_trans h.altair backZ, Nat.le_trans (fork_le_of_chainSteps r2.chainSteps) backZ⟩)
    v.toNat inside
    (S + Cr + (D * (11 * (Cr + W + D * q + D) / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      P * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat) +
        (D * q + D)))
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat alignedMax
    (Internal.effectiveAt_le_capMax (shared.append pre) h.genesis h.caps v.toNat)
    (fun z' mem => bound z' (prefixPath z' mem)) (fun z' mem => capCeil z' (prefixPath z' mem))
  obtain ⟨-, third⟩ := ceiling
  have ordered := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r1.chainSteps)
  by_cases crossed : (getCurrentEpoch z.state).toNat < (getCurrentEpoch p.state).toNat
  · have := third crossed
    omega
  · have stays := r1.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp (by omega)) v.toNat inside
    change effectiveAt p v.toNat = effectiveAt z v.toNat at stays
    omega

/-- Off the high gain rate, the full window's weighted gain is below an increment. -/
private theorem wide_of_lowGain (h : Setting config checks g split fin pulled anc counted V)
    (lowGain : (pinTerms config pulled anc fin).gainHigh = false) :
    11 * (pinTerms config pulled anc fin).depth *
        ((pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
      WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have low : 11 * (pinTerms config pulled anc fin).depth *
      ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
    have notHigh : (!decide (11 * (pinTerms config pulled anc fin).depth *
      ((pinTerms config pulled anc fin).gainRateMax + 1) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) = false := lowGain
    simpa using notHigh
  have gainMax : (pinTerms config pulled anc fin).gainRateMax =
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat := rfl
  exact Internal.rate_per_increment preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    WEIGHT_DENOMINATOR.toNat (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    (pinTerms config pulled anc fin).perIncrement
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat (pinTerms config pulled anc fin).depth
    h.bands.1 (by decide) (Internal.cap_values_aligned h.aligned).2 (by rw [← gainMax]; exact low)

/-- Off the high gain rate, the depth of the window is small against the rate.

The product of depth and rate is below an eleventh of an increment. -/
theorem key_of_lowGain (h : Setting config checks g split fin pulled anc counted V)
    (lowGain : (pinTerms config pulled anc fin).gainHigh = false) :
    11 * (min (pinTerms config pulled anc fin).depth
      ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
        ((pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
      WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 (Nat.min_le_left _ _)))
    (wide_of_lowGain h lowGain)

/-- The kept arm's test bounds the gain at the full depth. -/
theorem keptArm_eq (i : ℕ)
    (kept : (pinTerms config pulled anc fin).keptArm i = true) :
    11 * (pinTerms config pulled anc fin).depth *
        ((pinTerms config pulled anc fin).gainRate i + 1) ≤
      (pinTerms config pulled anc fin).ebUp i := by
  simp only [pinTerms, Bool.and_eq_true, decide_eq_true_eq] at kept
  exact kept.2

/-- The kept arm bounds the gain per increment up to the full depth. -/
theorem key_of_kept (h : Setting config checks g split fin pulled anc counted V)
    (i D : ℕ) (depth : D ≤ (pinTerms config pulled anc fin).depth)
    (kept : (pinTerms config pulled anc fin).keptArm i = true) :
    11 * D * ((pinTerms config pulled anc fin).perIncrement *
        (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
      WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  exact Internal.rate_per_increment _ _ _ _ _ _ h.bands.1 (by decide)
      (Internal.ebUp_aligned h i)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 11 depth)) (Internal.keptArm_eq i
        kept))

/-- The effective balance at slashing of a key created after the split and active at C. -/
private theorem created_active
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- Take a step from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step lies on C's run.
    (member : tailC.Contains step)
    -- The key `i` is beyond the registry of the split.
    (i : ℕ) (created : ¬ i < split.validators.data.size)
    -- The key is active at the epoch of the counted state.
    (active : isActiveAt counted (getCurrentEpoch counted) i = true)
    -- The step slashes the key: it is unslashed at `a` and slashed at `b`.
    (flag : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true) :
    -- Its effective balance at `a` is at most the ceiling of a key created on C's branch.
    effectiveAt a i ≤ createdCeil (pinTerms config pulled anc fin) tailC highC eventsC i := by
  classical
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨pre', post', -, -⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  -- At a high gain rate the bound uses the largest cap.
  by_cases high : (pinTerms config pulled anc fin).gainHigh = true
  · simp only [createdCeil, high, ↓reduceIte]
    have aFork : a.fork ≤ fork :=
      Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post'.chainSteps)
    exact (Internal.effectiveAt_le_drawCap ((shared.append fromFin).append pre') h.genesis h.caps
      i).trans (Internal.drawCap_le_of_le aFork h.caps)
  -- At a low rate it uses the branch's credits, their gains over the window and a rounding band.
  have lowGain : (pinTerms config pulled anc fin).gainHigh = false := by simpa using high
  -- the key as a validator index
  obtain ⟨w, found, -⟩ := isActiveAt_eq_true_iff.mp active
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have below := inside.trans_le h.countedIndexable
  obtain ⟨v, hvi⟩ : ∃ v : ValidatorIndex, v.toNat = i :=
    ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' below⟩
  subst hvi
  have member_active : v ∈ activeVoters counted :=
    List.mem_toFinset.mpr (mem_getActiveValidatorIndices_of_isActiveAt active)
  have activated := Internal.activated_of_activeVoters h.countedIndexable member_active
  have absent : split.validators.data.size ≤ v.toNat := Nat.le_of_not_lt created
  have key := Internal.key_of_lowGain h lowGain
  obtain ⟨z, pre, post, cut, -, ahead, bound⟩ := Internal.created_ceiling h tailC highC
      endEpochC
    replayedC activated absent (pinTerms config pulled anc fin).perIncrement rfl key
  -- the state `a` is a state of the run, so it is before `z` or after it
  have inPath : a ∈ tailC.balancePath := Run.source_mem_balancePath member
  have ends : a ∈ pre.balancePath ∨ a ∈ post.balancePath := by
    rw [cut, Run.balancePath_append] at inPath
    rcases List.mem_append.mp inPath with first | later
    · exact .inl first
    · exact .inr (List.mem_of_mem_tail later)
  rcases ends with before | after
  · -- a key that the step slashes was activated by the epoch of `a`, which `z` comes after
    have finite : getCurrentEpoch a.state < FAR_FUTURE_EPOCH :=
      UInt64.lt_iff_toNat_lt.mpr (by
        have := getCurrentEpoch_succ_lt_farFuture h.twoSlots a.state
        omega)
    have bBeforePq : b.fork < .pq := Nat.lt_of_le_of_lt
      (fork_le_of_chainSteps post'.chainSteps) (h.beforePq)
    obtain ⟨u, found, far, reached⟩ := Internal.Step.slashed_activated_any_fork step
      (Nat.le_trans h.altair (fork_le_of_chainSteps pre'.chainSteps))
      bBeforePq h.caps (Internal.Setting.delay h) finite v.toNat
      (((shared.append fromFin).append pre').exit_activated h.genesis
          (Nat.lt_of_le_of_lt step.chainStep.fork_le bBeforePq) v.toNat) flag
    have := ahead a before u found far
    have := UInt64.le_iff_toNat_le.mp reached
    omega
  have ceiling := bound a after
  have minLe : min (pinTerms config pulled anc fin).depth
      ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) ≤
        (pinTerms config pulled anc fin).depth := Nat.min_le_left _ _
  simp only [createdCeil, lowGain, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.mul_assoc (11 * _ / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat))] at ceiling
  exact ceiling.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ minLe) _) (Nat.mul_le_mul_right _ minLe)) le_rfl)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The whistleblower credits of any set of keys on C's branch are at most the reward base. -/
private theorem whistle_core
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- The lists `eventsF` and `events` are any lists of events, and `high` is R's replay horizon.
    {eventsF events : List (BalanceEvent preset)} (high : ℕ)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The state `b` stands for the start of the split's epoch.
    {b : BeaconState preset fork}
    -- A charge in the split's own epoch also reads the credits of the run `pre` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The list `eventsP` is any list of balance events.
    {eventsP : List (BalanceEvent preset)}
    -- A key of the split's registry is read at the bound that this hypothesis gives for it.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- It is asked at each step of C's branch, for each key of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- The key is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- The step slashes the key.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          -- The key's effective balance before the step is at most its envelope plus the slack.
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    -- A key of the split's registry that C's branch slashes, with a departure charge, is read here.
    (registryCharge : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- It is asked at each step of C's branch, for each key of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- The key is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- The step slashes the key.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        -- The key has a departure charge on C's run.
        (tailC.departureCharges.any fun c => c.index == i) = true →
          -- The key's effective balance before the step is at most its charge and its rise.
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            -- Its proposer and whistleblower credits over `pre` and sync credits in `eventsP` add.
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            -- The slack adds to the bound too.
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    -- The set `S` is any set of keys.
    (S : Finset ValidatorIndex) :
    -- The whistleblower credits of `S` on C's run are at most the slashing rewards of C's keys.
    ∑ v ∈ S, Internal.whistC tailC highC v.toNat ≤
      -- The first sum is over the keys of the split's registry that C slashes after the split.
      (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
        -- A key that R's branch also slashes is a term here; a consumer may split the sum by it.
        min (whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
            (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i)
          -- Each term is its balance bound at slashing, capped by the draw cap, over the quotient.
          (drawCap preset fork) /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
      -- The second sum is over the new keys that C slashes and that are active at C.
      (∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter
          (fun i => isActiveAt counted (getCurrentEpoch counted) i = true),
        -- Each is bounded by the largest cap of the fork, or by its credits, gains and band.
        min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC i)
          (drawCap preset fork) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
      -- The third sum is over the new keys that C slashes and that are not active at C.
      (∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter
          (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true),
        -- A new key that has exited by C is read at its charge and credits.
        min (Internal.chargeAmt tailC i +
            whistleExtra (pinTerms config pulled anc fin) tailC highC eventsC i)
          (drawCap preset fork) /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) := by
  -- A key slashed before the split has no term, since its credit on C's branch is zero.
  --
  -- The bound for a charged key accounts for how `pre` joins the run.
  classical
  obtain ⟨shared⟩ := h.toFin
  have limit := whistC_sum_le_limits (shared.append fromFin) h.genesis tailC highC
    replayedC S
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ, ∀ i, E i =
      if (split.validators.data[i]?.map (·.slashed)).getD false = false then
        min (whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
            (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i)
          (drawCap preset fork)
      else drawCap preset fork := ⟨_, fun _ => rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr : ℕ → ℕ, ∀ i, cr i =
      if isActiveAt counted (getCurrentEpoch counted) i = true then
        min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC i)
          (drawCap preset fork) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
      else min (Internal.chargeAmt tailC i +
          whistleExtra (pinTerms config pulled anc fin) tailC highC eventsC i)
          (drawCap preset fork) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := ⟨_, fun _ => rfl⟩
  -- a key of R's registry is read at `registry`, or at the fork's cap if slashed at the split
  have regE : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        effectiveAt a i ≤ E i := by
    intro a b step member i inside flag
    rw [hE i]
    obtain ⟨pre, post, -, -⟩ :=
      DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
    have capped := (Internal.effectiveAt_le_drawCap ((shared.append fromFin).append pre)
      h.genesis h.caps i).trans (Internal.drawCap_le_of_le
        (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) h.caps)
    by_cases unslashed : (split.validators.data[i]?.map (·.slashed)).getD false = false
    · simp only [unslashed]
      refine le_min ?_ capped
      simp only [whistleRead]
      split
      · rename_i cond
        exact le_min (registry step member i inside unslashed flag)
          (registryCharge step member i inside unslashed flag cond.2)
      · exact registry step member i inside unslashed flag
    · simp only [unslashed]
      exact capped
  -- the created keys are read at `createdCeil` while active at C, and at their charge after
  have createdE : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, split.validators.data.size ≤ i →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        effectiveAt a i / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ cr i := by
    intro a b step member i created flag
    rw [hcr i]
    obtain ⟨pre, post, -, -⟩ :=
      DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
    have capped := (Internal.effectiveAt_le_drawCap ((shared.append fromFin).append pre)
      h.genesis h.caps i).trans (Internal.drawCap_le_of_le
        (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) h.caps)
    by_cases act : isActiveAt counted (getCurrentEpoch counted) i = true
    · simp only [act]
      exact Nat.div_le_div_right
          (le_min (created_active h tailC highC endEpochC replayedC step
        member i (Nat.not_lt.mpr created) act flag) capped)
    · simp only [act]
      exact Nat.div_le_div_right (le_min (Internal.created_charge h fromFin tailC
        (whistleExtra (pinTerms config pulled anc fin) tailC highC eventsC)
        (fun step member i created old foundA assigned =>
          Internal.earlier_charge h tailC highC endEpochC replayedC step member i created
              old foundA
            assigned) step member i created flag) capped)
  have charged := Internal.slashing_charge h fromFin tailC highC endEpochC replayedC E cr regE
    createdE
  refine limit.trans (charged.trans (le_of_eq ?_))
  -- the sum over the slashed keys splits into the three kinds of key
  change ∑ i ∈ Internal.slashedOnC split counted, _ = _
  rw [← Finset.sum_filter_add_sum_filter_not (Internal.slashedOnC split counted)
    (fun i => i < split.validators.data.size)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size))
    (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)]
  rw [← add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i member => ?_
    obtain ⟨inSlashed, inside⟩ := Finset.mem_filter.mp member
    have unslashed := (Finset.mem_filter.mp inSlashed).2.1
    simp only [inside, ↓reduceIte, hE i, unslashed]
  · refine Finset.sum_congr rfl fun i member => ?_
    obtain ⟨inNew, act⟩ := Finset.mem_filter.mp member
    have outside := (Finset.mem_filter.mp inNew).2
    simp [outside, hcr i, act]
  · refine Finset.sum_congr rfl fun i member => ?_
    obtain ⟨inNew, act⟩ := Finset.mem_filter.mp member
    have outside := (Finset.mem_filter.mp inNew).2
    simp [outside, hcr i, act]

/-- The sum of a function of the positions over the images of the positions of a set is its sum. -/
theorem sum_image_ofNat (T : Finset ℕ) (small : ∀ i ∈ T, i < 2 ^ 64) (f : ℕ → ℕ) :
    ∑ v ∈ T.image UInt64.ofNat, f v.toNat = ∑ i ∈ T, f i := by
  rw [Finset.sum_image fun a ha b hb same => by
    rw [← UInt64.toNat_ofNat_of_lt' (small a ha), ← UInt64.toNat_ofNat_of_lt' (small b hb), same]]
  exact Finset.sum_congr rfl fun i member => by rw [UInt64.toNat_ofNat_of_lt' (small i member)]

/-- Reading a slashed flag succeeds exactly at an occupied registry position with that flag. -/
private theorem slashedFlagAt_eq_some {s : BeaconState preset fork} {i : ℕ} {b : Bool} :
    slashedFlagAt s i = some b ↔
      i < s.validators.data.size ∧ (s.validators.data[i]?.map (·.slashed)).getD false = b := by
  constructor
  · intro flag
    have inside : i < s.validators.data.size := by
      by_contra out
      simp [slashedFlagAt, Array.getElem?_eq_none (Nat.le_of_not_lt out)] at flag
    refine ⟨inside, ?_⟩
    unfold slashedFlagAt at flag
    rw [flag]
    rfl
  · rintro ⟨inside, flag⟩
    simp only [slashedFlagAt, Array.getElem?_eq_getElem inside, Option.map_some] at flag ⊢
    simpa using flag

/-- A sum over the newly slashed keys is the sum over the split's positions newly slashed on C. -/
private theorem sum_newlySlashed_positions
    (h : Setting config checks g split fin pulled anc counted V)
    (f : ℕ → ℕ) :
    ∑ v ∈ newlySlashed pulled counted split, f v.toNat =
      ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size), f
          i := by
  classical
  obtain ⟨toPulled⟩ := h.toPulled
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  have limit := h.pulledIndexable
  rw [← Finset.sum_image (f := f) (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  constructor
  · intro mem
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨-, hcs, hss⟩ := Finset.mem_filter.mp hv
    obtain ⟨hsplit, flagS⟩ := slashedFlagAt_eq_some.mp hss
    obtain ⟨hcount, flagC⟩ := slashedFlagAt_eq_some.mp hcs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcount, flagS, flagC⟩, hsplit⟩
  · intro mem
    obtain ⟨hmem, hin⟩ := Finset.mem_filter.mp mem
    obtain ⟨hrange, hsl, hcs⟩ := Finset.mem_filter.mp hmem
    have below := (Nat.lt_of_lt_of_le hin grows).trans_le limit
    refine Finset.mem_image.mpr ⟨UInt64.ofNat i, ?_, UInt64.toNat_ofNat_of_lt' below⟩
    rw [newlySlashed, Finset.mem_filter, UInt64.toNat_ofNat_of_lt' below]
    exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩,
      slashedFlagAt_eq_some.mpr ⟨Finset.mem_range.mp hrange, hcs⟩,
      slashedFlagAt_eq_some.mpr ⟨hin, hsl⟩⟩

/-- A sum over the created slashed keys is the sum over the positions slashed on C beyond the split.
-/
private theorem sum_createdSlashed_positions
    (h : Setting config checks g split fin pulled anc counted V)
    (f : ℕ → ℕ) :
    ∑ v ∈ createdSlashed counted split, f v.toNat =
      ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
          f i := by
  classical
  rw [← Finset.sum_image (f := f) (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  constructor
  · intro mem
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨-, hge, hcs⟩ := Finset.mem_filter.mp hv
    obtain ⟨hcount, flagC⟩ := slashedFlagAt_eq_some.mp hcs
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcount, ?_, flagC⟩,
      Nat.not_lt.mpr hge⟩
    simp [Array.getElem?_eq_none hge]
  · intro mem
    obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp mem
    obtain ⟨hrange, -, hcs⟩ := Finset.mem_filter.mp hmem
    have below := (Finset.mem_range.mp hrange).trans_le
      h.countedIndexable
    refine Finset.mem_image.mpr ⟨UInt64.ofNat i, ?_, UInt64.toNat_ofNat_of_lt' below⟩
    rw [createdSlashed, Finset.mem_filter, UInt64.toNat_ofNat_of_lt' below]
    exact ⟨Finset.mem_image.mpr ⟨i, hrange, rfl⟩, Nat.not_lt.mp hout,
      slashedFlagAt_eq_some.mpr ⟨Finset.mem_range.mp hrange, hcs⟩⟩

/-- A test on registry positions selects the same newly slashed keys as a test on the keys. -/
private theorem sum_newlySlashed_filter_positions
    (h : Setting config checks g split fin pulled anc counted V)
    (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    ∑ v ∈ newlySlashed pulled counted split with p v.toNat, f v.toNat =
      ∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter p,
        f i :=
  (Finset.sum_filter _ _).trans ((sum_newlySlashed_positions h (fun i => if p i then f i else
      0)).trans
    (Finset.sum_filter _ _).symm)

/-- A key that C slashes after the split, and R neither slashes nor exits, keeps its exit late. -/
private theorem slashedC_retained
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- C's run goes from the split to the counted state.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (i : ValidatorIndex)
    -- The key `i` is unslashed at the split and slashed at C.
    (slashedC : i.toNat ∈ Internal.slashedOnC split counted)
    -- The key `i` is in the split's registry.
    (inside : i.toNat < split.validators.data.size)
    -- R's branch does not slash the key.
    (notR : ¬ (pinTerms config pulled anc fin).slashedRB i.toNat = true)
    -- At R, the key is not an unslashed key that exits by the next epoch and is still slashable.
    (notExit : ¬ PinTerms.exitedSlashable anc pulled i.toNat = true) :
    -- The exit guard of its run from the finalized block holds along the run.
    ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, counted⟩),
      -- The step lies on the shared run followed by C's run.
      (before.snoc step).append after = fromFin.append tailC → ∀ w,
      -- The key's validator after the step is `w`.
      n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch of `w` is more than one epoch after R's epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch before the step is more than one after R's epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat) := by
  -- Its exit at C is after R's cutoff less the delay.
  --
  -- Either the exit is assigned on C's run, so it is a departure charge there, after the split.
  --
  -- Or it is assigned by the split, and then it is kept, and so it is R's exit.
  --
  -- R's exit is then after the cutoff.
  --
  -- The key cannot already be withdrawable by the finalized epoch.
  classical
  obtain ⟨hLt, hSplit, hCount⟩ : i.toNat < counted.validators.data.size ∧
      (split.validators.data[i.toNat]?.map (·.slashed)).getD false = false ∧
      (counted.validators.data[i.toNat]?.map (·.slashed)).getD false = true := by
    simpa [Internal.slashedOnC] using slashedC
  obtain ⟨vS, foundS⟩ : ∃ v, split.validators.data[i.toNat]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨wC, foundC⟩ : ∃ w, counted.validators.data[i.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem hLt⟩
  have unslashedS : vS.slashed = false := by simpa [foundS] using hSplit
  have slashedAtC : wC.slashed = true := by simpa [foundC] using hCount
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  simp only at finSplit
  have shallow := h.shallow
  have slashC := tailC.newly_slashed_withdrawableEpoch h.caps
    (Internal.Setting.delay h) i.toNat vS wC foundS foundC
    unslashedS slashedAtC
  have late : (getCurrentEpoch pulled).toNat + 1 <
      wC.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    by_cases unset : vS.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨c, mem, -, epoch⟩ := Internal.Run.charge_of_exit tailC
        h.beforePq i.toNat
        (fun v found => by
          rw [foundS] at found
          cases found
          exact unset) wC foundC slashC.1
      have start := DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable tailC
        (.inl (h.beforePq))
        (Run.steps_indexable tailC h.countedIndexable) c mem
      simp only at start
      omega
    · obtain ⟨wL, foundL, kept⟩ :=
        (tailC.registryLifecycle (.inl (h.beforePq))).validators i.toNat vS foundS
      obtain rfl : wL = wC := Option.some.inj (foundL.symm.trans foundC)
      have exitC := congrArg UInt64.toNat (kept.exitEpoch unset)
      obtain ⟨wR, foundR, keptR⟩ :=
        (tail.registryLifecycle (.inl (h.beforePq))).validators i.toNat vS foundS
      have exitR := congrArg UInt64.toNat (keptR.exitEpoch unset)
      by_cases far : (getCurrentEpoch pulled).toNat + 1 < wR.exitEpoch.toNat
      · omega
      have unslashedR : wR.slashed = false := by
        by_contra marked
        exact notR (Internal.slashedRB_of_newly_slashed h foundS foundR unslashedS (by simpa using
          marked))
      exfalso
      refine activeNewlySlashed_unwithdrawn h foundS foundR foundC unslashedS slashedAtC
          unslashedR
          ?_
      by_contra waiting
      have reached : wR.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by omega
      have lt := Nat.lt_of_not_le waiting
      apply notExit
      simp [PinTerms.exitedSlashable, foundR, unslashedR, reached, lt]
  intro m n before step after cut w found
  exact Internal.retained_of_exit h fromFin tailC _ (Nat.le_refl _) i foundC late before step after
    cut w
    found

/-- The withdrawal test includes keys withdrawable by R's next epoch. -/
theorem withdrawnRB_of_le (config : Config) (pulled anc fin : BeaconState preset fork)
    {i : ℕ} {w : Validator} (found : pulled.validators.data[i]? = some w)
    (le : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    (pinTerms config pulled anc fin).withdrawnRB i = true := by
  simp only [pinTerms]
  simp [found, le]

/-- Deposits to a key unslashed before each credit count toward its pre-slashing deposits. -/
theorem deposits_le_depPre (L : List (BalanceEvent preset)) (i : ℕ)
    (clean : ∀ e ∈ L, e.source = .deposits →
      Internal.keyCredit i e = 0 ∨ ¬ slashedFlagAt e.before.state i = some true) :
    ((L.filter fun e => e.source = .deposits).map (Internal.keyCredit i)).sum ≤ Internal.depPre L i
      := by
  induction L with
  | nil => simp [Internal.depPre]
  | cons e rest ih =>
    have tail := ih fun x member => clean x (List.mem_cons_of_mem _ member)
    unfold Internal.depPre at tail ⊢
    by_cases dep : e.source = .deposits
    · rcases clean e List.mem_cons_self dep with zero | unslashed
      · by_cases slashed : slashedFlagAt e.before.state i = some true <;>
          simp [dep, zero, slashed] <;> omega
      · simp [dep, unslashed]
        omega
    · simp [dep]
      omega

/-- Each deposit of a run's replay that credits a key finds it unslashed.

The run ends before PQ. -/
theorem prefix_deposits_clean
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The run `pre` goes from the split to a state `a`.
    {a : ForkedBeaconState preset} (pre : Run config checks ⟨fork, split⟩ a)
    (beforePq : a.fork < .pq) (highC : ℕ) {e1 : List (BalanceEvent preset)}
    -- The balance events of `pre`, for steps starting by epoch `highC + 1`, are `e1`.
    (replayed1 : pre.balanceEvents highC = .ok e1) (v : ValidatorIndex)
    -- The run ends with the key unslashed.
    (unslashedA : (a.state.validators.data[v.toNat]?.map (·.slashed)).getD false = false) :
    -- Take a deposit event of the replay `e1`.
    ∀ e ∈ e1, e.source = .deposits →
      -- Or the state before the event does not hold the key slashed.
      Internal.keyCredit v.toNat e = 0 ∨ ¬ slashedFlagAt e.before.state v.toNat = some true := by
  -- A deposit event of a block credits no balance.
  --
  -- One of a slot step starts from a state that does not hold the key slashed.
  --
  -- A slashed key stays slashed up to the end of the run.
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  intro e member dep
  rcases (Internal.run_located pre beforePq electra highC
    replayed1).1 e member dep with
    unconditional | ⟨u, w, ok, es, contains, replayedEs, inEs, -⟩
  · have := unconditional v.toNat
    -- The event credits the key nothing.
    unfold Internal.keyCredit
    omega
  · right
    intro slashed
    obtain ⟨p1, p2, -⟩ := pre.contains_split (Step.slot ok) contains
    have holds := Run.invariant h.genesis.invariant ((toFin.append fromFin).append p1)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, one, two, -⟩ :=
      (Step.balanceEvents_sites_any_fork (Step.slot ok)
        (.of_lt_pq (Nat.lt_of_le_of_lt (fork_le_of_chainSteps p2.chainSteps) beforePq)) holds
        h.caps.compounding replayedEs) e inEs
    obtain ⟨x, found, flagged⟩ : ∃ x, e.before.state.validators.data[v.toNat]? = some x ∧
        x.slashed = true := by
      unfold slashedFlagAt at slashed
      cases hx : e.before.state.validators.data[v.toNat]? <;> simp_all
    obtain ⟨y, foundA, flagA⟩ :=
      ((one.trans two).trans p2.slashedPersistence) v.toNat x found flagged
    simp [foundA, flagA] at unslashedA

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A bound along R's run from the first state of a key holds on the whole run.

Before the first state `c` the key is absent, so its effective balance is zero there. -/
theorem path_le_of_start {a e : ForkedBeaconState preset} {c : BeaconState preset fork}
    (toC : Run config checks a ⟨fork, c⟩) (fromC : Run config checks ⟨fork, c⟩ e) (i X : ℕ)
    (before : ∀ p ∈ toC.balancePath, p = ⟨fork, c⟩ ∨ effectiveAt p i = 0)
    (after : ∀ z ∈ fromC.balancePath, effectiveAt z i ≤ X) :
    ∀ z ∈ (toC.append fromC).balancePath, effectiveAt z i ≤ X := by
  intro z member
  rw [Run.balancePath_append] at member
  rcases List.mem_append.mp member with front | later
  · rcases before z front with atC | zero
    · obtain ⟨rest, head⟩ := Run.balancePath_head fromC
      rw [atC]
      exact after _ (by rw [head]; exact List.mem_cons_self)
    · rw [zero]
      exact Nat.zero_le _
  · exact after z (List.mem_of_mem_tail later)

/-- No due entry names a key past the registry when the targets of the queue are inside it. -/
private theorem dueAt_eq_zero_of_targets (X : BeaconState preset fork) (high : ℕ)
    {v : ValidatorIndex}
    (inside : ∀ electra : .pectra ≤ fork, ∀ c ∈ (X.pendingConsolidations electra).data.toList,
      c.targetIndex.toNat < X.validators.data.size)
    (outside : X.validators.data.size ≤ v.toNat) : Internal.dueAt X high {v} = 0 := by
  unfold Internal.dueAt Internal.dueList
  split
  · rename_i electra
    have none : (X.pendingConsolidations electra).data.toList.filter
        (fun c => decide (c.targetIndex ∈ ({v} : Finset ValidatorIndex))) = [] :=
      List.filter_eq_nil_iff.mpr fun c member => by
        have target := inside electra c member
        simp only [Finset.mem_singleton, decide_eq_true_eq]
        rintro rfl
        omega
    rw [none]
    rfl
  · rfl

/-- A key created after the split and activated by C has a deposit credit on C's run. -/
theorem created_deposit
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) {eventsF : List (BalanceEvent preset)}
    -- Its balance events, for steps starting by R's next epoch, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- At the counted state, key `v` has a set activation epoch, at most the current epoch.
    {v : ValidatorIndex} (activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted)
    -- The key is beyond the registry of the split.
    (absent : split.validators.data.size ≤ v.toNat) :
    -- Its deposit credits in the slot steps of C's run, plus its block top-ups, are positive.
    0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC tailC)
      + Internal.topUpScan tailC highC v.toNat := by
  -- The key holds the activation reserve at its start.
  classical
  obtain ⟨toFin⟩ := h.toFin
  by_contra none
  have depZero := Nat.eq_zero_of_not_pos none
  have finGrows : fin.validators.data.size ≤ split.validators.data.size :=
    registryGrows_of_chainSteps fromFin.chainSteps
  -- No gross block credit reaches it before activation, so a deposit or a consolidation pays it.
  obtain ⟨_, pre, post, splitEq, -, -, -, funded, -, -, walk, noGross, -⟩ :=
    Internal.created_start h tailC highC endEpochC activated absent
  have positive := Internal.maxEffectiveBalance_pos h
  have consScan : (Internal.creditScan (fun _ => false) (fun s => decide (s = .consolidations))
    v.toNat
      highC tailC) ≤ Internal.consAmt eventsC v.toNat :=
    Internal.scan_le_events _ _ (· = .consolidations) (by intro s; simp) tailC highC v replayedC
  subst splitEq
  have depSplit := Internal.creditScan_append (fun _ => false) (fun s => decide (s = .deposits))
    v.toNat highC pre post
  have consSplit := Internal.creditScan_append (fun _ => false) (fun s => decide (s =
    .consolidations))
    v.toNat highC pre post
  -- Before Electra the deposit can be a block deposit.
  have topUpSplit := Internal.creditScan_append (fun s => decide (s = .deposits)) (fun _ => false)
    v.toNat highC pre post
  unfold Internal.topUpScan at walk depZero
  -- A consolidation needs an entry of the finalized queue, whose target is inside that registry.
  have noCons := Internal.consAmt_zero h fromFin replayedF (pre.append post) highC
      endEpochC h.near
    replayedC v (dueAt_eq_zero_of_targets fin highC (toFin.pendingConsolidation_targets
      h.genesis) (by omega))
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key that C's branch holds beyond the split pays an upward band. -/
theorem created_band
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split, with the replay horizon `high`.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- At the counted state, key `v` has a set activation epoch, at most the current epoch.
    {v : ValidatorIndex} (activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted)
    -- The key is beyond the registry of the split.
    (absent : split.validators.data.size ≤ v.toNat) :
    -- Its credit band on C's run plus its due-entry bands at `fin` are at least an upward band.
    preset.upwardBand ≤ Internal.bandC tailC highC v.toNat + Internal.bandX fin highC v.toNat := by
  -- The deposit that creates the key on C's run supplies the credit band.
  have replayedF' := Internal.replay_at_pulled pulled fromFin high endEpoch (Internal.Setting.called
      h)
    replayedF
  have deposit :=
    Internal.created_deposit h fromFin replayedF' tailC highC endEpochC replayedC activated
        absent
  -- Before Electra the deposit can be a block deposit, which the band reads too.
  have positive : 0 < Internal.grossScan v.toNat highC tailC +
      (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat highC tailC) +
        Internal.topUpScan tailC highC v.toNat := by
    omega
  have band : Internal.bandC tailC highC v.toNat = preset.upwardBand := by
    unfold Internal.bandC
    simp [positive]
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A newly slashed key that R neither slashes nor exits, and not active at C, is charged on C. -/
private theorem newlySlashed_inactive_charged
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- C's run goes from the split to the counted state.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {i : ℕ}
    -- The key `i` is in the split's registry, unslashed at the split and slashed at C.
    (member : i ∈ (Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size))
    -- The key is not one of R's recently slashed keys.
    (notRB : ¬ (pinTerms config pulled anc fin).slashedRB i = true)
    -- The key is not one of R's unslashed keys that exit by its next epoch, still slashable.
    (notES : ¬ PinTerms.exitedSlashable anc pulled i = true)
    -- The key is not active at the epoch of the counted state.
    (inactive : ¬ isActiveAt counted (getCurrentEpoch counted) i = true) :
    -- C's run has a departure charge for the key.
    ∃ c ∈ tailC.departureCharges, c.index = i := by
  -- An exit unset at the split is set by the key's slashing on C's run, which charges it.
  --
  -- An exit set at the split belongs to a key activated by the split's epoch.
  --
  -- If R slashes the key, the vector delays withdrawal enough for the branch slashing charge.
  --
  -- Otherwise it exits after R's next epoch or falls under the slashable-exit charge.
  --
  -- An exit after R's next epoch leaves the key active at C.
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨inSlashed, inside⟩ := Finset.mem_filter.mp member
  obtain ⟨-, unslashedS, slashedC⟩ := Finset.mem_filter.mp inSlashed
  obtain ⟨u, foundS⟩ : ∃ u, split.validators.data[i]? = some u :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have cleanU : u.slashed = false := by simpa [foundS] using unslashedS
  obtain ⟨wc, foundC, lifeC⟩ :=
    (tailC.registryLifecycle (.inl (h.beforePq))).validators i u foundS
  have markedC : wc.slashed = true := by simpa [foundC] using slashedC
  by_cases unset : u.exitEpoch = FAR_FUTURE_EPOCH
  · have assigned : wc.exitEpoch ≠ FAR_FUTURE_EPOCH :=
      run_slashed_exit_assigned ((toFin.append fromFin).append tailC) h.genesis
        h.caps (Internal.Setting.delay h) i wc foundC markedC
    obtain ⟨c, inRun, index, -⟩ :=
      tailC.departure_charge_of_assigned i u wc foundS foundC unset assigned
        (.inl (h.beforePq))
    exact ⟨c, inRun, index⟩
  exfalso
  obtain ⟨w, foundP, lifeP⟩ :=
    (tail.registryLifecycle (.inl (h.beforePq))).validators i u foundS
  have exitP : w.exitEpoch = u.exitEpoch := lifeP.exitEpoch unset
  have exitC : wc.exitEpoch = u.exitEpoch := lifeC.exitEpoch unset
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have belowS := getCurrentEpoch_succ_lt_farFuture h.twoSlots split
  have activated : u.activationEpoch.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp ((toFin.append fromFin).exit_activated h.genesis
        (h.beforePq) i u foundS unset)
  have actAssigned : u.activationEpoch ≠ FAR_FUTURE_EPOCH := fun same => by
    rw [same] at activated
    omega
  have actC : wc.activationEpoch = u.activationEpoch := lifeC.activationEpoch actAssigned
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have near := h.near
  cases slashedP : w.slashed
  · by_cases early : u.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1
    · -- R keeps the key unslashed and exits it by its next epoch, so `exitedSlashable` counts it
      apply notES
      have delayS := (toFin.append fromFin).withdrawable_eq_exit_delay h.genesis
          (h.beforePq) i u foundS cleanU
      have delayP := ((toFin.append fromFin).append tail).withdrawable_eq_exit_delay h.genesis
          (h.beforePq) i w
        foundP slashedP
      have unassigned : u.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
        unset (UInt64.toNat_inj.mp (by rw [same, far]))
      have positive := (Internal.Setting.delay h)
      have openS : (getCurrentEpoch split).toNat < u.withdrawableEpoch.toNat := by
        by_cases exited : u.exitEpoch ≤ getCurrentEpoch split
        · exact UInt64.lt_iff_toNat_lt.mp (tailC.newly_slashed_initial_exited_unwithdrawable
            h.caps i u wc foundS foundC cleanU markedC exited)
        · have later := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp exited)
          rcases delayS with ⟨same, -⟩ | same
          · exact absurd same unset
          · omega
      have wdP : w.withdrawableEpoch.toNat = u.withdrawableEpoch.toNat := by
        rcases delayS with ⟨same, -⟩ | eqS
        · exact absurd same unset
        rcases delayP with ⟨same, -⟩ | eqP
        · exact absurd (exitP ▸ same) unset
        rw [eqS, eqP, exitP]
      unfold PinTerms.exitedSlashable
      simp only [foundP, Option.map_some, Option.getD_some, slashedP, Option.any_some, exitP,
        decide_eq_true_eq, true_and]
      omega
    · -- its exit is after R's next epoch, so it is active at C
      apply inactive
      have splitC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
      refine isActiveAt_eq_true_iff.mpr ⟨wc, foundC, ?_⟩
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rw [actC]
        exact UInt64.le_iff_toNat_le.mpr (by simp only at splitC; omega)
      · rw [exitC]
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  · -- R slashes the key after the split, so its withdrawal is a vector past the split
    exact notRB (Internal.slashedRB_of_newly_slashed h foundS foundP cleanU slashedP)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key absent or unslashed at the finalized state is bounded from there or its creation. -/
theorem envelope_of_clean_fin
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {eventsF events : List (BalanceEvent preset)}
    -- The balance events of the shared run, for steps starting by R's next epoch, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- The balance events of R's run, for steps starting by R's next epoch, are `events`.
    (replayed : tail.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `v` is in R's registry.
    (v : ValidatorIndex) (inside : v.toNat < pulled.validators.data.size)
    -- The key is absent or unslashed at the finalized state.
    (cleanFin : ∀ u, fin.validators.data[v.toNat]? = some u → u.slashed = false)
    -- A split key slashed at R is withdrawable a slashings vector after `anc`'s finalized epoch.
    (slashedLateSplit : v.toNat < split.validators.data.size →
      ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = true →
        anc.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat)
    -- At R the key is withdrawable only after R's next epoch.
    (late : ∀ w, pulled.validators.data[v.toNat]? = some w →
      (getCurrentEpoch pulled).toNat + 1 < w.withdrawableEpoch.toNat) :
    -- On each state of the balance path from `fin` to R, the key's effective balance is bounded.
    ∀ z ∈ (fromFin.append tail).balancePath, effectiveAt z v.toNat ≤
      -- The bound is its rise ceiling plus sync debits and slashing penalty, in whole increments.
      (pinTerms config pulled anc fin).ebUp v.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        ((Internal.syncD eventsF v.toNat + Internal.syncD events v.toNat +
            Internal.slashW (pinTerms config pulled anc fin) v.toNat) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  -- A key beyond the split's registry gets its withdrawal bound from the state that first holds it.
  intro z inPath
  by_cases inFin : v.toNat < fin.validators.data.size
  · have splitSize : v.toNat < split.validators.data.size :=
      Nat.lt_of_lt_of_le inFin (registryGrows_of_chainSteps fromFin.chainSteps)
    exact Internal.envelope_of_voter h fromFin tail replayedF replayed v
      (Run.nil : Run config checks ⟨fork, fin⟩ ⟨fork, fin⟩) (fromFin.append tail)
      (Run.nil_append (fromFin.append tail)) cleanFin (slashedLateSplit splitSize) inFin
      (Or.inl ⟨Internal.effective_fin_le_ebUp v.toNat, Nat.le_refl _⟩) (fun w fw clean' =>
        Internal.late_of_withdrawable h fromFin tail v.toNat w fw clean' (late w fw)) z inPath
  · obtain ⟨c, toC, fromC, cutC, insideC, clean, before, floorStart, firstAfter⟩ :=
      Internal.created_first_state h (fromFin.append tail) (by omega) inside
    have slashedLate : ∀ w, pulled.validators.data[v.toNat]? = some w → w.slashed = true →
        anc.finalizedCheckpoint.epoch.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat := by
      by_cases inSplit : v.toNat < split.validators.data.size
      · exact slashedLateSplit inSplit
      · have after := firstAfter split fromFin tail rfl inSplit
        have finalizedNat := UInt64.le_iff_toNat_le.mp h.finalized
        exact Internal.slashed_withdrawable_of_clean h fromC v clean insideC
          (UInt64.le_iff_toNat_le.mpr (by omega))
    have envC := Internal.envelope_of_voter h fromFin tail replayedF replayed v toC fromC
        cutC clean
      slashedLate insideC (Or.inr floorStart) (fun w fw clean' =>
        Internal.late_of_withdrawable h fromFin tail v.toNat w fw clean' (late w fw))
    rw [← cutC] at inPath
    exact Internal.path_le_of_start toC fromC v.toNat _ before envC z inPath

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The replays of the branch from `fin` to the split and of R's run, read at R's epoch. -/
theorem replays_at_pulled
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF) :
    -- At the horizon of R's epoch, the shared run still replays to `eventsF`.
    fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF ∧
      -- At that horizon, R's run still replays to `events`.
      tail.balanceEvents (getCurrentEpoch pulled).toNat = .ok events :=
  -- Both runs end by R's epoch, so the horizon of the replay does not change their events.
  ⟨Internal.replay_at_pulled pulled fromFin high endEpoch (currentEpoch_le_of_chainSteps
      tail.chainSteps)
      replayedF,
    Internal.replay_at_pulled pulled tail high endEpoch (UInt64.le_refl _) replayed⟩

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key of the split's registry, unslashed there, induces a leak on R's run only with a debit. -/
private theorem induced_debited
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The key `i` is in the split's registry.
    {i : ℕ} (inside : i < split.validators.data.size)
    -- The key is unslashed at the split.
    (unslashed : (split.validators.data[i]?.map (·.slashed)).getD false = false)
    -- The key induces a positive leak on the run from `fin` to R.
    (positive : 0 < Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i) :
    -- The key has a sync debit on the shared run or on R's run.
    0 < Internal.syncD eventsF i + Internal.syncD events i ∨
      -- Or it has a slashing penalty on R's branch.
      0 < Internal.slashW (pinTerms config pulled anc fin) i := by
  -- The key's ceiling on R's run adds the debits and penalty, in increments, to the reserve's.
  obtain ⟨replayedF', replayed'⟩ :=
    Internal.replays_at_pulled tail high endEpoch replayed fromFin replayedF
  -- So a key without either stays within the reserve's ceiling and adds no leak.
  by_contra none
  have zero : Internal.syncD eventsF i + Internal.syncD events i = 0 := by omega
  have noSlash : Internal.slashW (pinTerms config pulled anc fin) i = 0 := by omega
  by_cases late : ∀ w, pulled.validators.data[i]? = some w →
      (getCurrentEpoch pulled).toNat + 1 < w.withdrawableEpoch.toNat
  swap
  · obtain ⟨w, found, notLate⟩ : ∃ w, pulled.validators.data[i]? = some w ∧
        w.withdrawableEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
      by_contra no
      exact late fun w found => by
        by_contra notLate
        exact no ⟨w, found, by omega⟩
    rw [Internal.inducedR_of_withdrawn _ _ _ (Internal.withdrawnRB_of_le config pulled anc fin found
      notLate)]
      at positive
    exact Nat.lt_irrefl 0 positive
  have below := inside.trans_le h.splitIndexable
  obtain ⟨v, rfl⟩ : ∃ v : ValidatorIndex, v.toNat = i :=
    ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' below⟩
  have cleanSplit : ∀ u, split.validators.data[v.toNat]? = some u → u.slashed = false :=
    fun u foundU => by
      rw [foundU] at unslashed
      simpa using unslashed
  have envelope := Internal.envelope_of_clean_fin h fromFin tail replayedF' replayed' v
    (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps tail.chainSteps))
    (fun u foundU => Internal.unslashed_of_run fromFin foundU cleanSplit)
    (fun splitSize => Internal.slashed_withdrawable_of_clean h tail v cleanSplit splitSize
      h.finalized) late
  have incBig := h.facts.incrementSize
  have hW : Internal.slashW (pinTerms config pulled anc fin) v.toNat <
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by omega
  have perPos : 1 ≤ (pinTerms config pulled anc fin).perIncrement := by
    have := Internal.four_le_perIncrement h
    omega
  have bound := Internal.inducedR_le config pulled anc fin h.bands.1 perPos (fromFin.append tail)
    v.toNat
    0 0 fun z inPath => by
      have within := envelope z inPath
      rw [zero, Nat.zero_add, Nat.div_eq_of_lt hW] at within
      simpa using within
  simp at bound
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key credited by a consolidation from the split, or on the shared segment, has a due entry. -/
private theorem band_of_consolidation
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) {eventsF : List (BalanceEvent preset)}
    -- Its balance events, for steps starting by R's next epoch, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- A run goes from the split to a state `ending`, with the replay horizon `high`.
    {ending : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, ending⟩) (high : ℕ)
    -- The epoch of `ending` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch ending).toNat ≤ high + 1)
    -- The epoch of `ending` is at most R's next epoch.
    (near : (getCurrentEpoch ending).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The balance events of that run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    -- The key `i` fits a 64-bit index.
    {i : ℕ} (small : i < 2 ^ 64)
    -- The key has a consolidation credit on the shared run or on the run to `ending`.
    (credited : 0 < Internal.consAmt eventsF i + Internal.consAmt
      events i) :
    -- The bands of the key's due consolidation entries at `fin` are at least an upward band.
    preset.upwardBand ≤ Internal.bandX fin high i := by
  -- The entry is in the queue of the finalized state, so the key has its band.
  by_contra low
  have none : Internal.dueAt fin high {(UInt64.ofNat i : ValidatorIndex)} = 0 := by
    unfold Internal.bandX at low
    by_contra pos
    exact low (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero pos))
  have zero := Internal.consAmt_zero h fromFin replayedF run high endEpoch near replayed _
      none
  rw [UInt64.toNat_ofNat_of_lt' small] at zero
  omega

/-- Ten quotients times three ceilings of a slack are zero, or within thirty slacks and quotients.
-/
private theorem ceil_round (X Q : ℕ) (pos : 0 < Q) :
    10 * Q * (3 * ((X + Q - 1) / Q)) = 0 ∨
      (0 < X ∧ 10 * Q * (3 * ((X + Q - 1) / Q)) ≤ 30 * X + 30 * Q - 30) := by
  rcases Nat.eq_zero_or_pos X with rfl | positive
  · left
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · right
    refine ⟨positive, ?_⟩
    have floor := Nat.div_mul_le_self (X + Q - 1) Q
    have e : 10 * Q * (3 * ((X + Q - 1) / Q)) = 30 * ((X + Q - 1) / Q * Q) := by ring
    rw [e]
    omega

/-- Thirty-three of an amount is within ten quotients of its share. -/
private theorem share_ge (pos : 0 < (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
    (x : ℕ) :
    33 * x ≤ 10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat *
      Internal.wShare preset fork x := by
  unfold Internal.wShare
  generalize (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = Q at pos ⊢
  exact le_smul_ceilDiv (β := Nat) (show 0 < 10 * Q by omega)

/-- A key's credits on C's run have their gross scan and their credit or consolidation band. -/
private theorem credit_band_bounds
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) {eventsF : List (BalanceEvent preset)}
    -- Its balance events, for steps starting by R's next epoch, are `eventsF`.
    (replayedF : fromFin.balanceEvents (getCurrentEpoch pulled).toNat = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The key `i` fits a 64-bit index.
    {i : ℕ} (small : i < 2 ^ 64) :
    -- Its proposer credits on C's run are at most its gross block credits there.
    Internal.propN tailC highC i ≤ Internal.grossScan i highC tailC ∧
      -- Its whistleblower credits on C's run are at most its gross block credits there.
      Internal.whistC tailC highC i ≤ Internal.grossScan i highC tailC ∧
      -- It has no sync credit on C's run, or it has positive gross block credits there.
      (Internal.syncCr eventsC i = 0 ∨ 0 < Internal.grossScan i highC tailC) ∧
      -- Either it has a gross block, deposit or top-up credit on C's run.
      ((0 < Internal.grossScan i highC tailC + (Internal.creditScan (fun _ => false)
          (fun s => decide (s = .deposits)) i highC tailC) + Internal.topUpScan tailC highC i ∧
          -- Then its credit band is one upward band.
          Internal.bandC tailC highC i = preset.upwardBand) ∨
        -- Or it has none of those credits on C's run.
        (Internal.grossScan i highC tailC + (Internal.creditScan (fun _ => false)
          (fun s => decide (s = .deposits)) i highC tailC) + Internal.topUpScan tailC highC i = 0 ∧
          -- Then its credit band is zero.
          Internal.bandC tailC highC i = 0))
            ∧
      -- C's run credits it no consolidation, or its due-entry bands at `fin` reach an upward band.
      (Internal.consAmt eventsC i = 0 ∨ preset.upwardBand ≤ Internal.bandX fin highC i) := by
  -- Before Electra a block deposit is a credit too, so the band also reads the block deposits.
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Internal.scan_le_gross tailC highC i (fun s => decide (s = .rewards))
      fun s h => by simp at h; simp [h]
  · exact Internal.scan_le_gross tailC highC i (fun s => decide (s = .slashings))
      fun s h => by simp at h; simp [h]
  · rcases Nat.eq_zero_or_pos (Internal.syncCr eventsC i) with none | positive
    · exact .inl none
    · exact .inr (Internal.syncCr_gross tailC highC
      replayedC i
        positive)
  · unfold Internal.bandC
    split_ifs <;> omega
  · rcases Nat.eq_zero_or_pos (Internal.consAmt eventsC i) with none | positive
    · exact .inl none
    · exact .inr
        (band_of_consolidation h fromFin replayedF tailC highC endEpochC h.near replayedC
        small (by omega))

/-- The rounding bound of one newly slashed key, with each term a plain natural. -/
private theorem newlySlashed_key_round_arith
    -- The terms stand for a key's credits, debits, bands and units, and `Q` for the quotient.
    (Q pC dC wC sC cC dF dR bC bXC bR uK ind sW eS eC eX eU eT dT pP wP sP wP' bP SB : ℕ)
    -- The quotient `Q` is at least 30.
    (hQ : 30 ≤ Q)
    -- The factor `k` is at most a thirtieth of `Q`.
    {k : ℕ} (hk : 30 * k ≤ Q)
    -- The term `sW` is at most `k` units `uK`.
    (hSW : sW ≤ k * uK)
    -- The term `SB` is the sum `bC + bXC + uK + ind + bR + eU + eX + bP`.
    (hSB : SB = bC + bXC + (uK + ind + bR + eU) + eX + bP)
    -- The term `eT` is `eS + eC` at eleven tenths rounded up, plus `eX` and `eU`, or all are 0.
    (hE : (eT = (11 * (eS + eC) + 9) / 10 + eX + eU) ∨ (eS = 0 ∧ eC = 0 ∧ eX = 0 ∧ eU = 0 ∧ eT = 0))
    -- The term `dT` is `pP + wP + sP` with `wP'` equal to `wP`, or it is 0.
    (hD : (dT = pP + wP + sP ∧ wP' = wP) ∨ dT = 0)
    -- The total, with the credits at eleven tenths rounded up, is 0, or `SB` is at least 4.
    (hbig : (11 * (pC + dC + wC + sC + cC + dF + dR) + 9) / 10 + bC + bXC + bR + uK + ind + eT +
      sW + dT = 0 ∨ 4 ≤ SB) :
    -- Ten `Q` times three times that total over `Q`, rounded up, is bounded.
    10 * Q * (3 * (((11 * (pC + dC + wC + sC + cC + dF + dR) + 9) / 10 + bC + bXC + bR + uK +
      ind + eT + sW + dT + Q - 1) / Q)) ≤
      -- The bound weighs each term at 33, 30 `Q` or 10 `Q`.
      33 * pC + 33 * dC + 33 * sC + 33 * cC + 33 * dF + 33 * dR +
      30 * (Q * wC) + 10 * (Q * bC) + 10 * (Q * bXC) + 33 * eS + 33 * eC + 10 * (Q * eX) +
      10 * (Q * (uK + ind + bR + eU)) + 33 * pP + 10 * (Q * sP) + 30 * (Q * wP') +
      10 * (Q * bP) := by
  have hc := ceil_round ((11 * (pC + dC + wC + sC + cC + dF + dR) + 9) / 10 + bC + bXC + bR +
    uK + ind + eT + sW + dT) Q (by omega)
  have pWT : 2 * wC ≤ Q * wC := Nat.mul_le_mul_right wC (by omega)
  have pSP : 3 * sP ≤ Q * sP := Nat.mul_le_mul_right sP (by omega)
  have pWP : 3 * wP' ≤ Q * wP' := Nat.mul_le_mul_right wP' (by omega)
  have pSB : 30 * SB ≤ Q * SB := Nat.mul_le_mul_right SB hQ
  -- The slashing's gain units fit one unit at the quotient.
  have pSW : 30 * sW ≤ Q * SB := by
    have units : 30 * sW ≤ 30 * k * uK := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 30 hSW
    have scaled : 30 * k * uK ≤ Q * uK := Nat.mul_le_mul_right uK hk
    have within : Q * uK ≤ Q * SB := Nat.mul_le_mul_left Q (by omega)
    omega
  have hQSB : Q * bC + Q * bXC + Q * (uK + ind + bR + eU) + Q * eX + Q * bP = Q * SB := by
    rw [hSB]; ring
  rcases hbig with zero | four
  · rw [zero]
    have : (0 + Q - 1) / Q = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    omega
  · have pFour : 4 * Q ≤ Q * SB := by
      rw [Nat.mul_comm Q SB]
      exact Nat.mul_le_mul_right Q four
    rcases hE with hE1 | ⟨_, _, _, _, hE5⟩ <;> rcases hD with ⟨hD1, hD2⟩ | hD0 <;> omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The rounding of one newly slashed key is within its shares and bands, at ten quotients. -/
private theorem newlySlashed_key_round
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The run `pre` goes from a state `b` to the split.
    {b : BeaconState preset fork} (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The list `eventsP` is any list of balance events, and `Q` is a natural.
    (eventsP : List (BalanceEvent preset)) (Q : ℕ)
    -- The number `Q` is the whistleblower reward quotient of the fork.
    (hQ : Q = (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) {i : ℕ}
    -- The key `i` is in the split's registry, unslashed at the split and slashed at C.
    (member : i ∈ (Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size)) :
    -- Ten `Q` times three times the key's slack over `Q`, rounded up, is bounded.
    10 * Q * (3 * ((Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append
      tail) highC
        high eventsC eventsF events fin i +
      -- A key that R neither slashes nor exits, and not active at C, adds its credits over `pre`.
      (if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i else 0)
          + Q - 1) / Q)) ≤
      -- The bound weighs its credits on C's run and its sync debits from `fin` to R at 33.
      33 * Internal.propN tailC highC i + 33 * Internal.depPreAt tailC highC eventsC i +
        33 * Internal.syncCr eventsC i +
        33 * Internal.consAmt eventsC i + 33 * Internal.syncD eventsF i + 33 * Internal.syncD events
          i +
        -- Its whistleblower credits on C's run weigh 30 `Q`, and its two bands there 10 `Q`.
        30 * (Q * Internal.whistC tailC highC i) + 10 * (Q * Internal.bandC tailC highC i) +
        10 * (Q * Internal.bandX fin highC i) +
        -- If R has its exit by `fin`'s epoch, its shared sync and consolidation credits weigh 33.
        33 * (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.syncCr eventsF i else 0) +
        33 * (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.consAmt eventsF i else 0) +
        -- In that case its bands of due entries at the horizon `high` weigh 10 `Q`.
        10 * (Q * (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.bandX fin high i else 0)) +
        -- Its gain unit, induced leak, debit band and, in that case, sync band weigh 10 `Q`.
        10 * (Q * (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events
          eventsF i +
          Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
          Internal.bandR (eventsF ++ events) i +
          if (pinTerms config pulled anc fin).exitBeforeFin i = true then
            (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0)) +
        -- Its proposer credits over `pre` weigh 33, and its sync credits in `eventsP` 10 `Q`.
        33 * Internal.propN pre highC i + 10 * (Q * Internal.syncCr eventsP i) +
        -- If C's run charges its departure, its whistleblower credits over `pre` weigh 30 `Q`.
        30 * (Q * (if ∃ c ∈ tailC.departureCharges, c.index = i then Internal.whistC pre highC i
          else 0)) +
        -- In that case, a band for any credit over `pre` or in `eventsP` weighs 10 `Q`.
        10 * (Q * (if ∃ c ∈ tailC.departureCharges, c.index = i then
          (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP
            i then
            preset.upwardBand else 0) else 0)) := by
  -- The slack's credits pay at eleven tenths of three, the shares' rate.
  have quotient : 30 ≤ Q := hQ ▸ h.facts.whistleblower fork
  -- Each source of the key's slack brings a band, which pays the rounding of its floor.
  have up := h.bands.2
  have incBig := h.facts.incrementSize
  have unit : 4 ≤ (pinTerms config pulled anc fin).unitGain := by
    have finalized := UInt64.le_iff_toNat_le.mp h.finalized
    have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
    have depth : (pinTerms config pulled anc fin).depth =
        (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
    have unitEq : (pinTerms config pulled anc fin).unitGain =
        (pinTerms config pulled anc fin).depth * ((pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat + 2) := rfl
    have product := Nat.mul_le_mul (show 2 ≤ (pinTerms config pulled anc fin).depth by omega)
      (Nat.le_add_left 2 ((pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat))
    omega
  obtain ⟨inSlashed, inside⟩ := Finset.mem_filter.mp member
  obtain ⟨-, unslashedS, -⟩ := Finset.mem_filter.mp inSlashed
  have small := inside.trans_le h.splitIndexable
  have replayedF' := Internal.replay_at_pulled pulled fromFin high endEpoch (Internal.Setting.called
      h)
    replayedF
  -- the credits that the slack reads, and the bands that they bring
  obtain ⟨grossP, grossW, grossS, hbC, consBand⟩ :=
    credit_band_bounds h fromFin replayedF' tailC highC endEpochC replayedC small
  -- The deposits of the key are those of its epoch passes and, before Electra, of its blocks.
  obtain ⟨-, credits⟩ := Internal.creditScan_bounds ∅ UInt64.toNat
    (fun s => decide (s = .deposits)) (fun s => decide (s = .deposits)) highC (fun _ => 0) tailC
    replayedC (fun e _ _ => by simp)
  have dep := credits .altair (fun s => decide (s = .deposits))
    (Or.inl fun _ covered => covered) (Or.inl fun _ covered => covered) h.altair i
  have scans := Internal.creditScan_or (fun s => decide (s = .deposits))
    (fun s => decide (s = .deposits)) (fun s => decide (s = .deposits)) (fun _ => false)
    (fun _ => false) (fun s => decide (s = .deposits)) (fun s => by simp) (fun s => by simp)
    (fun s => by simp) (fun s => by simp) i highC tailC
  have topUpEq : Internal.topUpScan tailC highC i = Internal.creditScan
      (fun s => decide (s = .deposits)) (fun _ => false) i highC tailC := rfl
  have deposits := Internal.depPreAt_le_scan tailC highC replayedC i
  have bandXZero : ∀ hh, Internal.bandX fin hh i = 0 ∨ preset.upwardBand ≤ Internal.bandX fin hh i
    := by
    intro hh
    unfold Internal.bandX
    rcases Nat.eq_zero_or_pos (Internal.dueAt fin hh {(UInt64.ofNat i : ValidatorIndex)}) with zero
      | pos
    · exact .inl (by rw [zero, Nat.mul_zero])
    · exact .inr (Nat.le_mul_of_pos_right _ pos)
  have hbX : (Internal.bandX fin highC i = 0 ∧ Internal.consAmt eventsC i = 0) ∨
      preset.upwardBand ≤ Internal.bandX fin highC i := by
    rcases bandXZero highC with zero | big
    · rcases consBand with none | big
      · exact .inl ⟨zero, none⟩
      · exact .inr big
    · exact .inr big
  have hbXh : (Internal.bandX fin high i = 0 ∧ Internal.consAmt eventsF i = 0) ∨
      preset.upwardBand ≤ Internal.bandX fin high i := by
    rcases bandXZero high with zero | big
    · rcases Nat.eq_zero_or_pos (Internal.consAmt eventsF i) with none | pos
      · exact .inl ⟨zero, none⟩
      · exact .inr (band_of_consolidation h fromFin replayedF' tail high endEpoch (by omega)
          replayed small (by omega))
    · exact .inr big
  have hbR : (Internal.syncD eventsF i + Internal.syncD events i = 0 ∧ Internal.bandR (eventsF ++
    events) i = 0 ∧
        (Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i = 0 ∨
          0 < Internal.slashW (pinTerms config pulled anc fin) i)) ∨
      Internal.bandR (eventsF ++ events) i =
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 := by
    have induced : Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i = 0 ∨
        0 < Internal.syncD eventsF i + Internal.syncD events i ∨
        0 < Internal.slashW (pinTerms config pulled anc fin) i := by
      rcases Nat.eq_zero_or_pos
          (Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i) with zero |
            pos
      · exact .inl zero
      · exact .inr (induced_debited h tail high endEpoch replayed fromFin replayedF inside
          unslashedS pos)
    rw [Internal.bandR_eq]
    simp only [List.map_append, List.sum_append]
    unfold Internal.syncD at induced ⊢
    split_ifs <;> omega
  have huK : (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i =
    0 ∧
        (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
          (pinTerms config pulled anc fin).unitGain else 0) = 0) ∨
      Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i =
        (pinTerms config pulled anc fin).unitGain := by
    unfold Internal.unitK Internal.flowCredit
    split_ifs <;> omega
  have hSW : (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
        (pinTerms config pulled anc fin).unitGain else 0) ≤
      Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i := by
    unfold Internal.unitK Internal.flowCredit
    split_ifs <;> omega
  -- The slashing's units are one gain unit for each increment that it drops.
  have hSWk : (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
        (pinTerms config pulled anc fin).slashUnits * (pinTerms config pulled anc fin).unitGain
        else 0) ≤
      (pinTerms config pulled anc fin).slashUnits *
        Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i := by
    split_ifs at hSW ⊢ with pos
    · exact Nat.mul_le_mul_left _ hSW
    · exact Nat.zero_le _
  have hk : 30 * (pinTerms config pulled anc fin).slashUnits ≤ Q := by
    rw [Internal.slashUnits_eq, hQ]
    exact h.facts.whistleSlash fork
  have huSF : (Internal.syncCr eventsF i = 0 ∧
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) = 0) ∨
      (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) = preset.upwardBand := by
    split_ifs <;> omega
  have hb5 : (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i =
    0 ∧
        (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i
          then
          preset.upwardBand else 0) = 0) ∨
      (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i
        then
        preset.upwardBand else 0) = preset.upwardBand := by
    split_ifs <;> omega
  -- the terms of a key that exited by the finalized state
  have hE : ((if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.syncCr eventsF i else 0) = Internal.syncCr eventsF i ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.consAmt eventsF i else 0) = Internal.consAmt eventsF i ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.bandX fin high i else 0) = Internal.bandX fin high i ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) =
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX
            fin high i +
            (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) =
          (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX
            fin high i +
            (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0)) ∨
      ((if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.syncCr eventsF i else 0) = 0 ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.consAmt eventsF i else 0) = 0 ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          Internal.bandX fin high i else 0) = 0 ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) = 0 ∧
        (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX
            fin high i +
            (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) = 0) := by
    by_cases e : (pinTerms config pulled anc fin).exitBeforeFin i = true
    · left
      simp only [e, ↓reduceIte, and_self]
    · right
      simp only [e, Bool.false_eq_true, ↓reduceIte, and_self]
  -- the terms of a key not active at C that R neither slashes nor exits, which is charged
  have hD : ((if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i else 0)
          =
          Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i ∧
        (if ∃ c ∈ tailC.departureCharges, c.index = i then Internal.whistC pre highC i else 0) =
          Internal.whistC pre highC i ∧
        (if ∃ c ∈ tailC.departureCharges, c.index = i then
          (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP
            i then
            preset.upwardBand else 0) else 0) =
          (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP
            i then
            preset.upwardBand else 0)) ∨
      (if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i else 0)
          = 0 := by
    by_cases d : ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
        ¬ PinTerms.exitedSlashable anc pulled i = true ∧
        ¬ isActiveAt counted (getCurrentEpoch counted) i = true
    · have charged := newlySlashed_inactive_charged h fromFin tail tailC member d.1 d.2.1 d.2.2
      exact .inl ⟨ite_eq_left d, ite_eq_left charged, ite_eq_left charged⟩
    · exact .inr (ite_eq_right d)
  obtain ⟨SB, hSB⟩ : ∃ SB, SB = Internal.bandC tailC highC i + Internal.bandX fin highC i +
      (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i +
        Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
        Internal.bandR (eventsF ++ events) i +
        if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) +
      (if (pinTerms config pulled anc fin).exitBeforeFin i = true then Internal.bandX fin high i
        else 0) +
      (if ∃ c ∈ tailC.departureCharges, c.index = i then
        (if 0 < Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i
          then
          preset.upwardBand else 0) else 0) := ⟨_, rfl⟩
  unfold Internal.whistleSlack Internal.whistleSlackBase
  have big : (11 * (Internal.propN tailC highC i + Internal.depPreAt tailC highC eventsC i +
    Internal.whistC tailC highC i +
        Internal.syncCr eventsC i + Internal.consAmt eventsC i + Internal.syncD eventsF i +
          Internal.syncD events i) + 9) / 10 +
      Internal.bandC tailC highC i + Internal.bandX fin highC i + Internal.bandR (eventsF ++ events)
        i +
      Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i +
      Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
      (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
        (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX
          fin high i +
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) +
      (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
        (pinTerms config pulled anc fin).slashUnits *
          (pinTerms config pulled anc fin).unitGain else 0) +
      (if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i else 0)
          = 0 ∨ 4 ≤ SB := by
    by_cases h4 : 4 ≤ SB
    · exact .inr h4
    · left
      have hup4 : 4 ≤ preset.upwardBand := by
        have := h.bands.1
        omega
      have hbC0 := hbC.resolve_left (fun h1 => by omega)
      have hsync0 : Internal.syncCr eventsC i = 0 := grossS.resolve_right (fun h1 => by omega)
      have hbX0 := hbX.resolve_right (fun h1 => by omega)
      have hbR0 := hbR.resolve_right (fun h1 => by omega)
      have huK0 := huK.resolve_right (fun h1 => by omega)
      have hE0 : (if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (11 * (Internal.syncCr eventsF i + Internal.consAmt eventsF i) + 9) / 10 + Internal.bandX
            fin high i +
            (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) = 0 := by
        rcases hE with ⟨hE1, hE2, hE3, hE4, hE5⟩ | ⟨_, _, _, _, hE5⟩
        · have hbXh0 := hbXh.resolve_right (fun h1 => by omega)
          have huSF0 := huSF.resolve_right (fun h1 => by omega)
          omega
        · exact hE5
      have hD0 : (if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
            ¬ PinTerms.exitedSlashable anc pulled i = true ∧
            ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
          Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i
            else 0) = 0 := by
        rcases hD with ⟨hD1, _, hD3⟩ | hD0
        · have hb50 := hb5.resolve_right (fun h1 => by omega)
          omega
        · exact hD0
      have hp0 : Internal.propN tailC highC i = 0 := by omega
      have hw0 : Internal.whistC tailC highC i = 0 := by omega
      have hd0 : Internal.depPreAt tailC highC eventsC i = 0 := by omega
      -- A key with no slashing penalty and no sync debit induces no leak.
      have ind0 : Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i = 0 :=
        hbR0.2.2.resolve_right fun pos => by
          rw [ite_eq_left pos] at huK0
          omega
      have slash0 : ¬ 0 < Internal.slashW (pinTerms config pulled anc fin) i := fun pos => by
        rw [ite_eq_left pos] at huK0
        omega
      rw [hp0, hd0, hw0, hsync0, hbX0.2, hbC0.2, hbX0.1, hbR0.2.1, huK0.1, ind0,
        ite_eq_right slash0, hE0, hD0]
      have hds0 : Internal.syncD eventsF i + Internal.syncD events i = 0 := hbR0.1
      omega
  -- The helper's variables are read off the goal and the hypotheses above.
  exact newlySlashed_key_round_arith Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    SB quotient hk hSWk hSB
    (by
      rcases hE with ⟨h1, h2, h3, h4, h5⟩ | h0
      · exact .inl (by rw [h1, h2, h3, h4, h5])
      · exact .inr h0)
    (hD.imp (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) id) big

/-- The newly slashed keys' shares pay the slack and the rounding of their rewards. -/
private theorem whistle_slack_newlySlashed
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The run `pre` goes from a state `b` to the split, and `eventsP` is any list of events.
    {b : BeaconState preset fork}
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩) (eventsP : List (BalanceEvent preset)) :
    -- Three times the capped reads of the split's keys that C slashes are at most the terms below.
    3 * (∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size)),
        min (whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
          (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i)
          (drawCap preset fork) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      -- Each key of the split's registry that both C and R slash is read at its bound.
      3 * (∑ i ∈ ((Internal.slashedOnC split counted).filter
          (fun i => i < split.validators.data.size)).filter
          (fun i => (pinTerms config pulled anc fin).slashedRB i = true),
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- Each such key that R leaves unslashed and exiting by its next epoch is read at its bound.
        ∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size)).filter
          (fun i => PinTerms.exitedSlashable anc pulled i = true),
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- Each other such key active at C and outside the next sum is read at its bound.
        ∑ i ∈ ((((Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size)).filter
            (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
              ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
            (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).filter
            (fun i => ¬ ((pinTerms config pulled anc fin).tight = false ∧
              ((pinTerms config pulled anc fin).lateB i = true ∨
                (pinTerms config pulled anc fin).pendingRB i = true))),
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- Each such key active at C, and late or pending at R outside the tight window, is too.
        ∑ i ∈ ((((Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size)).filter
            (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
              ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
            (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).filter
            (fun i => (pinTerms config pulled anc fin).tight = false ∧
              ((pinTerms config pulled anc fin).lateB i = true ∨
                (pinTerms config pulled anc fin).pendingRB i = true)),
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
        -- Each other such key not active at C is read at its charge and its rise after it.
        3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter
            (fun i => i < split.validators.data.size)).filter
            (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
              ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
            (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true),
          (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
        -- Three times the keys' own whistleblower credits on C's run come on top.
        3 * (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size),
          Internal.whistC tailC highC i) +
        -- The slack that the registry bound adds comes on top.
        (Internal.wShare preset fork ((∑ v ∈ newlySlashed pulled counted split, Internal.propN tailC
          highC v.toNat) +
            ∑ v ∈ newlySlashed pulled counted split,
              Internal.depPreAt tailC highC eventsC v.toNat) +
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.syncCr
            eventsC v.toNat) +
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt
            eventsC v.toNat) +
          Internal.wShare preset fork
            (∑ v ∈ newlySlashed pulled counted split, (Internal.syncD eventsF v.toNat +
              Internal.syncD events v.toNat)) +
          (∑ v ∈ newlySlashed pulled counted split, Internal.bandC tailC highC v.toNat) +
          (∑ v ∈ newlySlashed pulled counted split, Internal.bandX fin highC v.toNat) +
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, Internal.syncCr eventsF
              v.toNat) +
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true,
              Internal.consAmt eventsF v.toNat) +
          (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true,
              Internal.bandX fin high v.toNat) : ℕ) +
        (∑ v ∈ newlySlashed pulled counted split,
          (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF
            v.toNat +
            Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) v.toNat +
            Internal.bandR (eventsF ++ events) v.toNat +
            if (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true then
              (if 0 < Internal.syncCr eventsF v.toNat then preset.upwardBand else 0) else 0) : ℕ) +
        Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.propN pre
          highC v.toNat) +
        (∑ v ∈ newlySlashed pulled counted split, Internal.syncCr eventsP v.toNat) +
        3 * (∑ v ∈ chargedNewlySlashed pulled counted split tailC, Internal.whistC pre highC
            v.toNat)
          +
        (∑ v ∈ chargedNewlySlashed pulled counted split tailC,
          if 0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat +
            Internal.syncCr eventsP v.toNat then
            preset.upwardBand else 0) := by
  -- The slashing credits of the slack are the keys' own.
  --
  -- The aggregate reward bound subtracts those credits.
  --
  -- The unit, the induced leak and the bands of the slack are paid unscaled.
  --
  -- Its credits are paid by the shares, with a tenth for their gains.
  --
  -- Each credited key has an upward band, which pays the rounding of its floor.
  have quotient := h.facts.whistleblower fork
  have pos : 0 < (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by omega
  -- each key is read at its group's bound, with the ceiling of its slack
  obtain ⟨base, hbase⟩ : ∃ base : ℕ → ℕ, ∀ i, base i =
      if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
      else Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ, ∀ i, X i =
      Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC high
        eventsC
        eventsF events fin i +
      (if ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true ∧
          ¬ isActiveAt counted (getCurrentEpoch counted) i = true then
        Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i else 0)
          := ⟨_, fun _ => rfl⟩
  have floorKey : ∀ i ∈ (Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size),
      3 * (min (whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
          (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i)
          (drawCap preset fork) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      3 * base i + 3 * ((X i + (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) := by
    intro i member
    rw [hbase, hX]
    by_cases hD : ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
        ¬ PinTerms.exitedSlashable anc pulled i = true ∧
        ¬ isActiveAt counted (getCurrentEpoch counted) i = true
    · -- the key is charged, and read at its charge
      obtain ⟨c, inRun, index⟩ := newlySlashed_inactive_charged h fromFin tail tailC member hD.1
          hD.2.1 hD.2.2
      have any : (tailC.departureCharges.any fun c => c.index == i) = true :=
        List.any_eq_true.mpr ⟨c, inRun, by simp [index]⟩
      have read : whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
          (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i ≤
          (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) +
            (Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail)
              highC high
              eventsC eventsF events fin i +
              (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP
                i)) := by
        unfold whistleRead
        rw [ite_eq_left ⟨hD.2.2, any⟩]
        exact (min_le_right _ _).trans (by omega)
      rw [ite_eq_left hD, ite_eq_left hD]
      have down := Nat.div_le_div_right
        (c := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
        ((min_le_left _ (drawCap preset fork)).trans read)
      have split := floor_add_ceil_le (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i)
        (Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
          high
          eventsC eventsF events fin i +
          (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i)) _
            pos
      omega
    · -- the key is read at its bound and its slack
      have read : whistleRead (pinTerms config pulled anc fin) pulled anc counted tailC
          (fromFin.append tail) pre highC high eventsC eventsF events eventsP fin i ≤
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i := by
        unfold whistleRead
        split
        · exact min_le_left _ _
        · exact le_rfl
      rw [ite_eq_right hD, ite_eq_right hD, Nat.add_zero]
      have down := Nat.div_le_div_right
        (c := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
        ((min_le_left _ (drawCap preset fork)).trans read)
      have split := floor_add_ceil_le (Internal.whistleEnv (pinTerms config pulled anc fin) pulled
        anc fin i)
        (Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
          high
          eventsC eventsF events fin i) _ pos
      omega
  have floors := Finset.sum_le_sum floorKey
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at floors
  -- the bounds of the keys are the sums of the groups
  have apart : ∀ i ∈ (Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size),
      (pinTerms config pulled anc fin).slashedRB i = true →
        ¬ PinTerms.exitedSlashable anc pulled i = true := by
    intro i _ rb es
    rw [Internal.slashedRB_eq] at rb
    unfold PinTerms.exitedSlashable at es
    cases f : pulled.validators.data[i]? with
    | none => simp [f] at rb
    | some w => simp [f] at rb es; simp [rb.1] at es
  have splitThree : ∀ (S : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
      (∀ i ∈ S, p i → ¬ q i) → ∀ f : ℕ → ℕ, ∑ i ∈ S, f i = ∑ i ∈ S.filter p, f i +
        ∑ i ∈ S.filter q, f i + ∑ i ∈ S.filter (fun i => ¬ p i ∧ ¬ q i), f i := by
    intro S p q _ _ disjoint f
    rw [← Finset.sum_filter_add_sum_filter_not S p, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun i => ¬ p i)) q, Finset.filter_filter,
      Finset.filter_filter]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, -, hq⟩
      exact ⟨hi, hq⟩
    · rintro ⟨hi, hq⟩
      exact ⟨hi, fun hp => disjoint i hi hp hq, hq⟩
  have three := splitThree
    ((Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size))
    (fun i => (pinTerms config pulled anc fin).slashedRB i = true)
    (fun i => PinTerms.exitedSlashable anc pulled i = true) apart base
  have g1 : ∑ i ∈ ((Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)).filter
        (fun i => (pinTerms config pulled anc fin).slashedRB i = true), base i =
      ∑ i ∈ ((Internal.slashedOnC split counted).filter
        (fun i => i < split.validators.data.size)).filter
          (fun i => (pinTerms config pulled anc fin).slashedRB i = true),
        Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat :=
    Finset.sum_congr rfl fun i m => by
      rw [hbase, ite_eq_right fun hD => hD.1 (Finset.mem_filter.mp m).2]
  have g2 : ∑ i ∈ ((Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)).filter
        (fun i => PinTerms.exitedSlashable anc pulled i = true), base i =
      ∑ i ∈ ((Internal.slashedOnC split counted).filter
        (fun i => i < split.validators.data.size)).filter
          (fun i => PinTerms.exitedSlashable anc pulled i = true),
        Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat :=
    Finset.sum_congr rfl fun i m => by
      rw [hbase, ite_eq_right fun hD => hD.2.1 (Finset.mem_filter.mp m).2]
  have y := (Finset.sum_filter_add_sum_filter_not (((Internal.slashedOnC split counted).filter
    (fun i => i < split.validators.data.size)).filter
      (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
        ¬ PinTerms.exitedSlashable anc pulled i = true))
    (fun i => isActiveAt counted (getCurrentEpoch counted) i = true) base).symm
  have g3 := Finset.sum_congr rfl fun i (m : i ∈ (((Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)).filter
        (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
      (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)) => show base i =
        Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat by
      rw [hbase, ite_eq_right fun hD => hD.2.2 (Finset.mem_filter.mp m).2]
  have g4 := Finset.sum_congr rfl fun i (m : i ∈ (((Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)).filter
        (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
      (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true)) => show base i =
        (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat by
      obtain ⟨inY, inactive⟩ := Finset.mem_filter.mp m
      obtain ⟨-, both⟩ := Finset.mem_filter.mp inY
      rw [hbase, ite_eq_left ⟨both.1, both.2, inactive⟩]
  have g5 := (Finset.sum_filter_add_sum_filter_not ((((Internal.slashedOnC split counted).filter
    (fun i => i < split.validators.data.size)).filter
      (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
        ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
      (fun i => isActiveAt counted (getCurrentEpoch counted) i = true))
    (fun i => (pinTerms config pulled anc fin).tight = false ∧
      ((pinTerms config pulled anc fin).lateB i = true ∨
        (pinTerms config pulled anc fin).pendingRB i = true))
    (fun i => Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)).symm
  have part := congrArg
    (fun x => 10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat * (3 * x))
    ((three.trans (by rw [g1, g2, y, g3, g4, g5])) : _ = _)
  -- the rounding of the keys is within the shares and bands
  have rounds := Finset.sum_le_sum fun i (m : i ∈ (Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size)) => by
    have one := newlySlashed_key_round h tail high endEpoch replayed fromFin replayedF
        tailC highC
        endEpochC
      replayedC pre eventsP _ rfl m
    rw [← hX i] at one
    exact one
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at rounds
  -- the sums over the newly slashed keys are sums over the positions
  have fEBF (f : ℕ → ℕ) : ∑ v ∈ newlySlashed pulled counted split with
      (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, f v.toNat =
      ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
        if (pinTerms config pulled anc fin).exitBeforeFin i = true then f i else 0 :=
    (sum_newlySlashed_filter_positions h (fun i => (pinTerms config pulled anc fin).exitBeforeFin i
        = true)
      f).trans (Finset.sum_filter _ _)
  have fCharged (f : ℕ → ℕ) : ∑ v ∈ chargedNewlySlashed pulled counted split tailC, f v.toNat =
      ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
        if ∃ c ∈ tailC.departureCharges, c.index = i then f i else 0 :=
    (sum_newlySlashed_filter_positions h (fun i => ∃ c ∈ tailC.departureCharges, c.index = i)
        f).trans
      (Finset.sum_filter _ _)
  rw [fEBF (fun i => Internal.syncCr eventsF i), fEBF (fun i => Internal.consAmt eventsF i),
    fEBF (fun i => Internal.bandX fin high i), fCharged (fun i => Internal.whistC pre highC i),
    fCharged (fun i => if 0 < Internal.propN pre highC i + Internal.whistC pre highC i +
      Internal.syncCr eventsP i then
      preset.upwardBand else 0),
    sum_newlySlashed_positions h (fun i => Internal.propN tailC highC i),
    sum_newlySlashed_positions h (fun i => Internal.depPreAt tailC highC eventsC i),
    sum_newlySlashed_positions h (fun i => Internal.syncCr eventsC i), sum_newlySlashed_positions h
        (fun i =>
      Internal.consAmt eventsC i),
    sum_newlySlashed_positions h (fun i => Internal.syncD eventsF i + Internal.syncD events i),
    sum_newlySlashed_positions h (fun i => Internal.bandC tailC highC i),
    sum_newlySlashed_positions h (fun i => Internal.bandX fin highC i),
    sum_newlySlashed_positions h (fun i => Internal.unitK (pinTerms config pulled anc fin) tailC
        highC eventsC
      events
      eventsF i + Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
      Internal.bandR (eventsF ++ events) i + if (pinTerms config pulled anc fin).exitBeforeFin i =
        true then
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0),
    sum_newlySlashed_positions h (fun i => Internal.propN pre highC i), sum_newlySlashed_positions h
        (fun i =>
      Internal.syncCr eventsP i)]
  simp only [Finset.sum_add_distrib]
  refine Nat.le_of_mul_le_mul_left
    (c := 10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ?_ (by omega)
  have scaled := Nat.mul_le_mul_left
    (10 * (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) floors
  have s1 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.propN tailC highC i +
    ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.depPreAt tailC highC eventsC i)
  have s2 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.syncCr eventsC i)
  have s3 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.consAmt eventsC i)
  have s4 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.syncD eventsF i +
    ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.syncD events i)
  have s5 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then Internal.syncCr eventsF i else
        0)
  have s6 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then Internal.consAmt eventsF i
        else 0)
  have s7 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size),
      Internal.propN pre highC i)
  linarith

/-- The largest representable epoch is reserved for keys without an assigned exit. -/
theorem exitEpoch_toNat_lt_of_ne_far {epoch : Epoch} (assigned : epoch ≠ FAR_FUTURE_EPOCH) :
    epoch.toNat < 2 ^ 64 - 1 := by
  have bound := epoch.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have ne := mt UInt64.toNat_inj.mp assigned
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key that C's run creates and slashes gets at most its proposer and consolidation credits. -/
private theorem created_credC_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The key `i` is beyond the registry of the split.
    {i : ℕ} (created : ¬ i < split.validators.data.size)
    -- The key is slashed at the counted state.
    (slashedC : (counted.validators.data[i]?.map (·.slashed)).getD false = true) :
    -- Its credits on C's run are at most its proposer, deposit-bound and consolidation credits.
    Internal.credC tailC highC i ≤ Internal.propN tailC highC i +
      -- The bound adds its deposits while not slashed, or before Electra its capped block deposits.
      Internal.depPreAt tailC highC eventsC i + Internal.consAmt eventsC i := by
  -- The run charges the key at the step that sets its exit, and its deposits stop there.
  --
  -- The consolidation credits that the run scans are among those of its events.
  --
  -- From Electra the key gets at most its deposits before its exit.
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨wc, foundC⟩ : ∃ wc, counted.validators.data[i]? = some wc := by
    cases f : counted.validators.data[i]? with
    | none => simp [f] at slashedC
    | some w => exact ⟨w, rfl⟩
  -- Before Electra a block deposit credits a key even after its slashing, so all of them count.
  by_cases electra : .pectra ≤ fork
  swap
  · -- Before Electra no epoch pass credits a deposit.
    -- So the credits are the proposer credits, the cut block deposits and the consolidations.
    have zero := Internal.slotDeposit_zero_pre h.genesis (shared.append fromFin) tailC
      (Nat.lt_of_not_le electra) (Internal.Setting.delay h) i highC
    have below := (Array.getElem?_eq_some_iff.mp foundC).1.trans_le
      h.countedIndexable
    obtain ⟨v, rfl⟩ : ∃ v : ValidatorIndex, v.toNat = i :=
      ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' below⟩
    have consAll := Internal.scan_le_events (fun s => decide (s = .consolidations))
      (fun s => decide (s = .consolidations)) (· = .consolidations) (by intro s; simp) tailC highC v
      replayedC
    beta_reduce at consAll zero
    rw [Internal.credC_split, Internal.credN_split,
      Internal.depPreAt_pre tailC (Nat.lt_of_not_le electra)]
    unfold Internal.consAmt
    omega
  have markedC : wc.slashed = true := by simpa [foundC] using slashedC
  -- A slashed key has its exit set, so the key is unslashed before the step that sets it.
  have assignedC := run_slashed_exit_assigned ((shared.append fromFin).append tailC) h.genesis
    h.caps (Internal.Setting.delay h) i wc foundC markedC
  obtain ⟨c, inRun, index, -⟩ := Internal.Run.charge_of_exit tailC
      h.beforePq i
    (fun v found => absurd (Array.getElem?_eq_some_iff.mp found).1 created) wc foundC assignedC
  have late := DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable tailC
    (.inl (h.beforePq))
    (Run.steps_indexable tailC h.countedIndexable) c inRun
  simp only at late
  obtain ⟨a, b, pre, step, post, site, u, w, foundA, foundB, unset, set, -, epochW⟩ :=
    tailC.departure_charge_site c inRun
  rw [index] at foundA foundB
  subst site
  have aFork : a.fork = fork :=
    Internal.fork_eq_of_run pre ((Run.nil.snoc step).append post) (Nat.le_refl _)
  have aElectra : .pectra ≤ a.fork := by rw [aFork]; exact electra
  have aEpoch : (getCurrentEpoch a.state).toNat ≤ highC + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
      ((Run.nil.snoc step).append post).chainSteps)) endEpochC
  -- the key is unslashed at the step that sets its exit
  have cleanA : u.slashed = false := by
    cases s : u.slashed
    · rfl
    · exact absurd unset (run_slashed_exit_assigned ((shared.append fromFin).append pre)
        h.genesis h.caps (Internal.Setting.delay h) i u foundA s)
  -- the events of C's run are those before the step and those from it
  obtain ⟨e1, replayed1⟩ := pre.balanceEvents_ok_any_fork highC
  obtain ⟨eS, replayedS⟩ := ((Run.nil.snoc step).append post).balanceEvents_ok_any_fork highC
  have whole := balanceEvents_append pre ((Run.nil.snoc step).append post) highC replayed1
    replayedS
  rw [← pre.snoc_append_eq step post, replayedC] at whole
  obtain rfl := Except.ok.inj whole
  have insideC := (Array.getElem?_eq_some_iff.mp foundC).1
  have below := insideC.trans_le h.countedIndexable
  obtain ⟨v, rfl⟩ : ∃ v : ValidatorIndex, v.toNat = i :=
    ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' below⟩
  have insideA := (Array.getElem?_eq_some_iff.mp foundA).1
  -- from the step on, the key is exited and not withdrawable through C
  have exited := Internal.exitEpoch_toNat_lt_of_ne_far set
  have held : (getCurrentEpoch counted).toNat < w.withdrawableEpoch.toNat := by
    have delay := (((shared.append fromFin).append pre).snoc step).exit_withdrawable_delay
      h.genesis (absurd · <| Nat.not_le_of_lt <| Nat.lt_of_le_of_lt
        (fork_le_of_chainSteps post.chainSteps) (h.beforePq)) v.toNat w foundB set
    have shallow := h.shallow
    have near := h.near
    have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
    have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    simp only at finSplit
    omega
  have zeroS := Internal.Run.charge_deposit_credit_zero
    ((shared.append (fromFin.append pre)).invariant h.genesis.invariant) step post
    (h.beforePq) aElectra highC replayedS v.toNat insideA w
    foundB exited held.le
  have cleanPre := Internal.prefix_deposits_clean h electra pre
    (by rw [aFork]; exact h.beforePq) highC replayed1 v
      (by simp [foundA,
      cleanA])
  have depFirst := Internal.deposits_le_depPre e1 v.toNat cleanPre
  have scanPre := Internal.scan_le_events (fun _ => false) (fun s => decide (s = .deposits))
    (· = .deposits) (by intro s; simp) pre highC v replayed1
  have scanRest := Internal.scan_le_events (fun _ => false) (fun s => decide (s = .deposits))
    (· = .deposits) (by intro s; simp) ((Run.nil.snoc step).append post) highC v replayedS
  have consAll := Internal.scan_le_events (fun s => decide (s = .consolidations))
    (fun s => decide (s = .consolidations)) (· = .consolidations) (by intro s; simp)
    ((pre.snoc step).append post) highC v replayedC
  have depSplit := Internal.creditScan_append (fun _ => false) (fun s => decide (s = .deposits))
    v.toNat
    highC pre ((Run.nil.snoc step).append post)
  rw [← pre.snoc_append_eq step post] at depSplit
  have depMono : Internal.depPre e1 v.toNat ≤ Internal.depPre (e1 ++ eS) v.toNat := by
    unfold Internal.depPre
    simp only [List.filter_append, List.map_append, List.sum_append]
    omega
  beta_reduce at scanPre scanRest consAll
  rw [Internal.credC_split, Internal.credN_split, Internal.topUpC_of_electra _ electra,
    Internal.depPreAt_of_electra _ electra]
  unfold Internal.consAmt
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- One created slashed key's reward is within its charge, shares and bands, at ten quotients. -/
private theorem createdSlashed_key_round
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The number `Q` is the whistleblower reward quotient of the fork.
    (Q : ℕ) (hQ : Q = (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) {i : ℕ}
    -- The key `i` is beyond the split's registry, and slashed at C.
    (member : i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i <
        split.validators.data.size)) :
    -- Ten `Q` times three times the key's capped bound over `Q`, rounded down, is bounded.
    10 * Q * (if isActiveAt counted (getCurrentEpoch counted) i = true then
        -- A key active at C reads the ceiling of a created key, cut at the largest cap.
        3 * (min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC i)
          (drawCap preset fork) / Q)
      -- Another key reads its charge and what that charge adds, cut at the largest cap.
      else 3 * (min (Internal.chargeAmt tailC i + whistleExtra (pinTerms config pulled anc fin)
        tailC highC
          eventsC i) (drawCap preset fork) / Q)) ≤
      -- A key not active at C adds three times its charge, band and gains over `Q`, at 10 `Q`.
      10 * Q * (if isActiveAt counted (getCurrentEpoch counted) i = true then 0
        else 3 * ((Internal.chargeAmt tailC i + preset.upwardBand + (pinTerms config pulled anc
          fin).depth *
          (pinTerms config pulled anc fin).gainRateMax) / Q)) +
        -- Its proposer, deposit-bound, sync and consolidation credits on C's run weigh 33.
        33 * Internal.propN tailC highC i + 33 * Internal.depPreAt tailC highC eventsC i +
        33 * Internal.syncCr eventsC i + 33 * Internal.consAmt eventsC i +
        -- Its whistleblower credits on C's run weigh 30 `Q`.
        30 * (Q * Internal.whistC tailC highC i) +
        -- Its credit band and its bands of due entries at `fin` weigh 10 `Q`.
        10 * (Q * Internal.bandC tailC highC i) + 10 * (Q * Internal.bandX fin highC i) +
        -- A key active at C adds the largest cap at a high gain rate, else a gain unit, at 10 `Q`.
        10 * (Q * (if isActiveAt counted (getCurrentEpoch counted) i = true then
          (if (pinTerms config pulled anc fin).gainHigh = true then drawCap preset fork
          else (pinTerms config pulled anc fin).unitGain) else 0)) := by
  -- The active key uses the cap or credit bound, and the exited key uses its charge and credits.
  obtain ⟨fromFin⟩ := h.fromFin
  have quotient : 30 ≤ Q := hQ ▸ h.facts.whistleblower fork
  have pos : 0 < Q := by omega
  have up := h.bands.2
  have incBig := h.facts.incrementSize
  have below := (Internal.PinPresetFacts.below h.facts)
  obtain ⟨inSlashed, created⟩ := Finset.mem_filter.mp member
  obtain ⟨-, -, slashedC⟩ := Finset.mem_filter.mp inSlashed
  have insideC : i < counted.validators.data.size := by
    cases f : counted.validators.data[i]? with
    | none => simp [f] at slashedC
    | some w => exact (Array.getElem?_eq_some_iff.mp f).1
  have small := insideC.trans_le h.countedIndexable
  obtain ⟨eventsF, replayedF⟩ := fromFin.balanceEvents_ok_any_fork (getCurrentEpoch pulled).toNat
  -- the credits of the key and their bands
  have cred := created_credC_le h tailC highC endEpochC replayedC created slashedC
  obtain ⟨grossP, grossW, grossS, hbC, hbX⟩ :=
    credit_band_bounds h fromFin replayedF tailC highC endEpochC replayedC small
  -- The credits of a slashed created key are its proposer credits, deposits and consolidations.
  have splitC := Internal.credC_split tailC highC i
  have splitN := Internal.credN_split tailC highC i
  -- The cut block deposits are at most the uncut ones, which the band reads.
  have topUp : Internal.topUpC tailC highC i ≤ Internal.topUpScan tailC highC i :=
    Nat.min_le_left _ _
  obtain ⟨v, rfl⟩ : ∃ v : ValidatorIndex, v.toNat = i :=
    ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' small⟩
  have consScan := Internal.scan_le_events (fun s => decide (s = .consolidations))
    (fun s => decide (s = .consolidations)) (· = .consolidations) (by intro s; simp) tailC highC v
    replayedC
  beta_reduce at consScan
  have consEq : Internal.consAmt eventsC v.toNat =
      ((eventsC.filter fun e => e.source = .consolidations).map (Internal.keyCredit v.toNat)).sum :=
        rfl
  have pWT := Nat.mul_le_mul_right (Internal.whistC tailC highC v.toNat) (show 2 ≤ Q by omega)
  have pC := Nat.mul_le_mul_right (Internal.bandC tailC highC v.toNat) quotient
  have pX := Nat.mul_le_mul_right (Internal.bandX fin highC v.toNat) quotient
  by_cases active : isActiveAt counted (getCurrentEpoch counted) v.toNat = true
  · rw [ite_eq_left active, ite_eq_left active, ite_eq_left active]
    -- a key active at C has the band of its creation
    obtain ⟨wv, foundV, activeV⟩ := isActiveAt_eq_true_iff.mp active
    have activated : ∃ w, counted.validators.data[v.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch counted :=
      ⟨wv, foundV, Consensus.Internal.assigned_of_active activeV,
        activationLe_of_active activeV⟩
    have band := Internal.created_band h fromFin (getCurrentEpoch pulled).toNat (by omega)
        replayedF
        tailC
      highC endEpochC replayedC activated (by omega)
    have floorMin := Nat.div_mul_le_self
      (min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC v.toNat)
        (drawCap preset fork)) Q
    have minLe := min_le_left (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC
      v.toNat) (drawCap preset fork)
    have minMax := min_le_right (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC
      v.toNat) (drawCap preset fork)
    have e : 10 * Q * (3 * (min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC
        v.toNat) (drawCap preset fork) / Q)) =
        30 * (min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC v.toNat)
          (drawCap preset fork) / Q * Q) := by ring
    rw [e]
    by_cases high : (pinTerms config pulled anc fin).gainHigh = true
    · rw [ite_eq_left high]
      have ceilHigh : createdCeil (pinTerms config pulled anc fin) tailC highC eventsC v.toNat =
          drawCap preset fork := by
        simp only [createdCeil, high, ↓reduceIte]
      have pM := Nat.mul_le_mul_right (drawCap preset fork) (show 3 ≤ Q by omega)
      omega
    · rw [ite_eq_right high]
      have lowGain : (pinTerms config pulled anc fin).gainHigh = false := by simpa using high
      -- off the high rate, the gains of the credits are within a tenth of them
      have wide := wide_of_lowGain h lowGain
      have tenth := Internal.gain_tenth preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        WEIGHT_DENOMINATOR.toNat
        (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum (pinTerms config pulled anc fin).perIncrement
        (pinTerms config pulled anc fin).depth (Internal.credC tailC highC v.toNat +
          Internal.whistC tailC highC v.toNat + Internal.syncCr eventsC v.toNat) wide
      rw [Nat.mul_assoc (11 * (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC
        v.toNat +
          Internal.syncCr eventsC v.toNat) /
          (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat))] at tenth
      have ceilEq : createdCeil (pinTerms config pulled anc fin) tailC highC eventsC v.toNat =
          Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat + Internal.syncCr
            eventsC v.toNat +
            (pinTerms config pulled anc fin).depth *
              (11 * (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat +
                  Internal.syncCr eventsC v.toNat) / (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
                    *
                ((pinTerms config pulled anc fin).perIncrement *
                  (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) / WEIGHT_DENOMINATOR.toNat) +
            (pinTerms config pulled anc fin).depth *
              ((pinTerms config pulled anc fin).perIncrement *
                (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat + 2) +
            preset.downwardBand := by
        unfold createdCeil
        simp only [lowGain, Bool.false_eq_true, ↓reduceIte]
      have unitEq : (pinTerms config pulled anc fin).unitGain =
          (pinTerms config pulled anc fin).depth *
            ((pinTerms config pulled anc fin).perIncrement *
              (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat + 2) := rfl
      have pU := Nat.mul_le_mul_right (pinTerms config pulled anc fin).unitGain
        (show 3 ≤ Q by omega)
      omega
  · rw [ite_eq_right active, ite_eq_right active, ite_eq_right active]
    -- a key that has exited is read at its charge and its credits
    have extra : Internal.chargeAmt tailC v.toNat + whistleExtra (pinTerms config pulled anc fin)
      tailC
        highC eventsC v.toNat = (Internal.chargeAmt tailC v.toNat + preset.upwardBand +
          (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) +
        (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat + Internal.syncCr
          eventsC v.toNat) := by
      unfold whistleExtra
      omega
    have mn := Nat.div_le_div_right (c := Q)
      ((min_le_left _ (drawCap preset fork)).trans (le_of_eq extra))
    have fl := floor_add_ceil_le (Internal.chargeAmt tailC v.toNat + preset.upwardBand +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax)
      (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat + Internal.syncCr
        eventsC v.toNat) Q pos
    have mul := Nat.mul_le_mul_left (10 * Q) (Nat.mul_le_mul_left 3 (mn.trans fl))
    have dist : 10 * Q * (3 * ((Internal.chargeAmt tailC v.toNat + preset.upwardBand +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) / Q +
        (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat + Internal.syncCr
          eventsC v.toNat + Q - 1) /
          Q)) =
        10 * Q * (3 * ((Internal.chargeAmt tailC v.toNat + preset.upwardBand +
          (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) /
            Q)) +
        10 * Q * (3 * ((Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat +
          Internal.syncCr eventsC v.toNat + Q - 1) / Q)) := by ring
    have hc := ceil_round (Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat
      +
      Internal.syncCr eventsC v.toNat) Q pos
    -- credits bring a band of at least four
    have big : Internal.credC tailC highC v.toNat + Internal.whistC tailC highC v.toNat +
      Internal.syncCr eventsC v.toNat = 0 ∨
        preset.upwardBand ≤ Internal.bandC tailC highC v.toNat + Internal.bandX fin highC v.toNat :=
          by
      omega
    rcases big with zero | four
    · omega
    · have pB := Nat.mul_le_mul_left Q four
      have pUp := Nat.mul_le_mul_left Q (show 4 ≤ preset.upwardBand by omega)
      rw [Nat.mul_add] at pB
      omega

/-- The created slashed keys' shares pay the slack and the rounding of their rewards. -/
private theorem whistle_slack_createdSlashed
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- A created key active at C is charged for its credits and their gains, or at the largest cap.
    3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
        split.validators.data.size)).filter (fun i => isActiveAt counted (getCurrentEpoch counted) i
        = true)), min (createdCeil (pinTerms config pulled anc fin) tailC highC eventsC i)
        (drawCap preset fork) / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
      -- A created key that has exited is read at its charge and its credits.
      3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter (fun i => ¬ isActiveAt counted (getCurrentEpoch
          counted) i = true)), min (Internal.chargeAmt tailC i + whistleExtra (pinTerms config
            pulled anc
          fin) tailC highC eventsC i)
        (drawCap preset fork) / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      -- An exited created key is read at its charge, a band and its gains at the largest rate.
      3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter (fun i => ¬ isActiveAt counted (getCurrentEpoch
          counted) i = true)), (Internal.chargeAmt tailC i + preset.upwardBand + (pinTerms config
            pulled anc
          fin).depth * (pinTerms config pulled anc fin).gainRateMax) / (parameters preset
          fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
        -- Three times the created keys' own whistleblower credits on C's run come on top.
        3 * (∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
            split.validators.data.size)),
            Internal.whistC tailC highC i) +
        -- A created key's credits are paid by the shares, with a tenth for their gains.
        (Internal.wShare preset fork ((∑ v ∈ createdSlashed counted split, Internal.propN tailC
            highC
          v.toNat) +
            ∑ v ∈ createdSlashed counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
          Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.syncCr eventsC
            v.toNat) +
          Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC
            v.toNat) +
          -- Each credited key has an upward band, which pays the rounding of its floor.
          (∑ v ∈ createdSlashed counted split, Internal.bandC tailC highC v.toNat) +
          (∑ v ∈ createdSlashed counted split, Internal.bandX fin highC v.toNat) : ℕ) +
        -- Its unit, or its largest cap at a high rate, is paid for each active key.
        ((createdSlashed counted split).filter fun v => isActiveAt counted (getCurrentEpoch counted)
          v.toNat =
          true).card * (if (pinTerms config pulled anc fin).gainHigh = true then drawCap preset fork
            else (pinTerms config pulled anc fin).unitGain) := by
  -- The credits of a slashed created key are its proposer credits.
  --
  -- They are also its deposits before the slashing and its consolidations.
  have quotient := h.facts.whistleblower fork
  have pos : 0 < (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by omega
  -- each created slashed key is within its charge, its shares and its bands
  have rounds := Finset.sum_le_sum fun i (m : i ∈ (Internal.slashedOnC split counted).filter
      (fun i => ¬ i < split.validators.data.size)) =>
    createdSlashed_key_round h tailC highC endEpochC replayedC _ rfl m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at rounds
  -- the two groups of the created keys are the keys active at C and the others
  have active (f g : ℕ → ℕ) : ∑ i ∈ (Internal.slashedOnC split counted).filter
      (fun i => ¬ i < split.validators.data.size),
        (if isActiveAt counted (getCurrentEpoch counted) i = true then f i else g i) =
      ∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter
        (fun i => isActiveAt counted (getCurrentEpoch counted) i = true), f i +
      ∑ i ∈ ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter
        (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true), g i :=
    Finset.sum_ite _ _
  simp only [active, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero] at rounds
  simp only [← Finset.mul_sum] at rounds
  -- the units of the keys active at C are those of the active created slashed keys
  have cap := sum_createdSlashed_positions h (fun i => if isActiveAt counted (getCurrentEpoch
      counted) i = true
    then 1 else 0)
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, Nat.mul_one, Nat.mul_one] at cap
  have units : ∑ i ∈ ((Internal.slashedOnC split counted).filter
      (fun i => ¬ i < split.validators.data.size)).filter
        (fun i => isActiveAt counted (getCurrentEpoch counted) i = true),
        (if (pinTerms config pulled anc fin).gainHigh = true then drawCap preset fork
        else (pinTerms config pulled anc fin).unitGain) =
      ((createdSlashed counted split).filter fun v => isActiveAt counted (getCurrentEpoch counted)
        v.toNat =
        true).card * (if (pinTerms config pulled anc fin).gainHigh = true then drawCap preset fork
        else (pinTerms config pulled anc fin).unitGain) := by
    rw [Finset.sum_const, smul_eq_mul, cap]
  rw [units] at rounds
  rw [sum_createdSlashed_positions h (fun i => Internal.propN tailC highC i),
      sum_createdSlashed_positions h (fun i =>
      Internal.depPreAt tailC highC eventsC i),
    sum_createdSlashed_positions h (fun i => Internal.syncCr eventsC i),
    sum_createdSlashed_positions h (fun i => Internal.consAmt eventsC i),
        sum_createdSlashed_positions h (fun i =>
      Internal.bandC tailC highC i), sum_createdSlashed_positions h (fun i => Internal.bandX fin
          highC i)]
  refine Nat.le_of_mul_le_mul_left (c := 10 *
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ?_ (by omega)
  have s1 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
      Internal.propN tailC highC i +
    ∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
      Internal.depPreAt tailC highC eventsC i)
  have s2 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
      Internal.syncCr eventsC i)
  have s3 := share_ge (preset := preset) (fork := fork) pos
    (∑ i ∈ (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size),
      Internal.consAmt eventsC i)
  linarith

/-- A charge on C's run of a key not active at C is due by C's epoch. -/
private theorem charge_due
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {i : ℕ}
    -- The key `i` is not active at the epoch of the counted state.
    (inactive : ¬ isActiveAt counted (getCurrentEpoch counted) i = true)
    -- The charge `c` is a departure charge of C's run.
    {c : DepartureCharge} (member : c ∈ tailC.departureCharges)
    -- The charge is for the key `i`.
    (index : c.index = i) :
    -- As for every charge of the run, its epoch is after the split's epoch and the seed lookahead.
    (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch ∧
      -- Its epoch is at most the epoch of the counted state.
      c.epoch ≤ (getCurrentEpoch counted).toNat ∧
      -- At the counted state, the key's activation epoch is at most R's epoch.
      ∀ wC, counted.validators.data[i]? = some wC →
        wC.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat := by
  -- The key is activated at the step that starts its exit, so it is inactive at C only by its exit.
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨stop, chosen⟩ := Internal.stop_of_charge fromFin tailC member index
  have selected := stop.selected
  rw [chosen] at selected
  obtain ⟨-, -, -, next, step, remaining, -, inStep, v, w, atStop, atNext, unset, assigned, -⟩ :=
    selected
  have stopAltair : .altair ≤ stop.state.fork :=
    Nat.le_trans h.altair (fork_le_of_chainSteps stop.pre.chainSteps)
  have activated := step.chainStep.exit_assigned_activated stopAltair
    (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps remaining.chainSteps)
      (h.beforePq))) atStop atNext unset assigned
  have activatedNat := UInt64.le_iff_toNat_le.mp activated
  have toCounted := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps stop.post.chainSteps)
  simp only at toCounted
  -- That step is a seed lookahead before the charge's epoch, so the activation is by R's epoch.
  have stepLow := DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable
    (Run.nil.snoc step) (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps remaining.chainSteps)
      (h.beforePq)))
    (Run.steps_indexable (Run.nil.snoc step)
      ((registryGrows_of_chainSteps remaining.chainSteps).trans h.countedIndexable)) c
    (by simpa [Run.departureCharges] using inStep)
  obtain ⟨last, located, kept⟩ :=
    (stop.post.registryLifecycle (.inl (h.beforePq))).validators i v atStop
  have below := getCurrentEpoch_succ_lt_farFuture h.twoSlots stop.state.state
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have sameActivation := kept.activationEpoch (fun same => by
    rw [same] at activatedNat
    omega)
  obtain ⟨wC, foundC, -, epochC⟩ := Run.departure_charge_exit tailC c member
    (.inl (h.beforePq))
  rw [index] at foundC
  obtain rfl : last = wC := Option.some.inj (located.symm.trans foundC)
  have notActive : isActiveValidator last (getCurrentEpoch counted) = false := by
    cases now : isActiveValidator last (getCurrentEpoch counted)
    · rfl
    · exact absurd (isActiveAt_eq_true_iff.mpr ⟨last, located, now⟩) inactive
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at notActive
  have due : c.epoch ≤ (getCurrentEpoch counted).toNat := by
    rw [← epochC]
    rcases notActive with late | exited
    · exact absurd (UInt64.le_iff_toNat_le.mpr (by rw [sameActivation]; omega)) late
    · exact Nat.le_of_not_lt fun lt => exited (UInt64.lt_iff_toNat_lt.mpr lt)
  refine ⟨DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable tailC
    (.inl (h.beforePq))
    (Run.steps_indexable tailC h.countedIndexable) c member, due,
    fun wC' found => ?_⟩
  obtain rfl : wC' = last := Option.some.inj (found.symm.trans located)
  have near := h.near
  have lookahead : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := h.window
  rw [sameActivation]
  omega

/-- Positions charged on C's run that are not active at C pay at most the window, and are few.

Each such position holds a validator at C, so it is a validator index.

Its charge is due by C's epoch, and it is activated by R's epoch.
-/
private theorem charged_window (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (T : Finset ℕ)
    (keys : ∀ i ∈ T, ¬ isActiveAt counted (getCurrentEpoch counted) i = true ∧
      ∃ c ∈ tailC.departureCharges, c.index = i) :
    ∑ i ∈ T, Internal.chargeAmt tailC i ≤ (pinTerms config pulled anc fin).queueWindow ∧
      T.card ≤ (pinTerms config pulled anc fin).queueKeys := by
  classical
  have small : ∀ i ∈ T, i < 2 ^ 64 := by
    intro i member
    obtain ⟨-, c, inRun, index⟩ := keys i member
    obtain ⟨w, found, -⟩ :=
      Run.departure_charge_exit tailC c inRun (.inl (h.beforePq))
    rw [index] at found
    exact (Array.getElem?_eq_some_iff.mp found).1.trans_le
      h.countedIndexable
  have injective : Set.InjOn (fun i => (UInt64.ofNat i : ValidatorIndex)) T :=
    fun a ha b hb same => by
      have := congrArg UInt64.toNat same
      rwa [UInt64.toNat_ofNat_of_lt' (small a ha), UInt64.toNat_ofNat_of_lt' (small b hb)] at this
  have back : ∀ v ∈ T.image (fun i => (UInt64.ofNat i : ValidatorIndex)), v.toNat ∈ T ∧
      ¬ isActiveAt counted (getCurrentEpoch counted) v.toNat = true ∧
      ∃ c ∈ tailC.departureCharges, c.index = v.toNat := by
    intro v member
    obtain ⟨i, inT, rfl⟩ := Finset.mem_image.mp member
    rw [UInt64.toNat_ofNat_of_lt' (small i inT)]
    exact ⟨inT, keys i inT⟩
  have image : ∑ v ∈ T.image (fun i => (UInt64.ofNat i : ValidatorIndex)),
      Internal.chargeAmt tailC v.toNat = ∑ i ∈ T, Internal.chargeAmt tailC i :=
    Internal.sum_image_ofNat T small (Internal.chargeAmt tailC)
  refine ⟨image ▸ Internal.charge_amounts_le_queueWindow h tailC _ fun v member => ?_, ?_⟩
  · obtain ⟨-, inactive, c, inRun, index⟩ := back v member
    exact ⟨c, inRun, index, (charge_due h tailC inactive inRun index).2.1⟩
  · rw [← Finset.card_image_of_injOn injective]
    refine Internal.charged_count_of h tailC _ fun v member => ?_
    obtain ⟨-, inactive, c, inRun, index⟩ := back v member
    exact ⟨(charge_due h tailC inactive inRun index).2.2,
      fun d dRun dIndex => (charge_due h tailC inactive dRun dIndex).2.1, c, inRun, index⟩

/-- The reward reserve covers keys that R exits, with a queue allowance for newly created keys. -/
private theorem whistle_exited
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ) :
    -- A key of the split's registry that C slashes counts here under one more condition.
    3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size)).filter
        -- It is unslashed at R, exits by R's next epoch, and is not withdrawable by finality.
        (fun i => PinTerms.exitedSlashable anc pulled i = true)),
          -- It is read at the largest of balance and rise, exit bound, finalized balance and cap.
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i
            / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
      -- Take a key of the split's registry that C slashes and that is none of those.
      3 * (∑ i ∈ ((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter
          -- It is not slashed at R, and it is not a slashable exit of R.
          (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
            ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
          -- It is not active at the epoch of the counted state.
          (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true)),
          -- It pays its charge and its rise after it, from the window.
          (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) +
      -- A created key that has exited by C pays its charge from the window.
      3 * (∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
          split.validators.data.size)).filter (fun i => ¬ isActiveAt counted (getCurrentEpoch
          counted) i = true)), (Internal.chargeAmt tailC i + preset.upwardBand + (pinTerms config
            pulled anc
          fin).depth * (pinTerms config pulled anc fin).gainRateMax) / (parameters preset
          fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      -- The reserve gives each key the queues can exit a rounding band and the largest-rate gains.
      (pinTerms config pulled anc fin).reserveW := by
  classical
  set G := preset.upwardBand + (pinTerms config pulled anc fin).depth *
    (pinTerms config pulled anc fin).gainRateMax with hG
  set W := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat with hW
  set S1 := ((Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size)).filter
    (fun i => PinTerms.exitedSlashable anc pulled i = true) with hS1
  set S2 := (((Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size)).filter
    -- It is not slashed at R, and it is not a slashable exit of R.
    (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
      ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
    -- It is not active at the epoch of the counted state.
    (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true) with hS2
  set S3 := ((Internal.slashedOnC split counted).filter (fun i => ¬ i <
      split.validators.data.size)).filter
    (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true) with hS3
  set P := (pinTerms config pulled anc fin).positions.filter
    (PinTerms.exitedSlashable anc pulled · = true)
  have reserveEq : (pinTerms config pulled anc fin).reserveW =
      3 * (∑ i ∈ P, (if .pectra ≤ fork then
          max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i))
          else max (max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i)))
              (PinTerms.capAt ⟨fork, pulled⟩ i)) +
        (if (pinTerms config pulled anc fin).tight = true then 0 else
          (pinTerms config pulled anc fin).queueWindow +
            (pinTerms config pulled anc fin).queueKeys * G)) / W := rfl
  -- the keys that `exitedSlashable` marks are its terms
  have group1 : ∑ i ∈ S1, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i ≤
      ∑ i ∈ P, (if .pectra ≤ fork then
          max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i))
          else max (max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i)))
              (PinTerms.capAt ⟨fork, pulled⟩ i)) := by
    have term : ∀ i ∈ S1, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i =
        if .pectra ≤ fork then
          max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i))
          else max (max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
            (max ((pinTerms config pulled anc fin).bF i) (balanceAt fin i)))
              (PinTerms.capAt ⟨fork, pulled⟩ i) := by
      intro i member
      have exited := (Finset.mem_filter.mp member).2
      have marked := of_decide_eq_true exited
      have notRB : ¬ (pinTerms config pulled anc fin).slashedRB i = true := by
        rw [Internal.slashedRB_eq]
        simp only [decide_eq_true_eq, not_and]
        intro slashed
        rw [marked.1] at slashed
        exact absurd slashed Bool.false_ne_true
      rw [Internal.whistleEnv, ite_eq_right_of_eq_false _ _ (eq_false notRB),
        ite_eq_left_of_eq_true _ _ (eq_true exited), PinTerms.exitedCap]
      by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte, Nat.max_zero]
      · simp only [electra, exited, ↓reduceIte]
    rw [Finset.sum_congr rfl term]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    have marked := of_decide_eq_true (Finset.mem_filter.mp member).2
    obtain ⟨w, found⟩ := Internal.validator_of_flag (state := pulled) (Or.inl marked.2.2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
        (Finset.mem_filter.mp member).2⟩
  -- the keys charged on C's run, of the split's registry or created on it
  have createdCharged : ∀ i ∈ S3, ∃ c ∈ tailC.departureCharges, c.index = i := by
    intro i member
    obtain ⟨⟨slashedC, created⟩, -⟩ := Finset.mem_filter.mp member |>.imp_left Finset.mem_filter.mp
    obtain ⟨-, flags⟩ := Finset.mem_filter.mp slashedC
    cases foundC : counted.validators.data[i]? with
    | none => simp [foundC] at flags
    | some w =>
      have marked : w.slashed = true := by simpa [foundC] using flags.2
      have assigned := (Internal.CapStep.run tailC h.caps).1.appended
        (Internal.Setting.delay h) i w (Nat.le_of_not_lt created) foundC marked
      obtain ⟨c, inRun, index, -⟩ := Internal.Run.charge_of_exit tailC
          h.beforePq i
        (fun v found => absurd (Array.getElem?_eq_some_iff.mp found).1 created) w foundC assigned
      exact ⟨c, inRun, index⟩
  set T2 := S2.filter fun i => ∃ c ∈ tailC.departureCharges, c.index = i with hT2
  have dropUncharged : ∑ i ∈ S2, (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) =
      ∑ i ∈ T2, (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) := by
    rw [hT2, Finset.sum_filter (p := fun i => ∃ c ∈ tailC.departureCharges, c.index = i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with charged
    · rfl
    · rw [Internal.chargeAmt_eq_zero tailC charged,
        Internal.riseQ_eq_zero tailC highC i fun c member same => charged ⟨c, member, same⟩]
      rfl
  have inT : ∀ i ∈ T2 ∪ S3, ¬ isActiveAt counted (getCurrentEpoch counted) i = true ∧
      ∃ c ∈ tailC.departureCharges, c.index = i := by
    intro i member
    rcases Finset.mem_union.mp member with inT2 | inS3
    · obtain ⟨inS2, charged⟩ := Finset.mem_filter.mp inT2
      exact ⟨(Finset.mem_filter.mp inS2).2, charged⟩
    · exact ⟨(Finset.mem_filter.mp inS3).2, createdCharged i inS3⟩
  have apart : Disjoint T2 S3 := by
    refine Finset.disjoint_left.mpr fun i one two => ?_
    have small := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp one).1).1).1).2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp two).1).2 small
  have queued : ∑ i ∈ T2, (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) +
      ∑ i ∈ S3, (Internal.chargeAmt tailC i + preset.upwardBand +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) ≤
      (if (pinTerms config pulled anc fin).tight = true then 0 else
        (pinTerms config pulled anc fin).queueWindow +
          (pinTerms config pulled anc fin).queueKeys * G) := by
    by_cases tight : (pinTerms config pulled anc fin).tight = true
    · -- tight: no charge of the run is due by C's epoch
      have empty : T2 ∪ S3 = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i member => ?_
        obtain ⟨inactive, c, inRun, index⟩ := inT i member
        have bounds := charge_due h tailC inactive inRun index
        have depthBound := (Internal.tight_iff config pulled anc fin).mp tight
        have finalized := UInt64.le_iff_toNat_le.mp h.finalized
        have near := h.near
        omega
      have none2 : T2 = ∅ := Finset.subset_empty.mp (empty ▸ Finset.subset_union_left)
      have none3 : S3 = ∅ := Finset.subset_empty.mp (empty ▸ Finset.subset_union_right)
      simp [none2, none3, tight]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false tight)]
      have rises : ∀ i ∈ T2, Internal.riseQ tailC highC i ≤ G := fun i _ => by
        rw [hG]
        exact Internal.riseQ_le h tailC highC i
      obtain ⟨window, count⟩ := charged_window h tailC (T2 ∪ S3) inT
      rw [Finset.sum_union apart] at window
      rw [Finset.card_union_of_disjoint apart] at count
      have riseSum : ∑ i ∈ T2, Internal.riseQ tailC highC i ≤ T2.card * G := by
        simpa using Finset.sum_le_card_nsmul T2 _ G rises
      have rewrite3 : ∑ i ∈ S3, (Internal.chargeAmt tailC i + preset.upwardBand +
          (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) =
          ∑ i ∈ S3, Internal.chargeAmt tailC i + S3.card * G := by
        rw [hG, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [Finset.sum_add_distrib, rewrite3]
      have times := Nat.mul_le_mul_right G count
      rw [Nat.add_mul] at times
      omega
  have floors := DirectSafety.Apriori.Internal.sum_div_le S1
    (Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin) W
  have floors2 := DirectSafety.Apriori.Internal.sum_div_le S2
    (fun i => Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) W
  have floors3 := DirectSafety.Apriori.Internal.sum_div_le S3
    (fun i => Internal.chargeAmt tailC i + preset.upwardBand +
      (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) W
  rw [reserveEq]
  generalize ∑ i ∈ S1, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i = a
    at floors group1
  generalize ∑ i ∈ S2, (Internal.chargeAmt tailC i + Internal.riseQ tailC highC i) = b
    at floors2 dropUncharged
  generalize ∑ i ∈ S3, (Internal.chargeAmt tailC i + preset.upwardBand +
    (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).gainRateMax) = c
    at floors3 queued
  have total : 3 * (a / W) + 3 * (b / W) + 3 * (c / W) ≤ 3 * (a + b + c) / W := by
    calc 3 * (a / W) + 3 * (b / W) + 3 * (c / W) = 3 * (a / W + b / W + c / W) := by ring
      _ ≤ 3 * ((a + b + c) / W) := Nat.mul_le_mul_left 3
          ((Nat.add_le_add Nat.div_add_div_le_add_div (Nat.le_refl _)).trans
            Nat.div_add_div_le_add_div)
      _ ≤ 3 * (a + b + c) / W := Nat.mul_div_le_mul_div_assoc 3 (a + b + c) W
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 floors)
    (Nat.mul_le_mul_left 3 floors2)) (Nat.mul_le_mul_left 3 floors3)) (total.trans ?_)
  exact Nat.div_le_div_right (Nat.mul_le_mul_left 3 (by omega))

/-- A key active at C has no exit by the finalized epoch at R, so it has no early-exit balance.

Such an exit is already set at the finalized state, which would leave the key inactive at C. -/
private theorem bF_zero_of_active (h : Setting config checks g split fin pulled anc counted V)
    {i : ℕ} (active : isActiveAt counted (getCurrentEpoch counted) i = true) :
    (pinTerms config pulled anc fin).bF i = 0 := by
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨tailC⟩ := h.toCounted
  have stays : (pinTerms config pulled anc fin).exitBeforeFin i = false := by
    show (pulled.validators.data[i]?).any
      (fun v => decide (v.exitEpoch.toNat ≤ (getCurrentEpoch fin).toNat)) = false
    cases found : pulled.validators.data[i]? with
    | none => rfl
    | some w =>
      simp only [Option.any_some, decide_eq_false_iff_not]
      intro exited
      obtain ⟨w0, foundFin, kept⟩ := Internal.exit_kept_of_le_fin h found exited
      have inactive := Internal.inactive_of_exited h.twoSlots (fromFin.append tailC)
        h.caps foundFin
        (by rw [kept]; exact exited)
      simp only at inactive
      rw [inactive] at active
      exact Bool.false_ne_true active
  show (if (pinTerms config pulled anc fin).exitBeforeFin i = true then _ else 0) = 0
  rw [stays]
  rfl

/-- Three rewards at a bound above an aligned bound cost at most the excess more.

The excess is zero or an increment, since both bounds are whole numbers of increments.

An excess below an increment could raise the quotient's floor by one.

Three rewards weigh that more than the excess itself. -/
private theorem floor_excess {E V r Q inc : ℕ} (quotient : 30 ≤ Q) (big : 4 ≤ inc)
    (alignedE : E % inc = 0) (alignedV : V % inc = 0) (within : V ≤ E + r) :
    3 * (max E V / Q) ≤ 3 * (E / Q) + r := by
  by_cases le : V ≤ E
  · rw [max_eq_left le]
    omega
  · have lt : E < V := Nat.lt_of_not_le le
    rw [max_eq_right lt.le]
    have gap := add_le_of_lt_of_aligned alignedV alignedE lt
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have sum : (E + x) / Q ≤ E / Q + x / Q + 1 := by
      rw [Nat.add_div (by omega)]
      split_ifs <;> omega
    have small : x / Q ≤ x / 30 := Nat.div_le_div_left quotient (by norm_num)
    omega

/-- The balance of a key at R with its rise is a whole number of increments. -/
private theorem pulledBalance_rise_aligned
    (h : Setting config checks g split fin pulled anc counted V)
    (i : ℕ) :
    (balanceAt pulled i + (pinTerms config pulled anc fin).rise i) %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  obtain ⟨-, alignedMax⟩ := Internal.cap_values_aligned h.aligned
  obtain ⟨alignedR, alignedFin⟩ := Internal.balances_aligned h i
  have fill : ∀ X : ℕ, X % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
      (balanceAt pulled i + (X - balanceAt pulled i)) %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := fun X aligned => by
    rcases le_total (balanceAt pulled i) X with le | le
    · rw [Nat.add_sub_of_le le]
      exact aligned
    · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero]
      exact alignedR
  by_cases kept : (pinTerms config pulled anc fin).keptArm i = true
  · have capAligned : (pinTerms config pulled anc fin).capFor i %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
      rw [Internal.capFor_eq]
      split
      · exact Internal.capAt_aligned h.aligned i
      · exact alignedMax
    rw [Internal.rise_kept config pulled anc fin i rfl kept]
    exact fill _ (Internal.min_max_aligned capAligned (Internal.min_max_aligned
      (Internal.round_aligned _ _)
      (Internal.min_max_aligned alignedFin (Internal.round_aligned _ _)).2).1).1
  · rw [Internal.rise_of_notKept h i kept]
    exact fill _ alignedMax

/-- A key charged to the flagged-key budget is slashable at R. -/
private theorem free_slashable
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The key `i` is in the split's registry.
    {i : ℕ} (inside : i < split.validators.data.size)
    -- The key `i` fits a 64-bit index.
    (below : i < 2 ^ 64)
    -- The key is unslashed at the split.
    (unslashedS : (split.validators.data[i]?.map (·.slashed)).getD false = false)
    -- The key is slashed at C.
    (slashedC : (counted.validators.data[i]?.map (·.slashed)).getD false = true)
    -- R's branch does not slash the key, so it is not charged as slashed.
    (notSlashedR : ¬ (pinTerms config pulled anc fin).slashedRB i = true)
    -- The key is active at the epoch of the counted state.
    (active : isActiveAt counted (getCurrentEpoch counted) i = true)
    -- The reserve is tight, or the key is neither late nor pending at R, so not charged as such.
    (notLate : ¬ ((pinTerms config pulled anc fin).tight = false ∧
      ((pinTerms config pulled anc fin).lateB i = true ∨
        (pinTerms config pulled anc fin).pendingRB i = true))) :
    -- It is in R's registry and unslashed there.
    ∃ w, pulled.validators.data[i]? = some w ∧ w.slashed = false ∧
      -- It is activated by R's next epoch.
      w.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 ∧
      -- It is not yet withdrawable at the finalized epoch.
      anc.finalizedCheckpoint.epoch.toNat < w.withdrawableEpoch.toNat := by
  classical
  obtain ⟨rp⟩ := h.toPulled
  have finSplit := UInt64.le_iff_toNat_le.mp h.finalized
  have near := h.near
  have roundTrip : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' below
  have oldFound := Array.getElem?_eq_getElem inside
  have oldUnslashed : split.validators.data[i].slashed = false := by
    simpa [oldFound] using unslashedS
  obtain ⟨w, foundR, -⟩ :=
    (rp.registryLifecycle (.inl (h.beforePq))).validators i _ oldFound
  have unslashedR : w.slashed = false := by
    by_contra slashed
    exact notSlashedR (Internal.slashedRB_of_newly_slashed h oldFound foundR oldUnslashed
      (by simpa using slashed))
  have activated : w.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
    by_contra late
    by_cases tight : (pinTerms config pulled anc fin).tight = true
    · have bound := (Internal.tight_iff config pulled anc fin).mp tight
      have memberAC : (UInt64.ofNat i : ValidatorIndex) ∈ countedActiveVoters counted := by
        simpa [countedActiveVoters, activeVoters] using mem_getActiveValidatorIndices_of_isActiveAt
          (by rw [roundTrip]; exact active)
      have le := Internal.activation_le_of_active h (by omega) memberAC (by rw [roundTrip]; exact
        foundR)
      omega
    · have loose : (pinTerms config pulled anc fin).tight = false := by simpa using tight
      have deep := mt (Internal.tight_iff config pulled anc fin).mpr tight
      exact notLate ⟨loose, Internal.late_or_pending h foundR (by omega) (by omega)⟩
  have settled : anc.finalizedCheckpoint.epoch.toNat < w.withdrawableEpoch.toNat := by
    by_contra waited
    cases foundC : counted.validators.data[i]? with
    | none => simp [foundC] at slashedC
    | some u =>
      simp only [foundC, Option.map_some, Option.getD_some] at slashedC
      exact activeNewlySlashed_unwithdrawn h oldFound foundR foundC oldUnslashed slashedC
          unslashedR
        (by omega)
  exact ⟨w, foundR, unslashedR, activated, settled⟩

/-- The reward bound charges the key as flagged or through its stake at C and seat debits. -/
private theorem free_key
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The epoch of the pulled state is at most `high + 1`.
    (high : ℕ) (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The key `v` is in the split's registry.
    (v : ValidatorIndex) (inside : v.toNat < split.validators.data.size)
    -- The key is unslashed at the split.
    (unslashedS : (split.validators.data[v.toNat]?.map (·.slashed)).getD false = false)
    -- The key is slashed at C.
    (slashedC : (counted.validators.data[v.toNat]?.map (·.slashed)).getD false = true)
    -- R's branch does not slash the key.
    (notSlashedR : ¬ (pinTerms config pulled anc fin).slashedRB v.toNat = true)
    -- At R, the key is not an unslashed key that exits by the next epoch and is still slashable.
    (notExited : ¬ PinTerms.exitedSlashable anc pulled v.toNat = true)
    -- The key is active at the epoch of the counted state.
    (active : isActiveAt counted (getCurrentEpoch counted) v.toNat = true)
    -- The reserve is tight, or the key is neither late nor pending at R, so not charged as such.
    (notLate : ¬ ((pinTerms config pulled anc fin).tight = false ∧
      ((pinTerms config pulled anc fin).lateB v.toNat = true ∨
        (pinTerms config pulled anc fin).pendingRB v.toNat = true)))
    -- The exit guard of the key's run from the finalized block holds along the run.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, counted⟩),
      -- The step lies on the shared run followed by C's run.
      (before.snoc step).append after = fromFin.append tailC → ∀ w,
      -- The key's validator after the step is `w`.
      n.state.validators.data[v.toNat]? = some w →
      -- The exit epoch of `w` is more than one epoch after R's epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch before the step is more than one after R's epoch.
        ∀ u, m.state.validators.data[v.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat)) :
    -- Three times the key's reward at its bound is at most the sum of the parts below.
    3 * (Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin v.toNat / (parameters
      preset
        fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      -- If the floor test fails, the flagged-key charge pays the reward at the reserve's ceiling.
      (if 2 * ((pinTerms config pulled anc fin).lowEB v.toNat - max
          ((pinTerms config pulled anc fin).ebUp v.toNat)
          (max (balanceAt fin v.toNat) ((pinTerms config pulled anc fin).base0 v.toNat) +
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / (parameters preset
              fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) <
          3 * ((pinTerms config pulled anc fin).ebUp v.toNat / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) then
        3 * ((pinTerms config pulled anc fin).ebUp v.toNat / (parameters preset
          fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) else 0) +
      -- Twice the key's balance at C and its rise allowance for the excess are always added.
      (((pinTerms config pulled anc fin).rise v.toNat + 2 * balanceAt counted v.toNat) +
        -- The bound also adds twice the key's seat debits on both runs.
        2 * Internal.syncD eventsF v.toNat + 2 * Internal.syncD eventsC v.toNat) := by
  classical
  have below : v.toNat < 2 ^ 64 := v.toNat_lt
  obtain ⟨w, foundR, -, -, -⟩ := free_slashable h inside below unslashedS slashedC
      notSlashedR
    active notLate
  have bound := bF_zero_of_active h active
  -- the bound of the key is `ebUp` or its balance and rise
  have env : Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin v.toNat =
      max ((pinTerms config pulled anc fin).ebUp v.toNat)
        (balanceAt pulled v.toNat + (pinTerms config pulled anc fin).rise v.toNat) := by
    unfold Internal.whistleEnv
    rw [ite_eq_right_of_eq_false _ _ (eq_false notSlashedR),
      ite_eq_right_of_eq_false _ _ (eq_false notExited),
      ite_eq_right_of_eq_false _ _ (eq_false notLate), bound]
    exact max_zero _
  have excess := floor_excess (r := (pinTerms config pulled anc fin).rise v.toNat)
    (h.facts.whistleblower fork) (by have := h.facts.incrementSize; omega)
    (Internal.ebUp_aligned h v.toNat)
    (pulledBalance_rise_aligned h v.toNat)
    (by
      obtain ⟨t, ht⟩ : ∃ t, (pinTerms config pulled anc fin).ebUp v.toNat =
          max (max (balanceAt pulled v.toNat) (balanceAt fin v.toNat))
            (min (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) v.toNat)
              (t - t % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) :=
        ⟨_, Internal.ebUp_eq config pulled anc fin v.toNat _ rfl⟩
      have := le_trans (le_max_left _ _) (le_max_left _ _) |>.trans ht.ge
      omega)
  rw [env]
  split_ifs with flag
  · omega
  · have floorLe : (pinTerms config pulled anc fin).lowEB v.toNat - max
        ((pinTerms config pulled anc fin).ebUp v.toNat)
        (max (balanceAt fin v.toNat) ((pinTerms config pulled anc fin).base0 v.toNat) +
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / (parameters preset
            fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
        balanceAt counted v.toNat + Internal.syncD eventsF v.toNat + Internal.syncD eventsC v.toNat
          := by
      cases foundFin : fin.validators.data[v.toNat]? with
      | none =>
        have zero : balanceAt fin v.toNat = 0 := by simp [balanceAt, foundFin]
        have : (pinTerms config pulled anc fin).lowEB v.toNat = 0 := by
          rw [Internal.lowEB_unfold, zero]
          simp
        rw [this, Nat.zero_sub]
        exact Nat.zero_le _
      | some val =>
        have unslashedFin : val.slashed = false := by
          by_contra slashed
          obtain ⟨now, nowFound, nowSlashed⟩ := fromFin.slashedPersistence v.toNat val foundFin
            (by simpa using slashed)
          simp [nowFound, nowSlashed] at unslashedS
        have events := Internal.V_events h fromFin tailC high highC endEpoch endEpochC replayedF
          replayedC
        have := Internal.lowEB_slashed h fromFin tailC events v val foundFin unslashedFin
            retained
        simp only [List.map_append, List.sum_append] at this
        unfold Internal.syncD
        omega
    omega

/-- The reward budget counts the stake of active keys outside C's quorum twice. -/
private theorem free_k7 (T : Finset ValidatorIndex)
    (member : ∀ v ∈ T, v ∈ countedActiveVoters counted ∧ v ∉ countedQuorum counted) :
    ((2 * ∑ v ∈ T, balanceAt counted v.toNat : ℕ) : ℤ) ≤ -outsideQuorumCost pulled counted := by
  classical
  let term : ValidatorIndex → ℤ := fun v => if v ∈ countedActiveVoters counted ∧ v ∉ countedQuorum
      counted then
    ((2 * countedBalance counted v : ℕ) : ℤ) + (if v ∈ pulledActiveVoters pulled then (pulledBalance
        pulled v :
      ℤ) else 0) else 0
  have negK7 : -outsideQuorumCost pulled counted = ∑ v ∈ costKeys pulled counted, term v := by
    unfold outsideQuorumCost
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [term]
    split_ifs <;> push_cast <;> ring
  have onT : ∀ v ∈ T, ((2 * balanceAt counted v.toNat : ℕ) : ℤ) ≤ term v := fun v hv => by
    have inside := member v hv
    simp only [term, inside.1, inside.2, not_false_eq_true, and_self, ↓reduceIte]
    split_ifs <;> simp [countedBalance]
  rw [negK7, Finset.mul_sum, Nat.cast_sum]
  exact (Finset.sum_le_sum onT).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun v hv => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (member v hv).1))))
    fun v _ _ => by simp only [term]; split_ifs <;> positivity)

/-- The whistleblower rewards of C's other slashed keys are paid from their own stake. -/
private theorem whistle_free
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The epoch of the pulled state is at most `high + 1`.
    (high : ℕ) (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC) :
    -- Take the keys of the split's registry that C slashes after the split.
    ((3 * (∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i
        = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun i => isActiveAt
        counted
        (getCurrentEpoch counted) i = true)).filter (fun i => ¬ ((pinTerms config pulled anc
        fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config
        pulled anc fin).pendingRB i = true)))),
          -- Three times their whistleblower rewards at their bounds are at most the budget below.
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i
            / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) : ℕ) : ℤ) ≤
      -- The bound subtracts the outside-quorum cost and the departed cost from the budgets below.
      -outsideQuorumCost pulled counted - departedCost pulled counted V + (pinTerms config pulled
          anc
        fin).flagged +
          -- C's branch has a separate allowance for seat debits.
          (pinTerms config pulled anc fin).seatShortfall +
        -- The key's rise allowance covers the part above that ceiling.
        ((∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc
            fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun
            i =>
            isActiveAt counted (getCurrentEpoch counted) i = true)).filter (fun i => ¬ ((pinTerms
            config pulled anc fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true
            ∨ (pinTerms config pulled anc fin).pendingRB i = true)))), (pinTerms config pulled anc
            fin).rise i + 2 * ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
            split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc
            fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun
            i =>
            isActiveAt counted (getCurrentEpoch counted) i = true)).filter (fun i => ¬ ((pinTerms
            config pulled anc fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true
            ∨ (pinTerms config pulled anc fin).pendingRB i = true)))),
            Internal.syncD eventsF i : ℕ) : ℤ) := by
  -- The keys are active at both branches.
  classical
  obtain ⟨pulledTotal, pulledOk⟩ := h.pulledTotal
  set FW : Finset ℕ := (((((Internal.slashedOnC split counted).filter (fun i => i <
    split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i
    = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun i => isActiveAt counted
    (getCurrentEpoch counted) i = true)).filter (fun i => ¬ ((pinTerms config pulled anc
    fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config
    pulled anc fin).pendingRB i = true)))) with hFW
  have facts : ∀ i ∈ FW, i < split.validators.data.size ∧ i < 2 ^ 64 ∧
      (split.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (counted.validators.data[i]?.map (·.slashed)).getD false = true ∧
      -- R neither slashes them nor exits them.
      ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
      ¬ PinTerms.exitedSlashable anc pulled i = true ∧
      -- C leaves them active.
      isActiveAt counted (getCurrentEpoch counted) i = true ∧
      -- Outside the tight window, R does not charge them as late or pending activations.
      ¬ ((pinTerms config pulled anc fin).tight = false ∧
        ((pinTerms config pulled anc fin).lateB i = true ∨
          (pinTerms config pulled anc fin).pendingRB i = true)) := by
    intro i hi
    simp only [hFW, Internal.slashedOnC, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨⟨⟨⟨⟨count, unslashed, slashedC⟩, inside⟩, notSlashed, notExited⟩, active⟩, notLate⟩ :=
      hi
    exact ⟨inside, count.trans_le h.countedIndexable,
      unslashed, slashedC, notSlashed, notExited, active, notLate⟩
  have retained : ∀ v : ValidatorIndex, v.toNat ∈ FW →
      ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, counted⟩),
      (before.snoc step).append after = fromFin.append tailC → ∀ w,
      n.state.validators.data[v.toNat]? = some w →
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[v.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat) :=
    fun v member => by
      obtain ⟨tail⟩ := h.toPulled
      obtain ⟨⟨⟨⟨onC, inside⟩, notR, notExit⟩, -⟩, -⟩ := by
        simpa only [hFW, Finset.mem_filter] using member
      exact slashedC_retained h fromFin tail tailC v onC inside notR notExit
  -- each key is paid by `flagged`, its stake at C, its seat debits and its rise
  have key := fun i (member : i ∈ FW) => by
    obtain ⟨inside, below, unslashed, slashedC, notSlashed, notExited, active, notLate⟩ :=
      facts i member
    have roundTrip : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' below
    have paid := free_key h high endEpoch fromFin replayedF tailC highC endEpochC replayedC
      (UInt64.ofNat i) (by simpa only [roundTrip] using inside)
      (by simpa only [roundTrip] using unslashed) (by simpa only [roundTrip] using slashedC)
      (by simpa only [roundTrip] using notSlashed)
      (by simpa only [roundTrip] using notExited) (by simpa only [roundTrip] using active)
      (by simpa only [roundTrip] using notLate)
      (retained _ (by simpa only [roundTrip] using member))
    simpa only [roundTrip] using paid
  have summed := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  -- `flagged` pays the keys that fail the floor test
  have flagSum : ∑ i ∈ FW, (if 2 * ((pinTerms config pulled anc fin).lowEB i - max
      ((pinTerms config pulled anc fin).ebUp i)
      (max (balanceAt fin i) ((pinTerms config pulled anc fin).base0 i) +
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / (parameters preset
          fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) <
      3 * ((pinTerms config pulled anc fin).ebUp i / (parameters preset
        fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) then
      3 * ((pinTerms config pulled anc fin).ebUp i / (parameters preset
        fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) else 0) ≤
      (pinTerms config pulled anc fin).flagged := by
    have flaggedEq : (pinTerms config pulled anc fin).flagged =
        ∑ i ∈ (Finset.range pulled.validators.data.size).filter (fun i =>
          ((pulled.validators.data[i]?.map (·.slashed)).getD false = false ∧
            (pulled.validators.data[i]?).any (fun v =>
              decide (v.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1) &&
                decide (anc.finalizedCheckpoint.epoch.toNat < v.withdrawableEpoch.toNat)) = true) ∧
          2 * ((pinTerms config pulled anc fin).lowEB i - max
            ((pinTerms config pulled anc fin).ebUp i)
            (max (balanceAt fin i) ((pinTerms config pulled anc fin).base0 i) +
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / (parameters preset
                fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) <
          3 * ((pinTerms config pulled anc fin).ebUp i / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)),
          3 * ((pinTerms config pulled anc fin).ebUp i / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) := rfl
    rw [flaggedEq, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨inFW, flag⟩ := Finset.mem_filter.mp member
    obtain ⟨inside, below, unslashed, slashedC, notSlashed, -, active, notLate⟩ :=
      facts i inFW
    obtain ⟨w, found, unslashedR, activated, settled⟩ := free_slashable h inside below
        unslashed
      slashedC notSlashed active notLate
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
      ⟨by simp [found, unslashedR], ?_⟩, flag⟩
    simp [found, activated, settled]
  -- `seatShortfall` pays the seat debits of C's run
  have seats : 2 * ∑ i ∈ FW, Internal.syncD eventsC i ≤ (pinTerms config pulled anc
    fin).seatShortfall := by
    have finSplit := UInt64.le_iff_toNat_le.mp h.finalized
    have debits := (Internal.Run.syncDebits_le tailC h.altair (h.beforePq)
      highC replayedC
      pulledTotal.toNat
      (fun step member _ => Internal.step_band_of_tail h fromFin tailC h.near pulledOk step member)
      FW).1
    have totalEq := Internal.getD_total_eq pulledOk
    have seatEq : (pinTerms config pulled anc fin).seatShortfall =
        2 * ((pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat *
          preset.SYNC_COMMITTEE_SIZE.toNat * PinTerms.syncEnvelope preset
            ((getTotalActiveBalance pulled).toOption.getD 0).toNat) := rfl
    have depthEq : (pinTerms config pulled anc fin).depth =
        (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
    have epochs : (getCurrentEpoch counted).toNat + 1 - (getCurrentEpoch split).toNat ≤
        (pinTerms config pulled anc fin).depth := by
      have := h.near
      omega
    rw [seatEq, totalEq]
    exact Nat.mul_le_mul_left 2 (debits.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ epochs))))
  -- the outside-quorum cost pays twice the stake at C of the keys, active at C and slashed there
  have k7 : ((2 * ∑ i ∈ FW, balanceAt counted i : ℕ) : ℤ) ≤ -outsideQuorumCost pulled counted := by
    have toSC := sum_newlySlashed_filter_positions h (fun i => ((¬ (pinTerms config pulled anc
      fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true) ∧
      isActiveAt counted (getCurrentEpoch counted) i = true) ∧ ¬ ((pinTerms config pulled anc
      fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config
      pulled anc fin).pendingRB i = true))) (fun i => balanceAt counted i)
    have sameFW : ∑ i ∈ FW, balanceAt counted i = ∑ i ∈ ((Internal.slashedOnC split counted).filter
        (fun i => i < split.validators.data.size)).filter (fun i => ((¬ (pinTerms config pulled
          anc fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true) ∧
          isActiveAt counted (getCurrentEpoch counted) i = true) ∧ ¬ ((pinTerms config pulled anc
          fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config
          pulled anc fin).pendingRB i = true))), balanceAt counted i := by
      rw [hFW]
      simp only [Finset.filter_filter]
      exact Finset.sum_congr (Finset.filter_congr fun x _ => by tauto) fun _ _ => rfl
    rw [sameFW, ← toSC]
    refine free_k7 _ fun v member => ?_
    obtain ⟨inSC, ⟨⟨-, active⟩, -⟩⟩ := Finset.mem_filter.mp member
    refine ⟨by simpa [countedActiveVoters, activeVoters] using
      mem_getActiveValidatorIndices_of_isActiveAt active, ?_⟩
    intro quorum
    have flag := (Finset.mem_filter.mp inSC).2.1
    simp only [countedQuorum, quorumVoters, Finset.mem_filter] at quorum
    unfold slashedFlagAt at flag
    have := quorum.2
    rw [flag] at this
    simp at this
  have rest : 0 ≤ -departedCost pulled counted V := by
    unfold departedCost
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp
  have nat : 3 * ∑ i ∈ FW, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      -- A slashable key whose floor misses its reward is charged at the reserve's ceiling.
      (pinTerms config pulled anc fin).flagged +
      (∑ i ∈ FW, (pinTerms config pulled anc fin).rise i + 2 * ∑ i ∈ FW, balanceAt counted i +
        2 * ∑ i ∈ FW, Internal.syncD eventsF i + 2 * ∑ i ∈ FW, Internal.syncD eventsC i) := by
    omega
  push_cast at k7 ⊢
  have seatsZ : (2 * ∑ i ∈ FW, Internal.syncD eventsC i : ℤ) ≤
      (pinTerms config pulled anc fin).seatShortfall := by exact_mod_cast seats
  have natZ := (Int.ofNat_le.mpr nat)
  push_cast at natZ
  linarith

/-- The rise and seat debit of an active key, with its late or pending charge. -/
def whistleActiveRow (config : Config) (pulled anc fin : BeaconState preset fork)
    (i seatDebit : ℕ) : ℕ :=
  let terms := pinTerms config pulled anc fin
  let W := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  let excess := (balanceAt fin i - balanceAt pulled i - terms.rise i + (W - 1)) / W
  terms.rise i + 2 * seatDebit +
    (if terms.tight = false ∧ terms.lateB i = true then 3 * balanceAt pulled i + 3 * excess
      else 0) +
    (if terms.tight = false ∧ terms.pendingRB i = true then balanceAt pulled i + 3 * excess
      else 0)

/-- A key of the split's registry that only C activates pays from its row of R. -/
private theorem whistle_late
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V) :
    -- Take the keys of the split's registry that C slashes after the split.
    3 * (∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
        split.validators.data.size)).filter
        -- R neither slashes them nor exits them.
        (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
          ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
        -- C leaves them active.
        (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).filter
        -- Outside the tight window, R charges them as late or pending activations.
        (fun i => ((pinTerms config pulled anc fin).tight = false ∧
          ((pinTerms config pulled anc fin).lateB i = true ∨
            (pinTerms config pulled anc fin).pendingRB i = true)))),
          -- Three times their whistleblower rewards at their bounds are at most their rows.
          Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i
            / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      -- The charge for late activations triples the effective balance but counts the rise once.
      ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter
          (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧
            ¬ PinTerms.exitedSlashable anc pulled i = true)).filter
          (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).filter
          (fun i => ((pinTerms config pulled anc fin).tight = false ∧
            ((pinTerms config pulled anc fin).lateB i = true ∨
              (pinTerms config pulled anc fin).pendingRB i = true)))),
        -- The row's reward, rounded up, pays any finalized balance above R's balance and rise.
        Internal.whistleActiveRow config pulled anc fin i 0 := by
  -- At R the key is late or pending.
  --
  -- Only the upcoming-only quorum class can share that charge.
  --
  -- It needs no floor.
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i member => ?_
  simp only [Finset.mem_filter] at member
  obtain ⟨⟨⟨-, notRB⟩, active⟩, late⟩ := member
  -- the key is active at C, so its `bF` is zero
  have noExit := bF_zero_of_active h active
  rw [Internal.whistleEnv, ite_eq_right_of_eq_false _ _ (eq_false notRB.1),
    ite_eq_right_of_eq_false _ _ (eq_false notRB.2), ite_eq_left_of_eq_true _ _ (eq_true late),
    noExit, max_eq_right (Nat.zero_le _)]
  have quotient := h.facts.whistleblower fork
  -- the larger of the two balances is the balance and rise at R, and the excess over them
  have floor : max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
        (balanceAt fin i) / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      (balanceAt pulled i + (pinTerms config pulled anc fin).rise i) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        (balanceAt fin i - balanceAt pulled i - (pinTerms config pulled anc fin).rise i +
          ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1)) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    have split := floor_add_ceil_le (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
      (balanceAt fin i - (balanceAt pulled i + (pinTerms config pulled anc fin).rise i))
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat (by omega)
    have whole : max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
        (balanceAt fin i) = balanceAt pulled i + (pinTerms config pulled anc fin).rise i +
          (balanceAt fin i - (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)) := by
      rw [Nat.max_def]
      split_ifs <;> omega
    have excess : balanceAt fin i - (balanceAt pulled i + (pinTerms config pulled anc fin).rise i) +
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1 =
        balanceAt fin i - balanceAt pulled i - (pinTerms config pulled anc fin).rise i +
          ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) := by
      omega
    rw [whole]
    rw [excess] at split
    exact split
  have three : 3 * ((balanceAt pulled i + (pinTerms config pulled anc fin).rise i) /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ≤
      balanceAt pulled i + (pinTerms config pulled anc fin).rise i :=
    (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le _ _)
  simp only [Internal.whistleActiveRow]
  split_ifs
  · omega
  · omega
  · omega
  · rename_i notLate notPending
    rcases late.2 with lateKey | pendingKey
    · exact absurd ⟨late.1, lateKey⟩ notLate
    · exact absurd ⟨late.1, pendingKey⟩ notPending

/-- W from the keys' payers: the whistleblower credits of the counted keys fit their budgets. -/
theorem budget_whistle_of
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The run `pre` goes from a state `b` to the split, and `eventsP` is any list of events.
    {b : BeaconState preset fork} (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    {eventsP : List (BalanceEvent preset)}
    -- A split key that a step of C's run slashes fits its reward bound and slack before the step.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
                eventsC eventsF events fin i)
    -- If C's run also charges its departure, it fits its charge, rise, credits over `pre`, slack.
    (registryCharge : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        (tailC.departureCharges.any fun c => c.index == i) = true →
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
                eventsC eventsF events fin i) :
    -- The left side is three times the C-run whistleblower credits of the three counted classes.
    3 * ((∑ v ∈ (stayingKeys pulled counted V), (Internal.whistC tailC highC v.toNat : ℤ)) +
      (∑ v ∈ (previousOnlyKeys counted V), (Internal.whistC tailC highC v.toNat : ℤ)) +
      (∑ v ∈ (joinedKeys pulled counted), (Internal.whistC tailC highC v.toNat : ℤ))) ≤
      -- The bound is reserve W less the costs outside C's quorum and of departed keys.
      -outsideQuorumCost pulled counted - departedCost pulled counted V + (pinTerms config pulled
          anc
        fin).reserveW +
        -- It adds the charge of the flagged slashable keys and the shortfall of the sync seats.
        (pinTerms config pulled anc fin).flagged + (pinTerms config pulled anc fin).seatShortfall +
        -- It adds the share of the newly slashed keys' proposer and deposit-bound credits on C.
        ((Internal.wShare preset fork ((∑ v ∈ newlySlashed pulled counted split, Internal.propN
            tailC
          highC v.toNat) +
            ∑ v ∈ newlySlashed pulled counted split,
              Internal.depPreAt tailC highC eventsC v.toNat) +
          -- It adds the share of their sync credits on C's run.
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.syncCr
            eventsC v.toNat) +
          -- It adds the share of their consolidation credits on C's run.
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.consAmt
            eventsC v.toNat) +
          -- It adds the share of their sync debits on the shared run and on R's run.
          Internal.wShare preset fork
            (∑ v ∈ newlySlashed pulled counted split, (Internal.syncD eventsF v.toNat +
              Internal.syncD events v.toNat)) +
          -- It adds their credit bands on C's run.
          (∑ v ∈ newlySlashed pulled counted split, Internal.bandC tailC highC v.toNat) +
          -- It adds the bands of their due entries at `fin`.
          (∑ v ∈ newlySlashed pulled counted split, Internal.bandX fin highC v.toNat) +
          -- It adds the share of the created slashed keys' proposer and deposit-bound credits.
          Internal.wShare preset fork ((∑ v ∈ createdSlashed counted split, Internal.propN tailC
              highC
            v.toNat) +
            ∑ v ∈ createdSlashed counted split, Internal.depPreAt tailC highC eventsC v.toNat) +
          -- It adds the share of their sync credits on C's run.
          Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.syncCr eventsC
            v.toNat) +
          -- It adds the share of their consolidation credits on C's run.
          Internal.wShare preset fork (∑ v ∈ createdSlashed counted split, Internal.consAmt eventsC
            v.toNat) +
          -- It adds their credit bands on C's run.
          (∑ v ∈ createdSlashed counted split, Internal.bandC tailC highC v.toNat) +
          -- It adds the bands of their due entries at `fin`.
          (∑ v ∈ createdSlashed counted split, Internal.bandX fin highC v.toNat) +
          -- For keys R has exited by `fin`'s epoch, it adds the share of their shared sync credits.
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, Internal.syncCr eventsF
              v.toNat) +
          -- For those keys, it adds the share of their consolidation credits on the shared run.
          Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true,
              Internal.consAmt eventsF v.toNat) +
          -- For those keys, it adds the bands of their due entries at the horizon `high`.
          (∑ v ∈ newlySlashed pulled counted split with
            (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true, Internal.bandX fin high
              v.toNat) :
            ℕ) : ℤ) +
        -- It adds the newly slashed keys' gain units, induced leaks, debit bands and sync bands.
        ((∑ v ∈ newlySlashed pulled counted split, (Internal.unitK (pinTerms config pulled anc fin)
          tailC highC eventsC
            events eventsF v.toNat +
            Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) v.toNat +
              Internal.bandR (eventsF
                ++ events) v.toNat +
            if (pinTerms config pulled anc fin).exitBeforeFin v.toNat = true then
              (if 0 < Internal.syncCr eventsF v.toNat then preset.upwardBand else 0) else 0) : ℕ) :
                ℤ) +
        -- It adds the share of the newly slashed keys' proposer credits over `pre`.
        ((Internal.wShare preset fork (∑ v ∈ newlySlashed pulled counted split, Internal.propN pre
          highC v.toNat) +
          -- It adds their sync credits in `eventsP`.
          (∑ v ∈ newlySlashed pulled counted split, Internal.syncCr eventsP v.toNat) +
          -- It adds three times the whistleblower credits over `pre` of those that C's run charges.
          3 * (∑ v ∈ chargedNewlySlashed pulled counted split tailC, Internal.whistC pre highC
            v.toNat) +
          -- It adds a band for each such charged key with a credit over `pre` or in `eventsP`.
          (∑ v ∈ chargedNewlySlashed pulled counted split tailC,
            if 0 < Internal.propN pre highC v.toNat + Internal.whistC pre highC v.toNat +
              Internal.syncCr eventsP v.toNat then
              preset.upwardBand else 0) : ℕ) : ℤ) +
        -- It adds the row of each newly slashed key active at C that R neither slashes nor exits.
        ((∑ v ∈ newlySlashed pulled counted split with (¬ (pinTerms config pulled anc fin).slashedRB
          v.toNat =
            true ∧
          ¬ PinTerms.exitedSlashable anc pulled v.toNat = true) ∧
          isActiveAt counted (getCurrentEpoch counted) v.toNat = true,
          -- Each adds its rise, twice its shared sync debits, and its late or pending charge.
          Internal.whistleActiveRow config pulled anc fin v.toNat (Internal.syncD eventsF v.toNat) :
            ℕ) : ℤ) +
        -- A key that R slashes adds three rewards, on its balance bound and its dropped units.
        ((3 * ∑ v ∈ newlySlashed pulled counted split with (pinTerms config pulled anc
            fin).slashedRB
          v.toNat
            = true,
          ((max (balanceAt pulled v.toNat + (pinTerms config pulled anc fin).rise v.toNat)
            (balanceAt fin v.toNat)) / (parameters
              preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
            ((pinTerms config pulled anc fin).slashUnits *
                preset.EFFECTIVE_BALANCE_INCREMENT.toNat + (parameters preset
                fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) / (parameters preset
                fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) : ℕ) : ℤ) +
        -- A created slashed key active at C adds the largest cap at a high rate, else a gain unit.
        (((createdSlashed counted split).filter fun v => isActiveAt counted (getCurrentEpoch
            counted)
          v.toNat =
          true).card * (if (pinTerms config pulled anc fin).gainHigh = true then drawCap preset fork
            else (pinTerms config pulled anc fin).unitGain) : ℕ) := by
  -- The reserve covers the rewards through the keys' shares and the separate slashing charges.
  classical
  have quotient := h.facts.whistleblower fork
  -- the whistleblower credits of the classes and created slashed keys fit the reward base
  have core := whistle_core h fromFin tail high tailC highC endEpochC replayedC pre registry
    registryCharge ((stayingKeys pulled counted V ∪ previousOnlyKeys counted V ∪ joinedKeys pulled
      counted) ∪ newlySlashed pulled counted
      split ∪ createdSlashed counted split)
  obtain ⟨dK, -⟩ := createdSlashed_disjoint h
  obtain ⟨dS, -⟩ := newlySlashed_disjoint h
  obtain ⟨d45, d46, d56, -⟩ := Internal.classes_disjoint h
  rw [Finset.sum_union dK, Finset.sum_union dS,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨d46, d56⟩), Finset.sum_union d45,
    sum_createdSlashed_positions h (fun i => Internal.whistC tailC highC i),
    sum_newlySlashed_positions h (fun i => Internal.whistC tailC highC i)] at core
  -- the part of the reward base that each payer takes
  have sc := whistle_slack_newlySlashed h tail high endEpoch replayed fromFin replayedF
      tailC highC
    endEpochC replayedC pre eventsP
  have cs := whistle_slack_createdSlashed h tailC highC endEpochC replayedC
  have whistSplit := (Finset.sum_filter_add_sum_filter_not (Internal.slashedOnC split counted)
    (fun i => i < split.validators.data.size) (fun i => Internal.whistC tailC highC i)).symm
  -- The seat debits, the keys' rise allowances and R's slashing charge pay the rest.
  have exited := whistle_exited h tailC highC
  have free := whistle_free h high endEpoch fromFin replayedF tailC highC endEpochC
      replayedC
  -- the keys that R slashes pay `branchR`'s claim
  have slashedKeys : 3 * ∑ i ∈ (((Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size)).filter (fun i => (pinTerms config pulled anc fin).slashedRB i =
      true)), Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i / (parameters
        preset
      fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      3 * ∑ v ∈ newlySlashed pulled counted split with (pinTerms config pulled anc fin).slashedRB
        v.toNat =
          true,
        ((max (balanceAt pulled v.toNat + (pinTerms config pulled anc fin).rise v.toNat)
            (balanceAt fin v.toNat)) / (parameters
            preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
          ((pinTerms config pulled anc fin).slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
            (parameters preset
              fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) / (parameters preset
              fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) := by
    rw [sum_newlySlashed_filter_positions h (fun i => (pinTerms config pulled anc fin).slashedRB i =
        true)
      (fun i => (max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
          (balanceAt fin i)) / (parameters preset
          fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        ((pinTerms config pulled anc fin).slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
          (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1) / (parameters preset
            fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)]
    refine Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun i member => ?_)
    have slashedR : (pinTerms config pulled anc fin).slashedRB i = true := (Finset.mem_filter.mp
        member).2
    simp only [slashedR, Internal.whistleEnv, ite_true]
    exact (Nat.div_le_div_right (by omega : max (balanceAt pulled i +
      (pinTerms config pulled anc fin).rise i +
        (pinTerms config pulled anc fin).slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (balanceAt fin i) ≤ max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
      (balanceAt fin i) +
        (pinTerms config pulled anc fin).slashUnits *
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat)).trans
      (floor_add_ceil_le (max (balanceAt pulled i + (pinTerms config pulled anc fin).rise i)
        (balanceAt fin i))
        ((pinTerms config pulled anc fin).slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat (by omega))
  -- the keys that C leaves active, read at their rise, their rows and their seat debits
  have activeKeys : ∑ v ∈ newlySlashed pulled counted split with (¬ (pinTerms config pulled anc
    fin).slashedRB
      v.toNat = true ∧
        ¬ PinTerms.exitedSlashable anc pulled v.toNat = true) ∧
        isActiveAt counted (getCurrentEpoch counted) v.toNat = true,
        Internal.whistleActiveRow config pulled anc fin v.toNat (Internal.syncD eventsF v.toNat) =
      ∑ i ∈ ((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter
          (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧ ¬
          PinTerms.exitedSlashable anc
          pulled i = true)).filter (fun i => isActiveAt counted (getCurrentEpoch counted) i =
          true)), Internal.whistleActiveRow config pulled anc fin i (Internal.syncD eventsF i) := by
    rw [sum_newlySlashed_filter_positions h (fun i => (¬ (pinTerms config pulled anc fin).slashedRB
        i = true ∧
      ¬ PinTerms.exitedSlashable anc pulled i = true) ∧ isActiveAt counted (getCurrentEpoch
      counted) i =
          true)
      (fun i => Internal.whistleActiveRow config pulled anc fin i (Internal.syncD eventsF i))]
    simp only [Finset.filter_filter, and_assoc]
  have late := whistle_late h
  have partition := Finset.sum_filter_add_sum_filter_not ((((Internal.slashedOnC split
      counted).filter (fun i
      => i < split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc
      fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun i =>
      isActiveAt
      counted (getCurrentEpoch counted) i = true)) (fun i => ((pinTerms config pulled anc fin).tight
      = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config pulled anc
      fin).pendingRB i = true)))
    (fun i => Internal.whistleActiveRow config pulled anc fin i (Internal.syncD eventsF i))
  have freeKeys : ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i =
      true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun i => isActiveAt counted
      (getCurrentEpoch counted) i = true)).filter (fun i => ¬ ((pinTerms config pulled anc
      fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config
      pulled anc fin).pendingRB i = true)))), (pinTerms config pulled anc fin).rise i + 2 * ∑ i ∈
      (((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter (fun i
      => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧ ¬ PinTerms.exitedSlashable anc
      pulled i =
      true)).filter (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).filter (fun i
      => ¬ ((pinTerms config pulled anc fin).tight = false ∧ ((pinTerms config pulled anc fin).lateB
      i = true ∨ (pinTerms config pulled anc fin).pendingRB i = true)))), Internal.syncD eventsF i ≤
      ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter
          (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧ ¬
          PinTerms.exitedSlashable anc
          pulled i = true)).filter (fun i => isActiveAt counted (getCurrentEpoch counted) i =
          true)).filter (fun i => ¬ ((pinTerms config pulled anc fin).tight = false ∧ ((pinTerms
          config pulled anc fin).lateB i = true ∨ (pinTerms config pulled anc fin).pendingRB i =
          true)))), Internal.whistleActiveRow config pulled anc fin i (Internal.syncD eventsF i) :=
            by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simp only [Internal.whistleActiveRow]; split_ifs <;> omega
  have lateKeys : ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
      split.validators.data.size)).filter (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i =
      true ∧ ¬ PinTerms.exitedSlashable anc pulled i = true)).filter (fun i => isActiveAt counted
      (getCurrentEpoch counted) i = true)).filter (fun i => ((pinTerms config pulled anc fin).tight
      = false ∧ ((pinTerms config pulled anc fin).lateB i = true ∨ (pinTerms config pulled anc
      fin).pendingRB i = true)))), Internal.whistleActiveRow config pulled anc fin i 0 ≤
      ∑ i ∈ (((((Internal.slashedOnC split counted).filter (fun i => i <
          split.validators.data.size)).filter
          (fun i => ¬ (pinTerms config pulled anc fin).slashedRB i = true ∧ ¬
          PinTerms.exitedSlashable anc
          pulled i = true)).filter (fun i => isActiveAt counted (getCurrentEpoch counted) i =
          true)).filter (fun i => ((pinTerms config pulled anc fin).tight = false ∧ ((pinTerms
          config pulled anc fin).lateB i = true ∨ (pinTerms config pulled anc fin).pendingRB i =
          true)))), Internal.whistleActiveRow config pulled anc fin i (Internal.syncD eventsF i) :=
    Finset.sum_le_sum fun i _ => by simp only [Internal.whistleActiveRow]; split_ifs <;> omega
  have wSplit := (Finset.sum_filter_add_sum_filter_not (Internal.slashedOnC split counted)
    (fun i => i < split.validators.data.size) (fun i => Internal.whistC tailC highC i)).symm
  zify at core sc cs whistSplit exited free late slashedKeys activeKeys partition
  zify at freeKeys lateKeys wSplit ⊢
  linarith

/-- Glue: V keys are current at R, and distinct keys have distinct positions. -/
theorem budget_fall (h : Setting config checks g split fin pulled anc counted V) :
    (∑ v ∈ V, (pinTerms config pulled anc fin).fall v.toNat) ≤
      ∑ i ∈ (pinTerms config pulled anc fin).positions with
        (pinTerms config pulled anc fin).current i = true,
        (pinTerms config pulled anc fin).fall i := by
  have within := h.pulledIndexable
  refine voters_sum_le (pinTerms config pulled anc fin).fall fun v voter => ?_
  have listed : v ∈ getActiveValidatorIndices pulled (getCurrentEpoch pulled) := by
    simpa [activeVoters] using (h.voting v voter).1
  obtain ⟨validator, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable within).mp listed
  exact Internal.mem_positions_filter config pulled anc fin found
    (isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩)

/-- The quorum reserve covers the stake that joins the active set. -/
theorem budget_joining : (pinTerms config pulled anc fin).joining ≤
    (pinTerms config pulled anc fin).quorum := by
  dsimp only [pinTerms, quorumReserve]
  exact (show ∀ a b c : ℕ, a ≤ 2 * (a + b) + 3 * c by intros; omega) _ _ _

/-- The weighted gains fit the low-rate flow budget, the slashing budget and the credits. -/
theorem flow_close (I WD FP D D2 m OC Wr Wc Wo Ws n df L : ℕ)
    -- The increment `I` is positive.
    (hI : 0 < I)
    -- The weight denominator `WD` is positive.
    (hWD : 0 < WD)
    -- If `L` is positive, the rate is low: `11 * D * FP` is less than `WD * I`.
    (key : 0 < L → 11 * D * FP < WD * I)
    -- If `L` is positive, `FP / WD` is at least two, covering the one rounding of non-credit parts.
    (f2 : 0 < L → 2 ≤ FP / WD)
    -- The depth `D` is at most `df`.
    (hD : D ≤ df)
    -- The depth `D` is at most `D2`.
    (hDD : D ≤ D2)
    -- The consolidations `Wc` are at most three times a whole number `m` of increments.
    (hc : Wc ≤ 3 * (I * m))
    -- The other flows `Wo` are at most `OC`.
    (ho : Wo ≤ OC)
    -- The slashings `Ws` are at most three times `n` increments, for at most `n` slashed keys.
    (hs : Ws ≤ 3 * (I * n))
    -- The gains are bounded linearly, at the rate `11 * D * FP / (I * WD)` of a unit of flow.
    (lin : 10 * (I * WD) * L ≤ 11 * D * FP * (Wr + Wc + Wo + Ws)) :
    -- Ten times the gains `L` are at most ten times a flow budget and a slashing budget.
    10 * L ≤
      -- The flow budget reads `m` consolidation increments, `OC / I` other increments and `D2`.
      10 * ((33 * D2 * (m * FP / WD) + 11 * D2 * ((OC / I) * FP / WD) +
      30 * D2 * (FP / WD + 1) + 9) / 10 +
      -- The slashing budget is three times `n` keys at `2 * df` epochs of `FP / WD`.
      3 * (n * (2 * df * (FP / WD)))) +
      -- The credit part pays at a rate below one, so it costs at most itself.
      Wr := by
  rcases Nat.eq_zero_or_pos L with zero | pos
  · subst zero; simp
  have key := key pos
  have f2 := f2 pos
  generalize hf : FP / WD = f at f2 ⊢
  generalize hcg : m * FP / WD = cg
  generalize hog : OC / I * FP / WD = og
  have cG : m * FP ≤ WD * (cg + 1) := by
    have := Nat.lt_mul_div_succ (m * FP) hWD; rw [hcg] at this; exact this.le
  have oG : OC / I * FP ≤ WD * (og + 1) := by
    have := Nat.lt_mul_div_succ (OC / I * FP) hWD; rw [hog] at this; exact this.le
  have fG : FP ≤ WD * (f + 1) := by
    have := Nat.lt_mul_div_succ FP hWD; rw [hf] at this; exact this.le
  have ocLt : OC < I * (OC / I + 1) := by
    have := Nat.lt_mul_div_succ OC hI; exact this
  -- the credit part pays at the rate below one
  have rate : 11 * D * FP * Wr ≤ I * WD * Wr := by
    have := Nat.mul_le_mul_right Wr key.le; linarith
  have consB : 11 * D * FP * Wc ≤ I * WD * (33 * D * (cg + 1)) := by
    calc 11 * D * FP * Wc ≤ 11 * D * FP * (3 * (I * m)) := Nat.mul_le_mul_left _ hc
      _ = 33 * D * I * (m * FP) := by ring
      _ ≤ 33 * D * I * (WD * (cg + 1)) := Nat.mul_le_mul_left _ cG
      _ = I * WD * (33 * D * (cg + 1)) := by ring
  have otherB : 11 * D * FP * Wo ≤ I * WD * (11 * D * (og + f + 2)) := by
    have step1 : FP * OC ≤ FP * (I * (OC / I)) + FP * I := by
      have := Nat.mul_le_mul_left FP ocLt.le
      calc FP * OC ≤ FP * (I * (OC / I + 1)) := this
        _ = FP * (I * (OC / I)) + FP * I := by ring
    have step2 : FP * (I * (OC / I)) ≤ I * (WD * (og + 1)) := by
      calc FP * (I * (OC / I)) = I * (OC / I * FP) := by ring
        _ ≤ I * (WD * (og + 1)) := Nat.mul_le_mul_left _ oG
    have step3 : FP * I ≤ I * (WD * (f + 1)) := by
      calc FP * I = I * FP := by ring
        _ ≤ I * (WD * (f + 1)) := Nat.mul_le_mul_left _ fG
    calc 11 * D * FP * Wo ≤ 11 * D * (FP * OC) := by
          calc 11 * D * FP * Wo = 11 * D * (FP * Wo) := by ring
            _ ≤ 11 * D * (FP * OC) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ho)
      _ ≤ 11 * D * (I * (WD * (og + 1)) + I * (WD * (f + 1))) := by
          refine Nat.mul_le_mul_left _ ?_
          omega
      _ = I * WD * (11 * D * (og + f + 2)) := by ring
  have slashB : 11 * D * FP * Ws ≤ I * WD * (33 * D * n * (f + 1)) := by
    calc 11 * D * FP * Ws ≤ 11 * D * FP * (3 * (I * n)) := Nat.mul_le_mul_left _ hs
      _ = 33 * D * n * I * FP := by ring
      _ ≤ 33 * D * n * I * (WD * (f + 1)) := Nat.mul_le_mul_left _ fG
      _ = I * WD * (33 * D * n * (f + 1)) := by ring
  have total : 10 * (I * WD) * L ≤ I * WD * (Wr + 33 * D * (cg + 1) + 11 * D * (og + f + 2) +
      33 * D * n * (f + 1)) := by
    calc 10 * (I * WD) * L ≤ 11 * D * FP * (Wr + Wc + Wo + Ws) := lin
      _ = 11 * D * FP * Wr + 11 * D * FP * Wc + 11 * D * FP * Wo + 11 * D * FP * Ws := by ring
      _ ≤ _ := by linarith only [rate, consB, otherB, slashB]
  have cancel : 10 * L ≤ Wr + 33 * D * (cg + 1) + 11 * D * (og + f + 2) + 33 * D * n * (f + 1) := by
    have hq : 0 < I * WD := Nat.mul_pos hI hWD
    have : I * WD * (10 * L) ≤ I * WD * (Wr + 33 * D * (cg + 1) + 11 * D * (og + f + 2) +
      33 * D * n * (f + 1)) := by linarith only [total]
    exact Nat.le_of_mul_le_mul_left this hq
  have t1 : 25 * D ≤ 19 * (D * f) := by
    have := Nat.mul_le_mul_left D f2
    linarith only [this]
  have t2 : 33 * D * n * (f + 1) ≤ 60 * (n * (df * f)) := by
    have a : D * n * f ≤ n * (df * f) := by
      calc D * n * f = n * (D * f) := by ring
        _ ≤ n * (df * f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
    have b : D * n * 2 ≤ n * (df * f) := by
      calc D * n * 2 ≤ n * (df * 2) := by
            have := Nat.mul_le_mul_left n (Nat.mul_le_mul_right 2 hD); linarith
        _ ≤ n * (df * f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f2)
    have e : 33 * D * n * (f + 1) = 33 * (D * n * f) + 33 * (D * n) := by ring
    have hN := Nat.zero_le (n * (df * f))
    linarith
  have rnd : 33 * D2 * cg + 11 * D2 * og + 30 * D2 * (f + 1) ≤
      10 * ((33 * D2 * cg + 11 * D2 * og + 30 * D2 * (f + 1) + 9) / 10) := by omega
  have m1 : D * cg ≤ D2 * cg := Nat.mul_le_mul_right _ hDD
  have m2 : D * og ≤ D2 * og := Nat.mul_le_mul_right _ hDD
  have m3 : D * f ≤ D2 * f := Nat.mul_le_mul_right _ hDD
  have e1 : 33 * D * (cg + 1) = 33 * D * cg + 33 * D := by ring
  have e2 : 11 * D * (og + f + 2) = 11 * D * og + 11 * (D * f) + 22 * D := by ring
  have e3 : 30 * D2 * (f + 1) = 30 * (D2 * f) + 30 * D2 := by ring
  have e4 : 3 * (n * (2 * df * f)) = 6 * (n * (df * f)) := by ring
  rw [e3] at rnd
  rw [e3, e4]
  linarith

/-- The gains of the counted keys, at their weights, are at most the linear rate of their flows. -/
theorem flow_lin
    -- The terms `t` are any pin terms, and `tailC` is any run, with the replay horizon `high`.
    (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    -- The event lists are any lists, and `A`, `B` and `C` are sets of keys.
    (eventsC events eventsF : List (BalanceEvent preset)) (A B C : Finset ValidatorIndex)
    -- The credits of each class are read through the function `cA`, `cB` or `cC` of the key.
    (cA cB cC : ℕ → ℕ) :
    -- Ten increments times the weight denominator times the flow gains, `B` thrice, is bounded.
    10 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) *
        ((∑ v ∈ A, Internal.flowK t tailC high eventsC events eventsF v.toNat (cA v.toNat)) +
          3 * (∑ v ∈ B, Internal.flowK t tailC high eventsC events eventsF v.toNat (cB v.toNat)) +
          (∑ v ∈ C, Internal.flowK t tailC high eventsC events eventsF v.toNat (cC v.toNat))) ≤
      -- The bound is eleven times the shorter depth, the flag rate and the flows, `B` thrice.
      11 * min t.depth t.depthFin *
          (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) *
        ((∑ v ∈ A, Internal.flowCredit t tailC high eventsC events eventsF v.toNat (cA v.toNat)) +
          3 * (∑ v ∈ B, Internal.flowCredit t tailC high eventsC events eventsF v.toNat (cB
            v.toNat)) +
          (∑ v ∈ C, Internal.flowCredit t tailC high eventsC events eventsF v.toNat (cC v.toNat)))
            := by
  have each (i c : ℕ) :
      10 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) *
        Internal.flowK t tailC high eventsC events eventsF i c ≤
      11 * min t.depth t.depthFin *
          (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) *
        Internal.flowCredit t tailC high eventsC events eventsF i c := by
    have lin := Internal.gain_lin preset.EFFECTIVE_BALANCE_INCREMENT.toNat WEIGHT_DENOMINATOR.toNat
      (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) (min t.depth t.depthFin)
      (Internal.flowCredit t tailC high eventsC events eventsF i c)
    unfold Internal.flowK
    split_ifs
    · unfold Internal.flowGain
      rwa [Nat.mul_assoc (11 * Internal.flowCredit t tailC high eventsC events eventsF i c /
        (10 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat))]
    · simp
  have sum (S : Finset ValidatorIndex) (cS : ℕ → ℕ) :
      10 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) *
          (∑ v ∈ S, Internal.flowK t tailC high eventsC events eventsF v.toNat (cS v.toNat)) ≤
        11 * min t.depth t.depthFin *
            (t.perIncrement * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) *
          (∑ v ∈ S, Internal.flowCredit t tailC high eventsC events eventsF v.toNat (cS v.toNat)) :=
            by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => each v.toNat (cS v.toNat)
  have a := sum A cA
  have b := sum B cB
  have c := sum C cC
  linarith only [a, b, c]

/-- On R's branch the budget counts the increments of each slashing for initial penalties. -/
theorem flow_slash (h : Setting config checks g split fin pulled anc counted V)
    (W : Finset ValidatorIndex) :
    ∑ v ∈ W, Internal.slashW (pinTerms config pulled anc fin) v.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (pinTerms config pulled anc fin).slashedR := by
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (Internal.slashR_le config pulled anc fin W)
  have band := Internal.slashW_add_downwardBand_le h v.toNat
  unfold Internal.slashW Internal.slashR at *
  split_ifs at * <;> omega

/-- The sync budget bounds the flows of any set of keys. -/
theorem flow_sync
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The set `keys` is any set of registry positions.
    (keys : Finset ℕ) :
    -- The keys' sync credits on C's run and sync debits on R's run and the shared run are bounded.
    ∑ i ∈ keys, (Internal.syncCr eventsC i + Internal.syncD events i + Internal.syncD eventsF i) ≤
      -- Each slot of the depth and the epochs from `fin` to R's next pays seats at the envelope.
      ((pinTerms config pulled anc fin).depth +
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
        preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
          PinTerms.syncEnvelope preset ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        -- C's credits add the proposer's sync reward bound for each epoch of the depth.
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).syncProposer := by
  -- The debits of the shared segment and of R's run take the epochs from `fin` to the end.
  obtain ⟨pulledTotal, pulledOk⟩ := h.pulledTotal
  have totalEq := Internal.getD_total_eq pulledOk
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have credits := Internal.syncCredits_le h tailC highC replayedC keys
  have shared := (Internal.Run.syncDebits_le fromFin h.altair (h.beforePq)
    high replayedF
    pulledTotal.toNat
    (fun step member _ => Internal.step_band_of_guard h fromFin (by omega) pulledOk step member)
    keys).1
  have own := (Internal.Run.syncDebits_le tail h.altair (h.beforePq)
    high replayed pulledTotal.toNat
    (fun step member _ =>
      Internal.step_band_of_tail h fromFin tail (Nat.le_succ _) pulledOk step member) keys).1
  have epochs := Internal.pin_epochs h fromFin
  rw [totalEq]
  simp only [Finset.sum_add_distrib]
  unfold Internal.syncCr Internal.syncD
  have scaled := Nat.mul_le_mul_right
    (preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
      PinTerms.syncEnvelope preset pulledTotal.toNat) (le_of_eq epochs)
  rw [totalEq] at credits
  linarith only [credits, shared, own, scaled]

/-- Some counted key has a positive flow gain when the weighted gains are positive. -/
theorem flow_pos
    -- The terms `t` are any pin terms, and `tailC` is any run, with the replay horizon `high`.
    (t : PinTerms preset) {x y : ForkedBeaconState preset}
    (tailC : Run config checks x y) (high : ℕ)
    -- The event lists are any lists, and `A`, `B` and `C` are sets of keys.
    (eventsC events eventsF : List (BalanceEvent preset)) (A B C : Finset ValidatorIndex)
    -- The credits of each class are read through the function `cA`, `cB` or `cC` of the key.
    (cA cB cC : ℕ → ℕ)
    -- The flow gains of the classes, with `B` counted three times, are positive.
    (pos : 0 < (∑ v ∈ A, Internal.flowK t tailC high eventsC events eventsF v.toNat (cA v.toNat)) +
      3 * (∑ v ∈ B, Internal.flowK t tailC high eventsC events eventsF v.toNat (cB v.toNat)) +
      (∑ v ∈ C, Internal.flowK t tailC high eventsC events eventsF v.toNat (cC v.toNat))) :
    -- Some key `i`, with some credits `c`, has a positive flow gain.
    ∃ i c, 0 < Internal.flowK t tailC high eventsC events eventsF i c := by
  by_contra none
  have zero : ∀ i c, Internal.flowK t tailC high eventsC events eventsF i c = 0 := fun i c =>
    Nat.eq_zero_of_not_pos fun p => none ⟨i, c, p⟩
  simp only [zero, Finset.sum_const_zero] at pos
  omega

/-- A key with a positive flow gain earns below an eleventh per increment over the depth. -/
theorem flow_key
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run `tailC` is any run, with the replay horizon `high`.
    {x y : ForkedBeaconState preset} (tailC : Run config checks x y) (high : ℕ)
    -- The event lists are any lists, `i` is a key and `c` its credits.
    (eventsC events eventsF : List (BalanceEvent preset)) (i c : ℕ)
    -- The key has a positive flow gain.
    (pos : 0 < Internal.flowK (pinTerms config pulled anc fin) tailC high eventsC events eventsF i
      c) :
    -- Eleven times the depth and the flag rate is below the weight denominator times an increment.
    11 * (pinTerms config pulled anc fin).depth *
        ((pinTerms config pulled anc fin).perIncrement *
          (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum) <
      WEIGHT_DENOMINATOR.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  -- The key is on a kept arm, or beyond R's registry in the low regime.
  have arm : (pinTerms config pulled anc fin).keptArm i = true ∨
      (i ∉ (pinTerms config pulled anc fin).positions ∧
        (pinTerms config pulled anc fin).gainHigh = false) := by
    by_contra none
    unfold Internal.flowK at pos
    rw [ite_eq_right_iff.mpr (fun c => absurd c none)] at pos
    exact Nat.lt_irrefl 0 pos
  -- Either way its rate per increment is below an eleventh: the credit part pays below its worth.
  rcases arm with kept | ⟨-, low⟩
  · exact Internal.key_of_kept h i _ (Nat.le_refl _) kept
  · exact wide_of_lowGain h low

/-- The rate of one increment, at the pin's base reward, is at least two.

The base reward per increment is at least four. -/
theorem flow_rate (h : Setting config checks g split fin pulled anc counted V) :
    2 ≤ (pinTerms config pulled anc fin).perIncrement *
        (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum / WEIGHT_DENOMINATOR.toNat := by
  have four := Internal.four_le_perIncrement h
  have weights : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum = 54 := by decide
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [weights, denominator]
  omega

/-- The reserve's effective-balance ceiling for a registry key is at least one increment.

Its top holds the leak of the cap over the window.

That leak is positive since the cap is an increment or more and the rate is at least four. -/
private theorem inc_le_ebUp (h : Setting config checks g split fin pulled anc counted V)
    {i : ℕ}
    (inside : i < pulled.validators.data.size) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ (pinTerms config pulled anc fin).ebUp i := by
  have incPos := h.bands.1
  have four := Internal.four_le_perIncrement h
  obtain ⟨fromFin⟩ := h.fromFin
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have incMeb : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
    have newKey := h.facts.newKey fork
    have := ((newKey.trans (Nat.sub_le _ _)).trans (Nat.sub_le _ _)).trans (Nat.sub_le _ _)
    omega
  have capLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) i := by
    unfold PinTerms.capAt
    simp only [Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
    exact Nat.le_trans incMeb (UInt64.le_iff_toNat_le.mp
      (Internal.minimum_cap h.caps _))
  have floor : ∀ T : ℕ, preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ T →
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ T - T % preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    fun T le => by
      have parts := Nat.div_add_mod T preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      have one : 1 ≤ T / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
        (Nat.le_div_iff_mul_le incPos).2 (by omega)
      have whole : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            (T / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat one
      omega
  have leak : 2 * (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) i /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (pinTerms config pulled anc fin).perIncrement) ≤
        (pinTerms config pulled anc fin).leakAt
          (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) i) i :=
    Nat.le_add_right _ _
  have capOne : 1 ≤ PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) i /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := (Nat.le_div_iff_mul_le incPos).2 (by omega)
  have leakPos : 1 ≤ (pinTerms config pulled anc fin).leakAt
      (PinTerms.capAt (⟨fork, pulled⟩ : ForkedBeaconState preset) i) i := by
    have := Nat.mul_le_mul capOne four
    omega
  have window : 1 ≤ (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := by omega
  have product := Nat.mul_le_mul window leakPos
  rw [Internal.ebUp_eq config pulled anc fin i _ rfl]
  refine le_max_of_le_right (le_min capLe (floor _ ?_))
  omega

/-- The bound that the core reads for a key of R's registry is at most its bound and its slack. -/
private theorem whistleRead_le
    -- The terms `t` are any pin terms, read with any states `pulled`, `anc` and `counted`.
    (t : PinTerms preset) (pulled anc counted : BeaconState preset fork)
    -- The runs `tail`, `rrun` and `pre` are any runs, with the horizons `highC` and `high`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {x' y' : ForkedBeaconState preset} (rrun : Run config checks x' y')
    {x'' y'' : ForkedBeaconState preset} (pre : Run config checks x'' y'') (highC high : ℕ)
    -- The event lists, the state `fin` and the key `i` are any.
    (eventsC eventsF events eventsP : List (BalanceEvent preset)) (fin : BeaconState preset fork)
    (i : ℕ) :
    -- The bound read at the key's slashing is at most its reward bound plus its slack.
    whistleRead t pulled anc counted tail rrun pre highC high eventsC eventsF events eventsP fin
        i ≤
      Internal.whistleEnv t pulled anc fin i +
        Internal.whistleSlack t tail rrun highC high eventsC eventsF events fin i := by
  unfold whistleRead
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- The reward stake bound for a key of R's registry is within its largest balance bound.

It takes that bound once more for each increment that a slashing drops.

The effective-balance ceiling covers each such increment for a key slashed on R's branch.

The other cases use its balance plus rise, its early-exit balance or its balance ceiling.

Before Electra, an exited key that C can slash also uses its cap. -/
private theorem whistleEnv_le (t : PinTerms preset) (pulled anc fin : BeaconState preset fork)
    (i : ℕ) (inc : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ t.ebUp i)
    (finLe : balanceAt fin i ≤ t.ebUp i) (kPos : 1 ≤ t.slashUnits) :
    Internal.whistleEnv t pulled anc fin i ≤
      (t.slashUnits + 1) * max (max (max (t.ebUp i) (balanceAt pulled i + t.rise i)) (t.bF i))
        (PinTerms.exitedCap anc pulled i) := by
  obtain ⟨Mx, hMx⟩ : ∃ Mx, Mx = max (max (max (t.ebUp i) (balanceAt pulled i + t.rise i))
      (t.bF i)) (PinTerms.exitedCap anc pulled i) :=
    ⟨_, rfl⟩
  rw [← hMx]
  have ebUpLe : t.ebUp i ≤ Mx := by rw [hMx]; omega
  have riseLe : balanceAt pulled i + t.rise i ≤ Mx := by rw [hMx]; omega
  have bFLe : t.bF i ≤ Mx := by rw [hMx]; omega
  have capLe : PinTerms.exitedCap anc pulled i ≤ Mx := by rw [hMx]; omega
  have units : t.slashUnits * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ t.slashUnits * Mx :=
    Nat.mul_le_mul_left _ (inc.trans ebUpLe)
  have once : Mx ≤ t.slashUnits * Mx := Nat.le_mul_of_pos_left Mx kPos
  rw [Nat.add_mul, Nat.one_mul]
  unfold Internal.whistleEnv
  split_ifs <;> omega

/-- The credit reserve allows the largest stake bound of each key of R's registry. -/
private theorem whistleEnv_sum_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- Every key of the set `T` is in R's registry.
    (T : Finset ℕ) (inside : ∀ i ∈ T, i < pulled.validators.data.size) :
    -- The reward bounds of the keys of `T` sum to at most the following.
    ∑ i ∈ T, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i ≤
      -- Take the bound once, and once more for each increment that a slashing drops.
      ((pinTerms config pulled anc fin).slashUnits + 1) *
        -- The bound sums, over R's registry, the largest of the key's four stake bounds.
        ∑ i ∈ (pinTerms config pulled anc fin).positions,
          max (max (max ((pinTerms config pulled anc fin).ebUp i)
            (balanceAt pulled i + (pinTerms config pulled anc fin).rise i))
            ((pinTerms config pulled anc fin).bF i)) (PinTerms.exitedCap anc pulled i) := by
  have kPos : 1 ≤ (pinTerms config pulled anc fin).slashUnits := by
    rw [Internal.slashUnits_eq]
    exact le_max_left _ _
  calc ∑ i ∈ T, Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i
      ≤ ∑ i ∈ T, ((pinTerms config pulled anc fin).slashUnits + 1) *
          max (max (max ((pinTerms config pulled anc fin).ebUp i)
            (balanceAt pulled i + (pinTerms config pulled anc fin).rise i))
            ((pinTerms config pulled anc fin).bF i)) (PinTerms.exitedCap anc pulled i) :=
        Finset.sum_le_sum fun i member =>
          whistleEnv_le _ _ _ _ i (inc_le_ebUp h (inside i member))
            (Internal.effective_fin_le_ebUp i) kPos
    _ = ((pinTerms config pulled anc fin).slashUnits + 1) *
          ∑ i ∈ T, max (max (max ((pinTerms config pulled anc fin).ebUp i)
            (balanceAt pulled i + (pinTerms config pulled anc fin).rise i))
            ((pinTerms config pulled anc fin).bF i)) (PinTerms.exitedCap anc pulled i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun i member =>
        Finset.mem_range.mpr (inside i member))

/-- The sync flows of any keys on the three runs fit the sync part of the credit total. -/
private theorem sync_flows_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split, with the replay horizon `highF`.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) (highF : ℕ)
    -- The balance events of the shared run, for steps starting by epoch `highF + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents highF = .ok eventsF)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The set `keys` is any set of registry positions.
    (keys : Finset ℕ) :
    -- The keys' sync credits on C's run and the shared run, and their sync debits, are bounded.
    ∑ i ∈ keys, (Internal.syncCr eventsC i + Internal.syncCr eventsF i + Internal.syncD eventsF i +
      Internal.syncD events i) ≤
      -- Each slot of the depth and the epochs from `fin` to R's next pays seats at the envelope.
      ((pinTerms config pulled anc fin).depth +
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
        preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
          PinTerms.syncEnvelope preset ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        -- Each of those epochs adds the proposer's sync reward bound.
        ((pinTerms config pulled anc fin).depth +
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat)) *
            (pinTerms config pulled anc fin).syncProposer := by
  -- C's credits take the seats' envelope and the proposer's share.
  --
  -- On the shared segment, a seat moves at most its reward plus the proposer's share.
  --
  -- R's debits take the envelope.
  --
  -- So the segment from the finalized state takes the share too.
  obtain ⟨pulledTotal, pulledOk⟩ := h.pulledTotal
  have totalEq := Internal.getD_total_eq pulledOk
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have credits := Internal.syncCredits_le h tailC highC replayedC keys
  have pair := (Internal.Run.syncDebits_le fromFin h.altair (h.beforePq)
    highF replayedF
    pulledTotal.toNat
    (fun step member _ => Internal.step_band_of_guard h fromFin (by omega) pulledOk step member)
    keys).2.1
  have own := (Internal.Run.syncDebits_le tail h.altair (h.beforePq)
    high replayed pulledTotal.toNat
    (fun step member _ =>
      Internal.step_band_of_tail h fromFin tail (Nat.le_succ _) pulledOk step member) keys).1
  have epochs := Internal.pin_epochs h fromFin
  have proposer := Internal.syncProposer_eq config pulled anc fin
  rw [proposer] at credits ⊢
  rw [totalEq] at credits ⊢
  unfold Internal.syncSeatEnvelope at pair
  rw [← epochs]
  simp only [Finset.sum_add_distrib] at pair ⊢
  unfold Internal.syncCr Internal.syncD
  generalize PinTerms.syncEnvelope preset pulledTotal.toNat = env at *
  generalize env * PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) =
    share at *
  generalize (pinTerms config pulled anc fin).depth = depth at *
  generalize (getCurrentEpoch pulled).toNat + 1 - (getCurrentEpoch split).toNat = n2 at *
  generalize (getCurrentEpoch split).toNat + 1 - (getCurrentEpoch fin).toNat = n1 at *
  linarith only [credits, pair, own, Nat.zero_le (n2 * (preset.SLOTS_PER_EPOCH.toNat *
    preset.SYNC_COMMITTEE_SIZE.toNat * share))]

/-- The consolidation credits and bands of any keys, on C's run and the shared segment, fit caps. -/
private theorem cons_slack_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- The epoch of the pulled state is at most `high + 1`, for the shared run's horizon `high`.
    (high : ℕ) (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The horizon `high` is at most R's epoch.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `highC` is at most R's epoch.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat)
    -- The set `T` is any set of keys.
    (T : Finset ValidatorIndex) :
    -- The keys' consolidation credits on C's run and the shared run fit the consolidation reserve.
    (∑ v ∈ T, (Internal.consAmt eventsC v.toNat + Internal.consAmt eventsF v.toNat)) ≤
        (pinTerms config pulled anc fin).consolidationsX ∧
      -- Ten times their due-entry bands, at both horizons, are at most twice that reserve.
      10 * ((∑ v ∈ T, Internal.bandX fin highC v.toNat) + ∑ v ∈ T, Internal.bandX fin high v.toNat)
        ≤
        2 * (pinTerms config pulled anc fin).consolidationsX := by
  -- Both runs charge entries of the finalized state's queue at their balance caps.
  classical
  have finEpoch : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  obtain ⟨eventsFin, replayedFin⟩ := fromFin.balanceEvents_ok_any_fork highC
  have sameF : eventsFin = eventsF := by
    have splitC := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
    simp only at splitC
    have same := DirectSafety.Apriori.Internal.balanceEvents_eq_of_endpoint_le fromFin
      (high := highC) (localHigh := high) (by simp only; omega) (by simp only; omega)
    rw [same, replayedF] at replayedFin
    exact (Except.ok.inj replayedFin).symm
  rw [sameF] at replayedFin
  obtain ⟨shared⟩ := h.toFin
  have boundC := Internal.cons_due_bound h.genesis shared h.caps (h.beforePq)
    fromFin tailC highC endEpochC (by have := h.shallow; omega)
    replayedFin replayedC T
  -- The consolidation reserve bounds the sum of those caps.
  have caps : ∀ H, H ≤ (getCurrentEpoch pulled).toNat →
      ((Internal.dueList fin H T).map fun v =>
        (maxEffectiveBalanceAtFork preset fork v).toNat).sum ≤
          (pinTerms config pulled anc fin).consolidationsX := fun H later =>
    (Internal.dueList_sum_mono fin later T fun v =>
      (maxEffectiveBalanceAtFork preset fork v).toNat).trans (Internal.dueList_caps_le h T)
  -- A due entry's cap is at least ten bands, so both runs' bands are at most a fifth of the caps.
  have bands : ∀ H, H ≤ (getCurrentEpoch pulled).toNat →
      10 * ∑ v ∈ T, Internal.bandX fin H v.toNat ≤ (pinTerms config pulled anc fin).consolidationsX
        :=
    fun H later => by
      rw [Internal.bandX_sum fin H T, Internal.dueAt_eq fin H T]
      calc 10 * (preset.upwardBand * (Internal.dueList fin H T).length)
          = (10 * preset.upwardBand) * (Internal.dueList fin H T).length := by ring
        _ ≤ preset.MAX_EFFECTIVE_BALANCE.toNat * (Internal.dueList fin H T).length :=
          Nat.mul_le_mul_right _ h.facts.band
        _ ≤ _ := Internal.cap_floor_sum h _
        _ ≤ _ := caps H later
  refine ⟨?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun v _ => ?_) (boundC.trans (caps highC highLe))
    simp only [Internal.consAmt, List.filter_append, List.map_append, List.sum_append]
    omega
  · have first := bands highC highLe
    have second := bands high highLeR
    omega

/-- The rounding slacks of any keys credited on C's run fit the credited-key slots of the window. -/
private theorem band_credited_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- Every key of the set `T` is in C's registry.
    (T : Finset ValidatorIndex) (inside : ∀ v ∈ T, v.toNat < counted.validators.data.size) :
    -- The keys' credit bands on C's run are at most an upward band per credited slot.
    ∑ v ∈ T, Internal.bandC tailC highC v.toNat ≤ preset.upwardBand *
      -- Each slot of the depth adds its proposer.
      ((pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
        -- The sync committees of the depth, at most its periods plus two, add their seats.
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        -- Each epoch of the depth adds its deposit recipients.
        (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).depositRecipients) := by
  rw [Internal.band_sum]
  exact Nat.mul_le_mul_left _ (Internal.credited_slots_le h tailC highC T inside)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The credits that registry keys without a deposit gain on C's branch fit the credit total. -/
theorem slack_le
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state, with the replay horizon `high`.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of the pulled state is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The balance events of R's run, for steps starting by epoch `high + 1`, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The balance events of the shared run, for steps starting by epoch `high + 1`, are `eventsF`.
    {eventsF : List (BalanceEvent preset)} (replayedF : fromFin.balanceEvents high = .ok eventsF)
    -- The horizon `high` is at most the epoch of the pulled state.
    (highLeR : high ≤ (getCurrentEpoch pulled).toNat)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The horizon `highC` is at most the epoch of the pulled state.
    (highLe : highC ≤ (getCurrentEpoch pulled).toNat)
    -- The set `T` holds keys of the split's registry.
    (T : Finset ℕ) (inside : ∀ i ∈ T, i < split.validators.data.size)
    -- On C's run, no deposit can raise a key of `T` before its slashing.
    (quiet : ∀ i ∈ T, Internal.depPreAt tailC highC eventsC i = 0) (SB SU : ℕ)
    -- This bounds by `SB` the bands of the keys with a seat on the shared segment or on R's run.
    (seat : ∑ i ∈ T, (Internal.bandR (eventsF ++ events) i +
      if (pinTerms config pulled anc fin).exitBeforeFin i = true then
        (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) ≤ SB)
    -- This bounds by `SU` the units and the induced leak of the keys.
    (units : ∑ i ∈ T, (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events
      eventsF i +
      Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
      (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
        (pinTerms config pulled anc fin).slashUnits *
          (pinTerms config pulled anc fin).unitGain else 0)) ≤ SU) :
    -- The slacks of the keys of `T` cost twice their credits, as each rounds to at most its double.
    ∑ i ∈ T, Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail)
      highC high
        eventsC eventsF events fin i ≤
      -- The credit reserve covers proposer credits, sync flows and consolidations.
      2 * ((11 * ((pinTerms config pulled anc fin).consolidationsX +
        (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).proposerCredit +
        (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat *
          preset.SYNC_COMMITTEE_SIZE.toNat *
            PinTerms.syncEnvelope preset
              ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
            PinTerms.syncEnvelope preset
              ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          (pinTerms config pulled anc fin).syncProposer) + 9) / 10) +
      -- Their whistleblower credits stay as they are, for the base to bound.
      2 * ∑ i ∈ T, Internal.whistC tailC highC i +
      -- The bands of the credited keys are the upward band for each slot of the window.
      preset.upwardBand * ((pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat +
        ((pinTerms config pulled anc fin).depth /
          max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 2) *
            preset.SYNC_COMMITTEE_SIZE.toNat +
        (pinTerms config pulled anc fin).depth *
          (pinTerms config pulled anc fin).depositRecipients) +
      -- The bounds `SB` of the seats' bands and `SU` of the keys' units come on top.
      SB + SU := by
  -- The bands of the consolidation targets are at most a fifth of the consolidation total.
  classical
  have grows : split.validators.data.size ≤ counted.validators.data.size := by
    have := registryGrows_of_chainSteps tailC.chainSteps
    exact this
  have within := h.countedIndexable
  have small : ∀ i ∈ T, i < 2 ^ 64 := fun i member =>
    ((inside i member).trans_le grows).trans_le within
  have conv := Internal.sum_image_ofNat T small
  -- each credit is rounded to at most its double
  have pointwise : ∀ i ∈ T, Internal.whistleSlack (pinTerms config pulled anc fin) tailC
      (fromFin.append tail) highC high eventsC eventsF events fin i ≤
      2 * (Internal.propN tailC highC i + Internal.whistC tailC highC i +
        (Internal.syncCr eventsC i + Internal.syncCr eventsF i + Internal.syncD eventsF i +
          Internal.syncD events i) +
        (Internal.consAmt eventsC i + Internal.consAmt eventsF i)) +
      Internal.bandC tailC highC i + Internal.bandX fin highC i + Internal.bandX fin high i +
      (Internal.bandR (eventsF ++ events) i +
        if (pinTerms config pulled anc fin).exitBeforeFin i = true then
          (if 0 < Internal.syncCr eventsF i then preset.upwardBand else 0) else 0) +
      (Internal.unitK (pinTerms config pulled anc fin) tailC highC eventsC events eventsF i +
        Internal.inducedR (pinTerms config pulled anc fin) (fromFin.append tail) i +
        (if 0 < Internal.slashW (pinTerms config pulled anc fin) i then
          (pinTerms config pulled anc fin).slashUnits *
            (pinTerms config pulled anc fin).unitGain else 0)) := by
    intro i member
    have dep := quiet i member
    unfold Internal.whistleSlack Internal.whistleSlackBase
    rw [dep]
    split_ifs <;> omega
  have total := Finset.sum_le_sum pointwise
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  simp only [Finset.sum_add_distrib] at seat units
  -- the sums of the credits
  obtain ⟨toFin⟩ := h.toFin
  have prop := Internal.proposer_rewards_le h (toFin.append fromFin) (.inl ⟨fromFin⟩)
      Run.nil rfl
    tailC highC
    (T.image UInt64.ofNat)
  rw [Run.nil_append] at prop
  have c1 := conv fun i => Internal.propN tailC highC i
  beta_reduce at c1
  rw [c1] at prop
  have sync := sync_flows_le h fromFin high replayedF tail high replayed tailC highC
      replayedC T
  simp only [Finset.sum_add_distrib] at sync
  obtain ⟨consSum, consBand⟩ := cons_slack_le h fromFin high endEpoch replayedF highLeR
      tailC highC
    endEpochC replayedC highLe (T.image UInt64.ofNat)
  have c2 := conv fun i => Internal.consAmt eventsC i + Internal.consAmt eventsF i
  have c3 := conv fun i => Internal.bandX fin highC i
  have c4 := conv fun i => Internal.bandX fin high i
  beta_reduce at c2 c3 c4
  rw [c2] at consSum
  rw [c3, c4] at consBand
  simp only [Finset.sum_add_distrib] at consSum
  have bands := band_credited_le h tailC highC (T.image UInt64.ofNat) (by
    intro v member
    obtain ⟨i, mem, rfl⟩ := Finset.mem_image.mp member
    rw [UInt64.toNat_ofNat_of_lt' (small i mem)]
    exact Nat.lt_of_lt_of_le (inside i mem) grows)
  have c5 := conv fun i => Internal.bandC tailC highC i
  beta_reduce at c5
  rw [c5] at bands
  have credits : (∑ i ∈ T, Internal.propN tailC highC i) + (∑ i ∈ T, Internal.syncCr eventsC i) +
      (∑ i ∈ T, Internal.syncCr eventsF i) + (∑ i ∈ T, Internal.syncD eventsF i) + (∑ i ∈ T,
        Internal.syncD events i) ≤
      (pinTerms config pulled anc fin).depth * (pinTerms config pulled anc fin).proposerCredit +
        (pinTerms config pulled anc fin).depth * preset.SLOTS_PER_EPOCH.toNat *
          preset.SYNC_COMMITTEE_SIZE.toNat *
            PinTerms.syncEnvelope preset
              ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          preset.SLOTS_PER_EPOCH.toNat * preset.SYNC_COMMITTEE_SIZE.toNat *
            PinTerms.syncEnvelope preset
              ((getTotalActiveBalance pulled).toOption.getD 0).toNat +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          (pinTerms config pulled anc fin).syncProposer := by
    linarith only [prop, sync]
  omega

/-- The keys of a set that hold a deposit scan on C's run fit the deposit recipients.

The scans are those of the epoch passes and of the blocks.

From Electra an epoch pass applies at most `MAX_PENDING_DEPOSITS_PER_EPOCH` deposits.

Before Electra a block applies at most `MAX_DEPOSITS`, and no epoch pass applies one.

C's run has at most the epochs from the finalized state. -/
theorem deposit_scan_card_le (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ) (T : Finset ℕ)
    (positive : ∀ i ∈ T,
      0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i highC tailC) +
        Internal.topUpScan tailC highC i) :
    T.card ≤ (pinTerms config pulled anc fin).depthFin *
      (pinTerms config pulled anc fin).depositRecipients := by
  classical
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have shared : Run config checks g ⟨fork, split⟩ := toFin.append fromFin
  have low : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tailC.chainSteps)
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have near := h.near
  -- C's run spans at most the epochs from the finalized state.
  have epochs : (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat + 1 ≤
      (pinTerms config pulled anc fin).depthFin := by
    show _ ≤ (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat
    omega
  by_cases electra : .pectra ≤ fork
  · -- From Electra a block deposit credits nothing, and an epoch pass applies the deposits.
    have periodLe := Nat.div_le_div_right
      (c := max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
    have periods : (getCurrentEpoch counted).toNat /
        max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
        (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat +
          ((getCurrentEpoch counted).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch split).toNat /
              max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) := by omega
    obtain ⟨B, S, D, -, -, cardD, -, hD, -⟩ := Internal.credited_pieces h.genesis
      h.parameters.lookahead (y := ⟨fork, counted⟩) (h.beforePq)
      (Internal.Setting.delay h) highC
      ((getCurrentEpoch counted).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch split).toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      shared tailC h.altair periods
    have inD : T ⊆ D := fun i member => hD i (by
      have := positive i member
      rw [Internal.topUpScan_of_electra tailC electra] at this
      omega)
    have cardD' : D.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat) := cardD
    refine (Finset.card_le_card inD).trans (cardD'.trans ?_)
    rw [Internal.depositRecipients_of_electra config pulled anc fin electra, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · -- Before Electra no epoch pass applies a deposit, and a block applies `MAX_DEPOSITS`.
    have before : fork < .pectra := Nat.lt_of_not_le electra
    have slots := h.twoSlots
    obtain ⟨E, cardE, hE⟩ := Internal.run_block_deposit_keys_pre tailC before highC
    have inE : T ⊆ E := fun i member => hE i (by
      have := positive i member
      have zero := Internal.slotDeposit_zero_pre h.genesis shared tailC before
        (Internal.Setting.delay h) i highC
      unfold Internal.topUpScan at this
      omega)
    -- The blocks of the run are at most one for each slot of its epochs.
    have blocks : tailC.blockCount ≤
        ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat := by
      have count := tailC.blockCount_le_epochs (show 0 < preset.SLOTS_PER_EPOCH.toNat by omega)
      have same : (getCurrentEpoch counted).toNat + 1 - (getCurrentEpoch split).toNat =
          (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat + 1 := by omega
      rw [same] at count
      exact count
    refine (Finset.card_le_card inE).trans (cardE.trans ?_)
    rw [Internal.depositRecipients_eq]
    simp only [electra, ↓reduceIte]
    calc preset.MAX_DEPOSITS.toNat * tailC.blockCount
        ≤ preset.MAX_DEPOSITS.toNat * ((pinTerms config pulled anc fin).depthFin *
            preset.SLOTS_PER_EPOCH.toNat) :=
          Nat.mul_le_mul_left _ (blocks.trans (Nat.mul_le_mul_right _ epochs))
      _ = _ := by ring

/-- The split's keys with a deposit bound and the created keys that C slashes fit the recipients. -/
theorem whist_count
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- Each key created on C's branch and slashed there has a positive deposit scan on C's run.
    (created : ∀ i ∈ (Internal.slashedOnC split counted).filter
        (fun i => ¬ i < split.validators.data.size),
      0 < (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) i highC tailC) +
        Internal.topUpScan tailC highC i) :
    -- Count the keys of the split's registry slashed on C with a positive deposit bound.
    ((((Internal.slashedOnC split counted).filter
          (fun i => i < split.validators.data.size)).filter
            (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card +
        -- Add the keys created and slashed on C's branch that are active at C.
        (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
            split.validators.data.size)).filter
          (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).card +
        -- Add those that are not active at C.
        (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
            split.validators.data.size)).filter
          (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true)).card) ≤
      -- The count is at most the deposit recipients of each epoch from `fin` through R's next.
      (pinTerms config pulled anc fin).depthFin *
        (pinTerms config pulled anc fin).depositRecipients := by
  -- A key whose deposit bound is positive has a positive deposit scan.
  classical
  have apart : Disjoint
      (((Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size)).filter
        (fun i => 0 < Internal.depPreAt tailC highC eventsC i))
      ((Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size)) :=
    Finset.disjoint_left.mpr fun i registry beyond =>
      (Finset.mem_filter.mp beyond).2 (Finset.mem_filter.mp (Finset.mem_filter.mp registry).1).2
  have all := Internal.deposit_scan_card_le h tailC highC
    ((((Internal.slashedOnC split counted).filter (fun i => i < split.validators.data.size)).filter
        (fun i => 0 < Internal.depPreAt tailC highC eventsC i)) ∪
      (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size))
    fun i member => by
      rcases Finset.mem_union.mp member with deposited | beyond
      · exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp deposited).2
          (Internal.depPreAt_le_scan tailC highC replayedC i)
      · exact created i beyond
  rw [Finset.card_union_of_disjoint apart] at all
  have split2 := Finset.card_filter_add_card_filter_not
    (s := (Internal.slashedOnC split counted).filter (fun i => ¬ i < split.validators.data.size))
    (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The whistleblower budget bounds the credits of any set of keys. -/
theorem flow_whist_of
    -- The setting of the pin's drift bound holds.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The shared run goes from the finalized state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- R's run goes from the split to the pulled state.
    (tail : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- The lists `eventsF` and `events` are any lists of events, and `high` is R's replay horizon.
    {eventsF events : List (BalanceEvent preset)} (high : ℕ)
    -- C's run goes from the split to the counted state, with the replay horizon `highC`.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of the counted state is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The balance events of C's run, for steps starting by epoch `highC + 1`, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The state `b` stands for the start of the split's epoch.
    {b : BeaconState preset fork}
    -- A charge in the split's own epoch also reads the credits of the run `pre` to the split.
    (pre : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    -- The list `eventsP` is any list of balance events.
    {eventsP : List (BalanceEvent preset)}
    -- A key of the split's registry is read at the bound that this hypothesis gives for it.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- It is asked at each step of C's branch, for each key of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- The key is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- The step slashes the key.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
          -- The key's effective balance before the step is at most its envelope plus the slack.
          effectiveAt a i ≤ Internal.whistleEnv (pinTerms config pulled anc fin) pulled anc fin i +
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    -- A key of the split's registry that C's branch slashes, with a departure charge, is read here.
    (registryCharge : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      -- It is asked at each step of C's branch, for each key of the split's registry.
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        -- The key is unslashed at the split.
        (split.validators.data[i]?.map (·.slashed)).getD false = false →
        -- The step slashes the key.
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        -- The key has a departure charge on C's run.
        (tailC.departureCharges.any fun c => c.index == i) = true →
          -- The key's effective balance before the step is at most its charge and its rise.
          effectiveAt a i ≤ Internal.chargeAmt tailC i + Internal.riseQ tailC highC i +
            -- Its proposer and whistleblower credits over `pre` and sync credits in `eventsP` add.
            (Internal.propN pre highC i + Internal.whistC pre highC i + Internal.syncCr eventsP i) +
            -- The slack adds to the bound too.
            Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
              high
              eventsC eventsF events fin i)
    (Sx Y Ck : ℕ)
    -- `Sx` sums per position the largest of the ceiling, balance and rise, exit bound and cap.
    (hSx : Sx = ∑ i ∈ (pinTerms config pulled anc fin).positions,
      max (max (max ((pinTerms config pulled anc fin).ebUp i)
        (balanceAt pulled i + (pinTerms config pulled anc fin).rise i))
        ((pinTerms config pulled anc fin).bF i)) (PinTerms.exitedCap anc pulled i))
    -- The keys read at the largest cap are at most the window's deposit recipients; `Y` pays them.
    (count : ((((Internal.slashedOnC split counted).filter
          (fun i => i < split.validators.data.size)).filter
            -- A key that received a deposit on C's branch is read at the largest cap of the fork.
            (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card +
        -- So is a key that was created there and is active at C.
        (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
            split.validators.data.size)).filter
          (fun i => isActiveAt counted (getCurrentEpoch counted) i = true)).card +
        -- So is a key that was created there and is not active at C.
        (((Internal.slashedOnC split counted).filter (fun i => ¬ i <
            split.validators.data.size)).filter
          (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true)).card) ≤
      -- The window has the deposit recipients of each epoch since the finalized state.
      (pinTerms config pulled anc fin).depthFin *
        (pinTerms config pulled anc fin).depositRecipients)
    -- This bounds the credits that the other keys of R's registry gain on C's branch.
    (slack : (∑ i ∈ ((Internal.slashedOnC split counted).filter
          (fun i => i < split.validators.data.size)).filter
            (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
        Internal.whistleSlack (pinTerms config pulled anc fin) tailC (fromFin.append tail) highC
          high
          eventsC eventsF events fin i) +
      -- The largest cap for each deposit recipient of the window is added.
      drawCap preset fork *
        ((pinTerms config pulled anc fin).depthFin *
          (pinTerms config pulled anc fin).depositRecipients) ≤
      -- The bound is twice the credits `Y` at eleven tenths and twice the bands `Ck`.
      2 * ((11 * Y + 9) / 10) + 2 * (Ck) +
        -- Their whistleblower credits count twice, as their rounding is at most their double.
        2 * ∑ i ∈ ((Internal.slashedOnC split counted).filter
          (fun i => i < split.validators.data.size)).filter
            (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
            Internal.whistC tailC highC i)
    -- The set `keys` is any set of keys.
    (keys : Finset ValidatorIndex) :
    -- The whistleblower credits of `keys` on C's run are at most the budget.
    ∑ v ∈ keys, Internal.whistC tailC highC v.toNat ≤
      -- The budget is units plus one times `Sx`, eleven tenths of `Y` rounded up, and `Ck`.
      ((pinTerms config pulled anc fin).slashUnits + 1) * (Sx + (11 * Y + 9) / 10 + Ck) /
        -- It divides by the whistleblower reward quotient less two.
        ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 2) := by
  -- The other keys' whistleblower credits are within the base too.
  --
  -- So the bound divides by the quotient less two.
  classical
  obtain ⟨toPulled⟩ := h.toPulled
  have grows : split.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps toPulled.chainSteps
  have core := whistle_core h fromFin tail high tailC highC endEpochC replayedC pre registry
    registryCharge
  obtain ⟨T1, hT1⟩ : ∃ T, T = (Internal.slashedOnC split counted).filter
      (fun i => i < split.validators.data.size) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = ((Internal.slashedOnC split counted).filter
      (fun i => ¬ i < split.validators.data.size)).filter
        (fun i => isActiveAt counted (getCurrentEpoch counted) i = true) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = ((Internal.slashedOnC split counted).filter
      (fun i => ¬ i < split.validators.data.size)).filter
        (fun i => ¬ isActiveAt counted (getCurrentEpoch counted) i = true) := ⟨_, rfl⟩
  rw [← hT1, ← hT2, ← hT3] at core
  rw [← hT1] at count slack
  rw [← hT2, ← hT3] at count
  have insideT1 : ∀ i ∈ T1, i < pulled.validators.data.size := fun i member => by
    rw [hT1] at member
    exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp member).2 grows
  have envSum := whistleEnv_sum_le h T1 insideT1
  rw [← hSx] at envSum
  have hW : 30 ≤ (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat :=
    h.facts.whistleblower fork
  set W := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat with hWd
  set M := drawCap preset fork with hM
  set t := pinTerms config pulled anc fin with ht
  have add2 : ∀ a b : ℕ, a / W + b / W ≤ (a + b) / W := fun a b =>
    (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self a W) (Nat.div_mul_le_self b W))
  -- the registry keys without a deposit on C's branch pay their bound and their credits
  have x1 : ∑ i ∈ T1, min (whistleRead t pulled anc counted tailC (fromFin.append tail) pre highC
        high eventsC eventsF events eventsP fin i) M ≤
      (∑ i ∈ T1, Internal.whistleEnv t pulled anc fin i) +
        (∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
          Internal.whistleSlack t tailC (fromFin.append tail) highC high eventsC eventsF events fin
            i) +
        M * (T1.filter (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not T1
      (fun i => 0 < Internal.depPreAt tailC highC eventsC i)]
    have deposited : ∑ i ∈ T1.filter (fun i => 0 < Internal.depPreAt tailC highC eventsC i),
        min (whistleRead t pulled anc counted tailC (fromFin.append tail) pre highC high eventsC
          eventsF events eventsP fin i) M ≤
          M * (T1.filter (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card :=
      (Finset.sum_le_sum fun i _ => min_le_right _ _).trans (by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
    have quiet : ∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
        min (whistleRead t pulled anc counted tailC (fromFin.append tail) pre highC high eventsC
          eventsF events eventsP fin i) M ≤
          (∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
            Internal.whistleEnv t pulled anc fin i) +
          ∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
            Internal.whistleSlack t tailC (fromFin.append tail) highC high eventsC eventsF events
              fin i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        (min_le_left _ _).trans (whistleRead_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have sub : ∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
        Internal.whistleEnv t pulled anc fin i ≤
        ∑ i ∈ T1, Internal.whistleEnv t pulled anc fin i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have x2 : ∑ i ∈ T2, min (createdCeil t tailC highC eventsC i) M ≤ M * T2.card :=
    (Finset.sum_le_sum fun i _ => min_le_right _ _).trans (by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  have x3 : ∑ i ∈ T3, min (Internal.chargeAmt tailC i + whistleExtra t tailC highC eventsC i) M ≤
      M * T3.card :=
    (Finset.sum_le_sum fun i _ => min_le_right _ _).trans (by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
  have paid : M * (T1.filter (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card +
      M * T2.card + M * T3.card ≤ M * (t.depthFin * t.depositRecipients) := by
    have := Nat.mul_le_mul_left M count
    rwa [Nat.mul_add, Nat.mul_add] at this
  -- the numerator of the three sums, which every set of keys is bounded by over `W`
  obtain ⟨N, hN⟩ : ∃ N, N = (∑ i ∈ T1, Internal.whistleEnv t pulled anc fin i) +
      (∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
        Internal.whistleSlack t tailC (fromFin.append tail) highC high eventsC eventsF events fin
          i) +
      M * (T1.filter (fun i => 0 < Internal.depPreAt tailC highC eventsC i)).card + M * T2.card +
        M * T3.card :=
    ⟨_, rfl⟩
  have bound : ∀ S' : Finset ValidatorIndex, ∑ v ∈ S', Internal.whistC tailC highC v.toNat ≤ N / W
    := by
    intro S'
    refine (core S').trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (sum_div_le T1 _ W) (sum_div_le T2 _ W))
      (sum_div_le T3 _ W)).trans ?_
    refine ((Nat.add_le_add_right (add2 _ _) _).trans (add2 _ _)).trans ?_
    refine Nat.div_le_div_right ?_
    omega
  -- the whistleblower credits of the keys in the numerator are bounded by the base itself
  have within := h.countedIndexable
  have credits : ∑ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
      Internal.whistC tailC highC i ≤ N / W := by
    have small : ∀ i ∈ T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i),
        i < 2 ^ 64 :=
      fun i member => by
        have inT1 := (Finset.mem_filter.mp member).1
        rw [hT1] at inT1
        have inSlashed := (Finset.mem_filter.mp inT1).1
        unfold Internal.slashedOnC at inSlashed
        exact (Finset.mem_range.mp (Finset.mem_filter.mp inSlashed).1).trans_le within
    have image := bound
      ((T1.filter (fun i => ¬ 0 < Internal.depPreAt tailC highC eventsC i)).image UInt64.ofNat)
    rwa [Internal.sum_image_ofNat _ small] at image
  -- `N` is at most the numerator that `otherCredits` pays, with the credits counted twice
  have kPos : 1 ≤ t.slashUnits := by
    rw [ht, Internal.slashUnits_eq]
    exact le_max_left _ _
  have twice : 2 * ((11 * Y + 9) / 10 + Ck) ≤ (t.slashUnits + 1) * ((11 * Y + 9) / 10 + Ck) :=
    Nat.mul_le_mul_right _ (by omega)
  have numerator : N ≤ (t.slashUnits + 1) * (Sx + (11 * Y + 9) / 10 +
      Ck) + 2 * (N / W) := by
    rw [Nat.add_assoc Sx, Nat.mul_add]
    omega
  refine (bound keys).trans ?_
  refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
  have shape : N / W * W ≤ N := Nat.div_mul_le_self N W
  have split2 : N / W * W = N / W * (W - 2) + N / W * 2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

end Internal

end Terms

end PinDrift
end EthLib.Consensus.Models.Network
