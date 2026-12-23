module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Branch
import EthLib.Consensus.Proofs.Transition.EpochReads

/-!
# The proposer and sync credits of one epoch

The proposer rewards and the sync rewards of an epoch fit the issuance envelope of its total.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-! ## The proposer and sync credits of one epoch

From Altair, an attestation pays its proposer for each flag that it newly sets.

So the proposer credits of an epoch are bounded by a potential over two sets of keys.
-/

/-- The weights of the flags that are set. -/
def flagWeight (flags : ParticipationFlags) : Nat :=
  ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
    if hasFlag flags flag.val.toUInt64 then PARTICIPATION_FLAG_WEIGHTS[flag].toNat else 0).sum

/-- The weight of an entry of the flags, with a missing entry counted as every flag set. -/
def entryWeight (entry : Option ParticipationFlags) : Nat :=
  -- A missing entry counts as every flag set, so that no step can lower the potential.
  (entry.map flagWeight).getD 54

/-- The flag potential of a state: the weighted flags of the two sets of keys.

Each key counts its base reward, in the flags of the previous epoch or of the current one. -/
def flagPotential (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat)
    (u : ForkedBeaconState preset) : Nat :=
  -- Each key of the first set weighs its base reward times the weights of its flags.
  --
  -- Those flags are the ones of the previous epoch.
  --
  -- Each key of the second set weighs the same, with its flags of the current epoch.
  if altair : .altair ≤ u.fork then
    ∑ i ∈ previous,
        entryWeight ((u.state.previousEpochParticipation altair).data[i.toNat]?) * base i +
      ∑ i ∈ current,
        entryWeight ((u.state.currentEpochParticipation altair).data[i.toNat]?) * base i
  else 0

/-- The credit limits of the events of one source. -/
def sourceCredits (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.creditLimit else 0).sum

theorem sourceCredits_append (source : BalanceSource)
    (first second : List (BalanceEvent preset)) :
    sourceCredits source (first ++ second) =
      sourceCredits source first + sourceCredits source second := by
  simp [sourceCredits]

/-- The debit limits of the events of one source. -/
def sourceDebits (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.debitLimit else 0).sum

theorem sourceDebits_append (source : BalanceSource)
    (first second : List (BalanceEvent preset)) :
    sourceDebits source (first ++ second) =
      sourceDebits source first + sourceDebits source second := by
  simp [sourceDebits]

private theorem finRange_flags :
    List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl

private theorem flagWeights_sum :
    PARTICIPATION_FLAG_WEIGHTS[(⟨0, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨2, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length)].toNat =
      54 := rfl

/-- An entry weighs at most `54`, the sum of the weights.

The source, target and head weights are 14, 26 and 14 of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem entryWeight_le (entry : Option ParticipationFlags) : entryWeight entry ≤ 54 := by
  -- So the potential never exceeds `54` times the base rewards.
  cases entry with
  | none => exact Nat.le_refl _
  | some flags =>
    have weights := flagWeights_sum
    simp only [entryWeight, Option.map_some, Option.getD_some, flagWeight, finRange_flags,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> split <;> split <;> omega

/-- Setting the earned flags raises the weight by the weights of the newly set ones. -/
private theorem flagWeight_set {old new : ParticipationFlags} {earned : List UInt64}
    (set : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length, hasFlag new flag.val.toUInt64 =
      (hasFlag old flag.val.toUInt64 || decide (flag.val.toUInt64 ∈ earned))) (base : Nat) :
    flagWeight new * base = flagWeight old * base +
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
        if flag.val.toUInt64 ∈ earned ∧ hasFlag old flag.val.toUInt64 = false then
          base * PARTICIPATION_FLAG_WEIGHTS[flag].toNat else 0).sum := by
  -- Each flag adds its weight once set, and it is newly set when earned and not held before.
  have term (held : Bool) (earnedFlag : Prop) [Decidable earnedFlag] (weight : Nat) :
      (if (held || decide earnedFlag) = true then weight else 0) * base =
        (if held = true then weight else 0) * base +
          (if earnedFlag ∧ held = false then base * weight else 0) := by
    cases held <;> by_cases chosen : earnedFlag <;> simp [chosen, Nat.mul_comm]
  have zero := set ⟨0, by decide⟩
  have one := set ⟨1, by decide⟩
  have two := set ⟨2, by decide⟩
  simp only [flagWeight, finRange_flags, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_mul]
  rw [zero, one, two, term, term, term]
  ring

/-- Setting the flags of some attesters raises the weighted flags of a set of keys. -/
private theorem participation_gain {f : Fork} {s : BeaconState preset f} {total : Gwei}
    -- The earned flags, the attesters, the flags before, and the flags after with the numerator.
    {earned : List UInt64} {attesters : List ValidatorIndex}
    {participation : EpochParticipation preset f} {result : EpochParticipation preset f × Gwei}
    -- No attester is listed twice.
    (distinct : (attesters.map UInt64.toNat).Nodup)
    -- Setting the earned flags of each attester in turn gives new flags and a numerator.
    (computed : attesters.foldlM (addAttesterFlags s total earned) (participation, 0) =
      .ok result)
    -- A set of keys, and a weight for each key.
    (keys : Finset ValidatorIndex) (base : ValidatorIndex → Nat)
    -- The keys hold every attester.
    (among : ∀ a ∈ attesters, a ∈ keys)
    -- Each base reward that the attestation reads is at most the weight of its key.
    (based : ∀ a ∈ attesters, ∀ reward, getBaseReward s total a = .ok reward →
      reward.toNat ≤ base a) :
    -- The weighted flags of the keys rise by at least the numerator of the attestation.
    ∑ i ∈ keys, entryWeight (participation.data[i.toNat]?) * base i + result.2.toNat ≤
      ∑ i ∈ keys, entryWeight (result.1.data[i.toNat]?) * base i := by
  classical
  obtain ⟨keptOthers, shares, named, facts, sum⟩ := foldlM_addAttesterFlags distinct computed
  have flagsAfter := foldlM_addAttesterFlags_hasFlag distinct computed
  -- The weights of the flags that the attestation sets for one attester.
  let gain (a : ValidatorIndex) : Nat :=
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
      if flag.val.toUInt64 ∈ earned ∧
          hasFlag ((participation.data[a.toNat]?).getD 0) flag.val.toUInt64 = false then
        base a * PARTICIPATION_FLAG_WEIGHTS[flag].toNat else 0).sum
  -- The numerator reads a base reward only for a newly set flag, so it is at most the gain.
  have shared : result.2.toNat ≤ ∑ a ∈ attesters.toFinset, gain a := by
    rw [sum, List.sum_toFinset _ (List.Nodup.of_map _ distinct), ← named, List.map_map]
    simp only [UInt64.toNat_zero, Nat.zero_add]
    apply List.sum_le_sum
    intro share member
    obtain ⟨found, reads⟩ := facts share member
    have inside : share.1 ∈ attesters := named ▸ List.mem_map_of_mem member
    simp only [Function.comp, gain, found, Option.getD_some, newFlagsNumerator]
    apply List.sum_le_sum
    intro flag _
    split_ifs with newly
    · exact Nat.mul_le_mul_right _ (based share.1 inside _ (reads flag newly.1 newly.2))
    · exact Nat.le_refl _
  -- Each attester gains exactly its newly set flags, and every other key keeps its entry.
  have each (i : ValidatorIndex) : entryWeight (participation.data[i.toNat]?) * base i +
      (if i ∈ attesters.toFinset then gain i else 0) ≤
      entryWeight (result.1.data[i.toNat]?) * base i := by
    split_ifs with chosen
    · obtain ⟨old, new, found, after, set⟩ := flagsAfter i (List.mem_toFinset.mp chosen)
      simp only [entryWeight, found, after, Option.map_some, Option.getD_some, gain]
      rw [flagWeight_set set]
    · rw [keptOthers i.toNat fun a member same =>
        chosen (List.mem_toFinset.mpr (UInt64.toNat_inj.mp same ▸ member)), Nat.add_zero]
  calc ∑ i ∈ keys, entryWeight (participation.data[i.toNat]?) * base i + result.2.toNat
      ≤ ∑ i ∈ keys, entryWeight (participation.data[i.toNat]?) * base i +
          ∑ i ∈ keys, (if i ∈ attesters.toFinset then gain i else 0) := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun a member =>
          among a (List.mem_toFinset.mp member)]
        exact Nat.add_le_add_left shared _
    _ = ∑ i ∈ keys, (entryWeight (participation.data[i.toNat]?) * base i +
          (if i ∈ attesters.toFinset then gain i else 0)) := Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => each i

/-- An attestation raises the flag potential by at least `448` times its proposer credit.

The 448 is `(64 - 8) * 64 / 8`, from the proposer weight 8 and the denominator 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem attestation_flagPotential {f : Fork} {u u' : BeaconState preset f}
    -- The fork is Altair or later, so the attestation sets participation flags.
    (altair : .altair ≤ f)
    -- The attestation, the slot of the parent block, and a proposer credit.
    {att : Attestation preset f} {parent : Slot} {credit : Nat}
    -- The attestation takes the state `u` to `u'`.
    (ok : processAttestation config checks u parent att = .ok u')
    -- The proposer credit, recomputed from the newly set flags, is `credit`.
    (credited : attestationCredit config u att parent = .ok credit)
    -- Two sets of keys, and a weight for each key.
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    -- The first set holds the keys active at the previous epoch of `u`.
    (previousActive : ∀ i ∈ getActiveValidatorIndices u (getPreviousEpoch u), i ∈ previous)
    -- The second set holds the keys active at the current epoch of `u`.
    (currentActive : ∀ i ∈ getActiveValidatorIndices u (getCurrentEpoch u), i ∈ current)
    -- The base reward of each key of the two sets is at most its weight.
    (based : ∀ total i reward, i ∈ previous ∨ i ∈ current →
      getTotalActiveBalance u = .ok total → getBaseReward u total i = .ok reward →
      reward.toNat ≤ base i) :
    -- The rise is at least the numerator of the credit, which is `448` times that credit.
    flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
      flagPotential previous current base ⟨f, u'⟩ := by
  rw [processAttestation_of_altair altair] at ok
  -- The step ends with the proposer reward, then from Gloas writes only the builder payments.
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
  rw [run.result_writes]
  -- The flags of the epoch are generalized below, so the fact of the fold is named here.
  have flagsOk := run.foldedOk
  -- The credit is the numerator over `448`, rounding down.
  have value : attestationCredit config u att parent = .ok (run.numerator /
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)).toNat := by
    simp only [attestationCredit, altair, ↓reduceDIte, liftAccessor, run.earnedOk, run.totalOk,
      run.attestersOk, Except.mapError, bind, Except.bind, flagsOk]
    rfl
  obtain rfl := Except.ok.inj (credited.symm.trans value)
  have scaled : 448 * (run.numerator /
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)).toNat ≤
      run.numerator.toNat := by
    rw [UInt64.toNat_div, show ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT : UInt64).toNat = 448 from rfl, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  -- The state after the proposer reward is the state with the new flags and one balance set.
  obtain ⟨_, raised⟩ := setBalance_ok set
  rw [raised]
  have distinct := getAttestingIndices_nodup run.attestersOk
  -- Each attester is in a committee of the target, so it is active at the target.
  have active (a : ValidatorIndex) (member : a ∈ run.attesters) :
      a ∈ getActiveValidatorIndices u att.data.target.epoch := by
    obtain ⟨_, _, _, committeeOk, inCommittee⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices run.attestersOk member
    rw [run.slotEpochOk]
    exact mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk inCommittee
  -- The target is the previous or the current epoch of `u`, so the attesters lie in the two sets.
  have reads (keys : Finset ValidatorIndex) (inKeys : ∀ a ∈ run.attesters, a ∈ keys)
      (side : ∀ a ∈ keys, a ∈ previous ∨ a ∈ current) :
      ∀ a ∈ run.attesters, ∀ reward, getBaseReward u run.total a = .ok reward →
        reward.toNat ≤ base a :=
    fun a member reward rewardOk =>
      based run.total a reward (side a (inKeys a member)) run.totalOk rewardOk
  simp only [flagPotential, altair, ↓reduceDIte, BeaconState.putBalance]
  by_cases chosen : (att.data.target.epoch == getCurrentEpoch u) = true
  · -- The attestation sets flags of the current epoch.
    have target : att.data.target.epoch = getCurrentEpoch u := beq_iff_eq.mp chosen
    simp only [chosen, ↓reduceIte] at flagsOk
    have inKeys (a : ValidatorIndex) (member : a ∈ run.attesters) : a ∈ current :=
      currentActive a (target ▸ active a member)
    have gain := participation_gain distinct flagsOk current base inKeys
      (reads current inKeys fun _ member => .inr member)
    dsimp only at gain
    simp only [setEpochParticipation, chosen, ↓reduceIte]
    omega
  · -- The attestation sets flags of the previous epoch.
    have target : att.data.target.epoch = getPreviousEpoch u :=
      run.recentOk.resolve_right fun same => chosen (beq_iff_eq.mpr same)
    simp only [chosen, Bool.false_eq_true, ↓reduceIte] at flagsOk
    have inKeys (a : ValidatorIndex) (member : a ∈ run.attesters) : a ∈ previous :=
      previousActive a (target ▸ active a member)
    have gain := participation_gain distinct flagsOk previous base inKeys
      (reads previous inKeys fun _ member => .inl member)
    dsimp only at gain
    simp only [setEpochParticipation, chosen, Bool.false_eq_true, ↓reduceIte]
    omega

/-- A step that keeps or zeroes each byte of flags keeps or raises the flag potential. -/
private theorem flagPotential_le_of_flags {f : Fork} {a b : BeaconState preset f}
    -- From Altair, each byte of flags after the step is the one before, or zero past the registry.
    (flags : FlagsKeptOrZero a b) {previous current : Finset ValidatorIndex}
    {base : ValidatorIndex → Nat}
    -- Every key of the two sets is inside the registry before the step, where no byte is zeroed.
    (inside : ∀ i ∈ previous ∪ current,
      i.toNat < a.validators.data.size) :
    -- The flag potential after the step is at least the one before.
    flagPotential previous current base ⟨f, a⟩ ≤ flagPotential previous current base ⟨f, b⟩ := by
  -- No step clears a flag, so each flag is set at most once and no step lowers the potential.
  simp only [flagPotential]
  split
  · rename_i altair
    -- An entry kept by the step weighs as before, and a missing one weighs the most.
    have entry {before after : Option ParticipationFlags} (position : Nat)
        (small : position < a.validators.data.size)
        (read : ∀ value, after = some value →
          before = some value ∨ value = 0 ∧ a.validators.data.size ≤ position) :
        entryWeight before ≤ entryWeight after := by
      cases found : after with
      | none => exact entryWeight_le _
      | some value =>
        rcases read value found with same | ⟨_, late⟩
        · rw [same]
        · omega
    apply Nat.add_le_add
    · exact Finset.sum_le_sum fun i member => Nat.mul_le_mul_right _
        (entry i.toNat (inside i (Finset.mem_union_left _ member))
          fun value => (flags altair i.toNat value).1)
    · exact Finset.sum_le_sum fun i member => Nat.mul_le_mul_right _
        (entry i.toNat (inside i (Finset.mem_union_right _ member))
          fun value => (flags altair i.toNat value).2)
  · exact Nat.le_refl _

/-- No event of a list is a penalty or an inactivity event. -/
def PenaltyFree (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source ≠ .penalties ∧ e.source ≠ .inactivity

theorem PenaltyFree.append {left right : List (BalanceEvent preset)}
    (one : PenaltyFree left) (two : PenaltyFree right) : PenaltyFree (left ++ right) :=
  fun e member => (List.mem_append.mp member).elim (one e) (two e)

/-- The facts that a replay of a block keeps, from the start `b` of the block.

The potential rises by `448` times the proposer credits.

The 448 is `(64 - 8) * 64 / 8`, from the proposer weight 8 and the denominator 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights.

No sync credit and no sync debit is recorded yet.

The registry does not shrink. -/
def BlockKept {f : Fork} (b : BeaconState preset f)
    (previous current : Finset ValidatorIndex)
    (base : ValidatorIndex → Nat) (pre : BalanceReplay preset f) : Prop :=
  flagPotential previous current base ⟨f, b⟩ + 448 * sourceCredits .rewards pre.2 ≤
      flagPotential previous current base ⟨f, pre.1⟩ ∧
    sourceCredits .sync pre.2 = 0 ∧ sourceDebits .sync pre.2 = 0 ∧
    b.validators.data.size ≤ pre.1.validators.data.size

/-- A replayed step that forms a block frame and records no reward, sync credit or sync debit. -/
theorem BlockKept.step {f : Fork} {b : BeaconState preset f}
    -- Two sets of keys, and a weight for each key.
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    -- Each key lies in the registry at the start `b` of the block.
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- The replay so far, the state after the step, and the events that the step adds.
    {pre : BalanceReplay preset f} {u : BeaconState preset f} {added : List (BalanceEvent preset)}
    -- The replay so far keeps the facts of the block.
    (held : BlockKept b previous current base pre)
    -- The step is a block frame: the registry does not shrink, each flag byte stays or is a new 0.
    (frame : BlockFrame pre.1 u)
    -- The added events record no reward credit.
    (quiet : sourceCredits .rewards added = 0)
    -- The added events record no sync credit.
    (silent : sourceCredits .sync added = 0)
    -- The added events record no sync debit.
    (mute : sourceDebits .sync added = 0) :
    -- The replay after the step keeps the facts of the block.
    BlockKept b previous current base (u, pre.2 ++ added) := by
  have raised := flagPotential_le_of_flags (base := base) frame.flags
    fun i member => Nat.lt_of_lt_of_le (inside i member) held.2.2.2
  refine ⟨?_, ?_, ?_, held.2.2.2.trans frame.registryGrows⟩
  · simp only [sourceCredits_append, quiet, Nat.add_zero]
    exact held.1.trans raised
  · simp only [sourceCredits_append, silent, held.2.1]
  · simp only [sourceDebits_append, mute, held.2.2.1]

private theorem BlockKept.carry {f : Fork} {b : BeaconState preset f}
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    (frame : ∀ x y, action x = .ok y → BlockFrame x y) {pre post : BalanceReplay preset f}
    (ok : carryBalance action pre = .ok post) (held : BlockKept b previous current base pre) :
    BlockKept b previous current base post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨u, computed, rfl⟩ := ok
  have kept := held.step inside (frame _ _ computed) (added := []) rfl rfl rfl
  rwa [List.append_nil] at kept

private theorem BlockKept.record {f : Fork} {b : BeaconState preset f}
    -- Two sets of keys, and a weight for each key.
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    -- Each key lies in the registry at the start `b` of the block.
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- The source of the event, its credit and debit limits, and the step itself.
    {source : BalanceSource}
    {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    -- Each successful run of the step is a block frame.
    (frame : ∀ x y, action x = .ok y → BlockFrame x y)
    -- The replay before and after the step.
    {pre post : BalanceReplay preset f}
    -- The step runs and records one event of its source with its limits.
    (ok : recordBalance source limits action pre = .ok post)
    -- The source is neither the rewards nor the sync committee.
    (other : source ≠ .rewards ∧ source ≠ .sync)
    -- The replay before the step keeps the facts of the block.
    (held : BlockKept b previous current base pre) :
    -- The replay after the step keeps them too.
    BlockKept b previous current base post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, u, computed, rfl⟩ := ok
  exact held.step inside (frame _ _ computed) (by simp [sourceCredits, other.1])
    (by simp [sourceCredits, other.2]) (by simp [sourceDebits, other.2])

private theorem BlockKept.fold {f : Fork} {b : BeaconState preset f}
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat} {α : Type}
    {step : BalanceReplay preset f → α → Except TransitionError (BalanceReplay preset f)}
    (kept : ∀ pre x post, step pre x = .ok post → BlockKept b previous current base pre →
      BlockKept b previous current base post)
    {items : List α} {pre post : BalanceReplay preset f} (ok : items.foldlM step pre = .ok post)
    (held : BlockKept b previous current base pre) : BlockKept b previous current base post :=
  foldlM_ok_invariant (BlockKept b previous current base) (fun _ _ _ prior computed =>
    kept _ _ _ computed prior) held ok

/-- The steps of a block before its attestations keep the effective balances and the activity. -/
def SiteKept {f : Fork} (b : BeaconState preset f) (pre : BalanceReplay preset f) : Prop :=
  EffectiveKept b pre.1 ∧ ActiveStep b pre.1 ∧ b.validators.data.size ≤ pre.1.validators.data.size

/-- A step of a block that keeps the effective balances and the activity, and is a block frame. -/
private def SiteStep {f : Fork} (x y : BeaconState preset f) : Prop :=
  BlockFrame x y ∧ EffectiveKept x y ∧ ActiveStep x y

theorem SiteKept.step {f : Fork} {b : BeaconState preset f}
    {pre : BalanceReplay preset f} {u : BeaconState preset f} (held : SiteKept b pre)
    (effective : EffectiveKept pre.1 u) (active : ActiveStep pre.1 u)
    (grows : pre.1.validators.data.size ≤ u.validators.data.size)
    (added : List (BalanceEvent preset)) : SiteKept b (u, added) :=
  ⟨EffectiveKept.trans held.1 effective held.2.2, held.2.1.trans active, held.2.2.trans grows⟩

private theorem SiteKept.carry {f : Fork} {b : BeaconState preset f}
    -- Two sets of keys, and a weight for each key.
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    -- Each key lies in the registry at the start `b` of the block.
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- The step itself.
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    -- Each successful run is a block frame that keeps the effective balances and the activity.
    (step : ∀ x y, action x = .ok y → SiteStep x y)
    -- The replay before and after the step.
    {pre post : BalanceReplay preset f}
    -- The step runs and records no event.
    (ok : carryBalance action pre = .ok post)
    -- The replay before the step keeps the facts of the block, the effective balances and activity.
    (held : BlockKept b previous current base pre ∧ SiteKept b pre) :
    -- The replay after the step keeps both.
    BlockKept b previous current base post ∧ SiteKept b post := by
  refine ⟨held.1.carry inside (fun x y computed => (step x y computed).1) ok, ?_⟩
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨u, computed, rfl⟩ := ok
  have kept := step _ _ computed
  exact held.2.step kept.2.1 kept.2.2 kept.1.registryGrows _

private theorem SiteKept.record {f : Fork} {b : BeaconState preset f}
    -- Two sets of keys, and a weight for each key.
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    -- Each key lies in the registry at the start `b` of the block.
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- The source of the event, its credit and debit limits, and the step itself.
    {source : BalanceSource}
    {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    -- Each successful run is a block frame that keeps the effective balances and the activity.
    (step : ∀ x y, action x = .ok y → SiteStep x y)
    -- The replay before and after the step.
    {pre post : BalanceReplay preset f}
    -- The step runs and records one event of its source with its limits.
    (ok : recordBalance source limits action pre = .ok post)
    -- The source is neither the rewards nor the sync committee.
    (other : source ≠ .rewards ∧ source ≠ .sync)
    -- The replay before the step keeps the facts of the block, the effective balances and activity.
    (held : BlockKept b previous current base pre ∧ SiteKept b pre) :
    -- The replay after the step keeps both.
    BlockKept b previous current base post ∧ SiteKept b post := by
  refine ⟨held.1.record inside (fun x y computed => (step x y computed).1) ok other, ?_⟩
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, u, computed, rfl⟩ := ok
  have kept := step _ _ computed
  exact held.2.step kept.2.1 kept.2.2 kept.1.registryGrows _

/-- Move a fork-conditional replay before its common continuation. -/
theorem except_dite_bind {α β : Type} (p : Prop) [Decidable p]
    (yes : p → Except TransitionError α) (no : ¬p → Except TransitionError α)
    (next : α → Except TransitionError β) :
    (if h : p then yes h >>= next else no h >>= next) =
      ((if h : p then yes h else no h) >>= next) := by
  split <;> rfl

/-- Before Gloas, a block replay raises the flag potential by `448` times its proposer credits.

The 448 is `(64 - 8) * 64 / 8`, from the proposer weight 8 and the denominator 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem block_credits_generic {f : Fork} {b t : BeaconState preset f}
    -- The fork is before Gloas.
    (early : f < .glamsterdam)
    -- The fork is Altair or later.
    (altair : .altair ≤ f)
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    {events : List (BalanceEvent preset)}
    -- The balance replay of the block from `b` ends at `t` with the list `events`.
    (replay : blockBalanceReplay (config := config) (checks := checks) early engine b block =
      .ok (t, events)) :
    -- The total is the one after the block, which the sync aggregate reads.
    ∃ total perIncrement, getTotalActiveBalance t = .ok total ∧
      -- The base reward per increment is read from that total.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- For any two sets of keys and a weight for each key, the rest holds.
      ∀ (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat)
    -- Each key lies in the registry at the start `b` of the block.
    (_inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- Each attestation must raise the potential, at every state that keeps the start of the block.
    (_attest : ∀ {u u' : BeaconState preset f} {att : Attestation preset f} {credit : Nat},
      -- The state `u` keeps the effective balances and the activity of the start of the block.
      EffectiveKept b u → ActiveStep b u →
      -- The attestation runs at `u`, at the slot of the block header, and gives `u'`.
      processAttestation config checks u b.latestBlockHeader.slot att = .ok u' →
      -- Its proposer credit at `u` is `credit`.
      attestationCredit config u att b.latestBlockHeader.slot = .ok credit →
      -- The potential at `u`, plus `448` times that credit, is at most the potential at `u'`.
      flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
        flagPotential previous current base ⟨f, u'⟩),
    -- The potential at `b`, plus `448` times the proposer credits, is at most the one at `t`.
    flagPotential previous current base ⟨f, b⟩ + 448 * sourceCredits .rewards events ≤
        flagPotential previous current base ⟨f, t⟩ ∧
      -- Its sync credit, times `28` per epoch slot, is at most the issuance envelope of the total.
      sourceCredits .sync events * (28 * preset.SLOTS_PER_EPOCH.toNat) ≤
        preset.epochIssuanceBeforeAltair total.toNat ∧
      -- Its sync debit limit is at most its sync credit limit.
      sourceDebits .sync events ≤ sourceCredits .sync events ∧
      -- An epoch has at least one slot.
      (sourceCredits .sync events = 0 ∨ 0 < preset.SLOTS_PER_EPOCH.toNat) := by
  -- The sync aggregate of each block pays at most the issuance envelope over `28` per slot.
  have normalized := replay
  unfold blockBalanceReplay at normalized
  -- Before Gloas the block holds its sync aggregate.
  have during : .altair ≤ f ∧ f < .pq := ⟨altair, Nat.lt_trans early (by decide)⟩
  simp only [during, and_self, ↓reduceDIte] at normalized
  simp only [← bind_assoc, except_dite_bind] at normalized
  simp only [bind_assoc] at normalized
  simp only [bind_ok_iff, ensure_ok_iff] at normalized
  obtain ⟨headed, headedOk, executed, executedOk, revealed, revealedOk, voted, votedOk, _, _, _,
    _, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, deposited, depositedOk,
    exited, exitedOk, changed, changedOk, consolidated, requestsOk, syncOk⟩ := normalized
  simp only [recordBalance, syncAggregateLimits, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at syncOk
  obtain ⟨⟨credit, debit⟩, limitsOk, u, synced, rfl, rfl⟩ := syncOk
  obtain ⟨balances, rfl⟩ := processSyncAggregate_eq synced
  obtain ⟨reward, rewardOk, proposer, proposerOk, rfl, rfl⟩ := limitsOk
  have reads := rewardOk
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok] at reads
  obtain ⟨total, totalEnd, perIncrement, per, _⟩ := reads
  refine ⟨total, perIncrement, totalEnd, per, ?_⟩
  intro previous current base inside attest
  have start : BlockKept b previous current base (b, []) ∧ SiteKept b (b, []) :=
    ⟨⟨by simp [sourceCredits], rfl, rfl, Nat.le_refl _⟩,
      EffectiveKept.refl _, .refl _,
      Nat.le_refl _⟩
  -- The steps before the attestations keep the effective balances and the activity.
  have one := SiteKept.carry inside (fun _ _ ok => ⟨frame_processBlockHeader ok,
    effectiveKept_data (by obtain ⟨_, _, same⟩ := processBlockHeader_eq ok; rw [same]),
    activeStep_processBlockHeader ok⟩) headedOk start
  have two : BlockKept b previous current base executed ∧ SiteKept b executed := by
    split at executedOk
    · exact SiteKept.record inside (fun _ _ ok =>
        ⟨frame_processBlockExecution ok,
          effectiveKept_data (congrArg (·.data) (processBlockExecution_validators ok)),
          activeStep_processBlockExecution ok⟩) executedOk (by decide) one
    · cases executedOk
      exact one
  have three := SiteKept.carry inside (fun _ _ ok => ⟨frame_processRandao ok,
    effectiveKept_data (by
      obtain ⟨_, same⟩ := processRandao_eq ok
      rw [same]), activeStep_processRandao ok⟩) revealedOk two
  have four := SiteKept.carry inside (fun _ _ ok => ⟨frame_processEth1Data ok,
    by obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
       exact effectiveKept_data (congrArg (·.validators.data) rest),
    activeStep_processEth1Data ok⟩) votedOk three
  have five := foldlM_ok_invariant
    (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
    (fun _ _ _ prior computed => SiteKept.record inside (fun _ _ ok =>
      ⟨frame_processProposerSlashing ok, effectiveKept_proposerSlashing ok,
        activeStep_processProposerSlashing ok⟩) computed (by decide) prior)
    four proposedOk
  have six := foldlM_ok_invariant
    (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
    (fun _ _ _ prior computed => SiteKept.record inside (fun _ _ ok =>
      ⟨frame_processAttesterSlashing ok, effectiveKept_attesterSlashing ok,
        activeStep_processAttesterSlashing ok⟩) computed (by decide) prior)
    five slashedOk
  -- Each attestation raises the potential by `448` times the credit that it records.
  have seven := foldlM_ok_invariant
    (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
    (fun pre _ _ prior computed => by
      simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨⟨credit, debit⟩, limitsOk, u, processed, rfl⟩ := computed
      obtain ⟨_, creditOk, rfl, rfl⟩ := limitsOk
      have raised := attest prior.2.1 prior.2.2.1 processed creditOk
      have before := prior.1.1
      refine ⟨⟨?_, ?_, ?_, prior.1.2.2.2.trans (frame_processAttestation processed).registryGrows⟩,
        prior.2.step (effectiveKept_data (by rw [(processAttestation_registry processed).1]))
          (activeStep_processAttestation processed)
          (frame_processAttestation processed).registryGrows _⟩
      · simp only [sourceCredits_append] at before ⊢
        simp only [sourceCredits, List.map_cons, List.map_nil, ↓reduceIte, List.sum_cons,
          List.sum_nil, Nat.add_zero] at before ⊢
        omega
      · simp only [sourceCredits_append, prior.1.2.1]
        simp [sourceCredits]
      · simp only [sourceDebits_append, prior.1.2.2.1]
        simp [sourceDebits]) six attestedOk
  -- The steps after the attestations are block frames that record no credit of either kind.
  have eight := BlockKept.fold (fun _ _ _ computed prior => prior.record inside
    (fun _ _ ok => frame_processDeposit ok) computed (by decide)) depositedOk seven.1
  have nine := BlockKept.carry inside (fun _ _ ok => by
    rw [← Array.foldlM_toList] at ok
    exact BlockFrame.foldlM (fun _ _ _ h => frame_processVoluntaryExit h) ok) exitedOk eight
  have ten := BlockKept.carry inside (fun _ _ ok =>
    processBlsToExecutionChanges_step_of BlockFrame BlockFrame.refl (fun one two => one.trans two)
      frame_processBlsToExecutionChange ok) changedOk nine
  have thirteen : BlockKept b previous current base consolidated := by
    split at requestsOk
    · simp only [bind_ok_iff] at requestsOk
      obtain ⟨requested, requestedOk, withdrawn, withdrawnOk, consolidatedOk⟩ := requestsOk
      have eleven := BlockKept.carry inside (fun _ _ ok => by
        rw [← Array.foldlM_toList] at ok
        exact BlockFrame.foldlM (fun _ _ _ h => frame_processDepositRequest h) ok) requestedOk ten
      have twelve := BlockKept.carry inside (fun _ _ ok => by
        rw [← Array.foldlM_toList] at ok
        exact BlockFrame.foldlM (fun _ _ _ h => frame_processWithdrawalRequest h) ok)
        withdrawnOk eleven
      exact BlockKept.fold (fun _ _ _ computed prior => prior.record inside
        (fun _ _ ok => frame_processConsolidationRequest ok) computed (by decide))
        consolidatedOk twelve
    · cases requestsOk
      exact ten
  -- The sync aggregate changes only the balances, and records the one sync credit.
  simp only [syncProposerReward, liftAccessor_ok, liftArith, mapError_ok_iff, bind_ok_iff,
    mulChecked_ok_iff, divChecked_ok_iff] at proposerOk
  obtain ⟨scaled, ⟨_, scaledValue⟩, _, proposerValue⟩ := proposerOk
  have share : proposer.toNat * 7 ≤ reward.toNat := by
    rw [proposerValue, scaledValue, show PROPOSER_WEIGHT.toNat = 8 from rfl,
      show (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT).toNat = 56 from rfl]
    omega
  obtain ⟨bound, positive⟩ := syncCredit_le rewardOk share totalEnd
  refine ⟨?_, ?_, ?_, .inr positive⟩
  · calc _ = flagPotential previous current base ⟨f, b⟩ +
          448 * sourceCredits .rewards consolidated.2 := by
          simp [sourceCredits]
      _ ≤ flagPotential previous current base ⟨f, consolidated.1⟩ := thirteen.1
      _ = _ := rfl
  · simp only [sourceCredits_append, thirteen.2.1, Nat.zero_add]
    simpa [sourceCredits] using bound
  · -- The sync debit is the members' rewards, and the credit adds the proposer's shares.
    simp only [sourceCredits_append, sourceDebits_append, thirteen.2.1, thirteen.2.2.1,
      Nat.zero_add]
    simpa [sourceCredits, sourceDebits] using
      Nat.mul_le_mul_left preset.SYNC_COMMITTEE_SIZE.toNat (Nat.le_add_right _ proposer.toNat)

/-- The payload of the parent keeps the slot and the activity. -/
private theorem activeStep_parentPayload {f : Fork} {s t : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : ActiveStep s t :=
  processParentExecutionPayload_step_of ActiveStep ActiveStep.refl ActiveStep.trans
    (fun frame validators => ActiveStep.of_validators (congrArg (·.data) validators) frame.slot)
    activeStep_processWithdrawalRequest activeStep_processConsolidationRequest
    activeStep_processVoluntaryExitRequest ok

/-- The replay of the payload of the parent keeps the facts of a block from its start. -/
private theorem parent_kept {f : Fork} {b : BeaconState preset f}
    {previous current : Finset ValidatorIndex} {base : ValidatorIndex → Nat}
    (inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f} {post : BalanceReplay preset f}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body (b, []) =
      .ok post) :
    BlockKept b previous current base post ∧ SiteKept b post := by
  have run := parentBalanceReplay_parent ok
  -- Every event of the parent is of the excess source.
  have excess : ∀ e ∈ post.2, e.source = .excess := fun e member =>
    (parentBalanceReplay_sources ok e member).resolve_left (by simp)
  have credits : ∀ source, source ≠ .excess → sourceCredits source post.2 = 0 := by
    intro source other
    refine List.sum_eq_zero fun x member => ?_
    obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp member
    simp [excess e eMember, Ne.symm other]
  have debits : ∀ source, source ≠ .excess → sourceDebits source post.2 = 0 := by
    intro source other
    refine List.sum_eq_zero fun x member => ?_
    obtain ⟨e, eMember, rfl⟩ := List.mem_map.mp member
    simp [excess e eMember, Ne.symm other]
  have start : BlockKept b previous current base (b, []) :=
    ⟨by simp [sourceCredits], rfl, rfl, Nat.le_refl _⟩
  have kept := start.step inside (frame_processParentExecutionPayload run) (added := post.2)
    (credits _ (by decide)) (credits _ (by decide)) (debits _ (by decide))
  have effective := effectiveKept_parentPayload run
  exact ⟨by simpa using kept, effective.1, activeStep_parentPayload run, effective.2.ge⟩

/-- The Gloas replay of a block, up to its operations, keeps the facts of the block from its start.

Each attestation must raise the potential, at every state that keeps the start of the block.

Before PQ the sync aggregate follows, and from PQ nothing does. -/
private theorem gloas_block_kept {f : Fork} {b t : BeaconState preset f}
    (gloas : .glamsterdam ≤ f)
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    {events : List (BalanceEvent preset)}
    (replay : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine b block =
      .ok (t, events)) :
    ∃ attended : BalanceReplay preset f,
      (∀ (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat),
        (∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size) →
        (∀ {u u' : BeaconState preset f} {att : Attestation preset f} {credit : Nat},
          EffectiveKept b u → ActiveStep b u →
          processAttestation config checks u b.latestBlockHeader.slot att = .ok u' →
          attestationCredit config u att b.latestBlockHeader.slot = .ok credit →
          flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
            flagPotential previous current base ⟨f, u'⟩) →
        BlockKept b previous current base attended) ∧
      (if beforePq : f < .pq then
        recordBalance .sync syncAggregateLimits (processSyncAggregate config checks ·
          ⟨Nat.le_trans (by decide) gloas, beforePq⟩
          (block.body.syncAggregate ⟨Nat.le_trans (by decide) gloas, beforePq⟩)) attended
      else pure attended) = .ok (t, events) := by
  have normalized := replay
  unfold gloasBlockBalanceReplay at normalized
  obtain ⟨parented, parentedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨headed, headedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨executed, executedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨revealed, revealedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨voted, votedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨proposed, proposedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨slashed, slashedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨attested, attestedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨exited, exitedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨changed, changedOk, normalized⟩ := bind_ok_iff.mp normalized
  obtain ⟨attended, attendedOk, syncOk⟩ := bind_ok_iff.mp normalized
  -- The steps before the sync aggregate raise the potential by the attestation credits.
  have chain : ∀ (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat),
      (∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size) →
      (∀ {u u' : BeaconState preset f} {att : Attestation preset f} {credit : Nat},
        EffectiveKept b u → ActiveStep b u →
        processAttestation config checks u b.latestBlockHeader.slot att = .ok u' →
        attestationCredit config u att b.latestBlockHeader.slot = .ok credit →
        flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
          flagPotential previous current base ⟨f, u'⟩) →
      BlockKept b previous current base attended := by
    intro previous current base inside attest
    -- The payload of the parent and the steps before the attestations keep the activity.
    have zero := parent_kept (base := base) inside parentedOk
    have one := SiteKept.carry inside (fun _ _ ok => ⟨frame_processBlockHeader ok,
      effectiveKept_data (by obtain ⟨_, _, same⟩ := processBlockHeader_eq ok; rw [same]),
      activeStep_processBlockHeader ok⟩) headedOk zero
    have two := SiteKept.record inside (fun _ _ ok =>
      ⟨frame_processBlockExecution ok,
        effectiveKept_data (congrArg (·.data) (processBlockExecution_validators ok)),
        activeStep_processBlockExecution ok⟩) executedOk (by decide) one
    have three := SiteKept.carry inside (fun _ _ ok => ⟨frame_processRandao ok,
      effectiveKept_data (by
        obtain ⟨_, same⟩ := processRandao_eq ok
        rw [same]), activeStep_processRandao ok⟩) revealedOk two
    -- The vote on the deposit contract runs only before Heze.
    have four : BlockKept b previous current base voted ∧ SiteKept b voted := by
      split at votedOk
      · exact SiteKept.carry inside (fun _ _ ok => ⟨frame_processEth1Data ok,
          by obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
             exact effectiveKept_data (congrArg (·.validators.data) rest),
          activeStep_processEth1Data ok⟩) votedOk three
      · cases votedOk
        exact three
    have five := foldlM_ok_invariant
      (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
      (fun _ _ _ prior computed => SiteKept.record inside (fun _ _ ok =>
        ⟨frame_processProposerSlashing ok, effectiveKept_proposerSlashing ok,
          activeStep_processProposerSlashing ok⟩) computed (by decide) prior)
      four proposedOk
    have six := foldlM_ok_invariant
      (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
      (fun _ _ _ prior computed => SiteKept.record inside (fun _ _ ok =>
        ⟨frame_processAttesterSlashing ok, effectiveKept_attesterSlashing ok,
          activeStep_processAttesterSlashing ok⟩) computed (by decide) prior)
      five slashedOk
    -- Each attestation raises the potential by `448` times the credit that it records.
    have seven := foldlM_ok_invariant
      (fun pre => BlockKept b previous current base pre ∧ SiteKept b pre)
      (fun pre _ _ prior computed => by
        simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
        obtain ⟨⟨credit, debit⟩, limitsOk, u, processed, rfl⟩ := computed
        obtain ⟨_, creditOk, rfl, rfl⟩ := limitsOk
        have raised := attest prior.2.1 prior.2.2.1 processed creditOk
        have before := prior.1.1
        refine ⟨⟨?_, ?_, ?_,
            prior.1.2.2.2.trans (frame_processAttestation processed).registryGrows⟩,
          prior.2.step (effectiveKept_data (by rw [(processAttestation_registry processed).1]))
            (activeStep_processAttestation processed)
            (frame_processAttestation processed).registryGrows _⟩
        · simp only [sourceCredits_append] at before ⊢
          simp only [sourceCredits, List.map_cons, List.map_nil, ↓reduceIte, List.sum_cons,
            List.sum_nil, Nat.add_zero] at before ⊢
          omega
        · simp only [sourceCredits_append, prior.1.2.1]
          simp [sourceCredits]
        · simp only [sourceDebits_append, prior.1.2.2.1]
          simp [sourceDebits]) six attestedOk
    -- The steps after the attestations are block frames that record no credit of either kind.
    have eight := BlockKept.carry inside (fun _ _ ok => by
      rw [← Array.foldlM_toList] at ok
      exact BlockFrame.foldlM (fun _ _ _ h => frame_processVoluntaryExit h) ok) exitedOk seven.1
    have nine := BlockKept.carry inside (fun _ _ ok => by
      unfold processBlsToExecutionChanges at ok
      rw [← Array.foldlM_toList] at ok
      exact BlockFrame.foldlM (fun _ _ _ h => frame_processBlsToExecutionChange h) ok)
      changedOk eight
    -- The payload attestations change nothing in the state.
    have ten := BlockKept.carry inside (fun _ _ ok => by
      rw [← Array.foldlM_toList] at ok
      exact BlockFrame.foldlM (fun _ _ _ h => (processPayloadAttestation_eq h) ▸ .refl _) ok)
      attendedOk nine
    exact ten
  exact ⟨attended, chain, syncOk⟩

/-- The Gloas replay of a block raises the flag potential by `448` times its proposer credits.

The 448 is `(64 - 8) * 64 / 8`, from the proposer weight 8 and the denominator 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem gloas_block_credits {f : Fork} {b t : BeaconState preset f}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ f)
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    {events : List (BalanceEvent preset)}
    -- The Gloas balance replay of the block from `b` ends at `t` with the list `events`.
    (replay : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine b block =
      .ok (t, events))
    (pqReads : .pq ≤ f → ∃ total perIncrement, getTotalActiveBalance t = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) :
    -- The total is the one after the block.
    --
    -- The sync aggregate reads it before PQ, and the premise supplies it from PQ.
    ∃ total perIncrement, getTotalActiveBalance t = .ok total ∧
      -- The base reward per increment is read from that total.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- For any two sets of keys and a weight for each key, the rest holds.
      ∀ (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat)
    -- Each key lies in the registry at the start `b` of the block.
    (_inside : ∀ i ∈ previous ∪ current, i.toNat < b.validators.data.size)
    -- Each attestation must raise the potential, at every state that keeps the start of the block.
    (_attest : ∀ {u u' : BeaconState preset f} {att : Attestation preset f} {credit : Nat},
      -- The state `u` keeps the effective balances and the activity of the start of the block.
      EffectiveKept b u → ActiveStep b u →
      -- The attestation runs at `u`, at the slot of the block header, and gives `u'`.
      processAttestation config checks u b.latestBlockHeader.slot att = .ok u' →
      -- Its proposer credit at `u` is `credit`.
      attestationCredit config u att b.latestBlockHeader.slot = .ok credit →
      -- The potential at `u`, plus `448` times that credit, is at most the potential at `u'`.
      flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
        flagPotential previous current base ⟨f, u'⟩),
    -- The potential at `b`, plus `448` times the proposer credits, is at most the one at `t`.
    flagPotential previous current base ⟨f, b⟩ + 448 * sourceCredits .rewards events ≤
        flagPotential previous current base ⟨f, t⟩ ∧
      -- Its sync credit, times `28` per epoch slot, is at most the issuance envelope of the total.
      sourceCredits .sync events * (28 * preset.SLOTS_PER_EPOCH.toNat) ≤
        preset.epochIssuanceBeforeAltair total.toNat ∧
      -- Its sync debit limit is at most its sync credit limit.
      sourceDebits .sync events ≤ sourceCredits .sync events ∧
      -- An epoch has at least one slot.
      (sourceCredits .sync events = 0 ∨ 0 < preset.SLOTS_PER_EPOCH.toNat) := by
  obtain ⟨attended, chain, syncOk⟩ := gloas_block_kept gloas replay
  by_cases beforePq : f < .pq
  swap
  · -- From PQ nothing follows the operations, and no sync credit is recorded.
    simp only [beforePq, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
    subst syncOk
    obtain ⟨total, perIncrement, totalOk, per⟩ := pqReads (Nat.le_of_not_lt beforePq)
    refine ⟨total, perIncrement, totalOk, per, ?_⟩
    intro previous current base inside attest
    have ten := chain previous current base inside attest
    refine ⟨ten.1, ?_, ?_, .inl ten.2.1⟩
    · simp only [ten.2.1, Nat.zero_mul, Nat.zero_le]
    · simp only [ten.2.1, ten.2.2.1, Nat.le_refl]
  simp only [beforePq, ↓reduceDIte] at syncOk
  simp only [recordBalance, syncAggregateLimits, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at syncOk
  obtain ⟨⟨credit, debit⟩, limitsOk, u, synced, rfl, rfl⟩ := syncOk
  obtain ⟨balances, rfl⟩ := processSyncAggregate_eq synced
  obtain ⟨reward, rewardOk, proposer, proposerOk, rfl, rfl⟩ := limitsOk
  -- The payload of the parent runs first, and keeps the effective balances and the activity.
  have reads := rewardOk
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok] at reads
  obtain ⟨total, totalEnd, perIncrement, per, _⟩ := reads
  refine ⟨total, perIncrement, totalEnd, per, ?_⟩
  intro previous current base inside attest
  have ten := chain previous current base inside attest
  -- The sync aggregate changes only the balances, and records the one sync credit.
  simp only [syncProposerReward, liftAccessor_ok, liftArith, mapError_ok_iff, bind_ok_iff,
    mulChecked_ok_iff, divChecked_ok_iff] at proposerOk
  obtain ⟨scaled, ⟨_, scaledValue⟩, _, proposerValue⟩ := proposerOk
  have share : proposer.toNat * 7 ≤ reward.toNat := by
    rw [proposerValue, scaledValue, show PROPOSER_WEIGHT.toNat = 8 from rfl,
      show (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT).toNat = 56 from rfl]
    omega
  obtain ⟨bound, positive⟩ := syncCredit_le rewardOk share totalEnd
  refine ⟨?_, ?_, ?_, .inr positive⟩
  · calc _ = flagPotential previous current base ⟨f, b⟩ +
          448 * sourceCredits .rewards attended.2 := by
          simp [sourceCredits]
      _ ≤ flagPotential previous current base ⟨f, attended.1⟩ := ten.1
      _ = _ := rfl
  · simp only [sourceCredits_append, ten.2.1, Nat.zero_add]
    simpa [sourceCredits] using bound
  · -- The sync debit is the members' rewards, and the credit adds the proposer's shares.
    simp only [sourceCredits_append, sourceDebits_append, ten.2.1, ten.2.2.1,
      Nat.zero_add]
    simpa [sourceCredits, sourceDebits] using
      Nat.mul_le_mul_left preset.SYNC_COMMITTEE_SIZE.toNat (Nat.le_add_right _ proposer.toNat)

/-- From PQ, a block whose totals no site can read records no reward and no sync event.

Each attestation credit reads the base reward of each attester that it newly flags.

No such read succeeds, so each credit is zero, and from PQ no sync aggregate follows. -/
private theorem gloas_block_quiet {f : Fork} {b t : BeaconState preset f}
    (gloas : .glamsterdam ≤ f) (late : .pq ≤ f)
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    {events : List (BalanceEvent preset)}
    (replay : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine b block =
      .ok (t, events))
    -- No state that keeps the activity and the balances of the start reads its totals.
    (unread : ∀ {u : BeaconState preset f}, EffectiveKept b u → ActiveStep b u →
      ∀ total perIncrement, getTotalActiveBalance u = .ok total →
        getBaseRewardPerIncrement preset total = .ok perIncrement → False) :
    sourceCredits .rewards events = 0 ∧ sourceCredits .sync events = 0 ∧
      sourceDebits .sync events = 0 := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) gloas
  obtain ⟨attended, chain, syncOk⟩ := gloas_block_kept gloas replay
  have notBefore : ¬ f < .pq := Nat.not_lt_of_le late
  simp only [notBefore, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
  subst syncOk
  -- The potential weighs every key at zero, so it is zero.
  have zero (u : BeaconState preset f) : flagPotential
      (getActiveValidatorIndices b (getPreviousEpoch b)).toFinset
      (getActiveValidatorIndices b (getCurrentEpoch b)).toFinset (fun _ => 0) ⟨f, u⟩ = 0 := by
    simp [flagPotential]
  have kept := chain (getActiveValidatorIndices b (getPreviousEpoch b)).toFinset
    (getActiveValidatorIndices b (getCurrentEpoch b)).toFinset (fun _ => 0)
    (fun i member => by
      rcases Finset.mem_union.mp member with chosen | chosen <;>
      · exact lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp chosen))
    (fun {u u' att credit} siteEffective siteActive attested credited => by
      have reads (epoch : Epoch) (low : epoch ≤ getCurrentEpoch b) :
          getActiveValidatorIndices u epoch = getActiveValidatorIndices b epoch :=
        siteActive.2.getActiveValidatorIndices_eq
          (UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch b))
      have uEpoch : getCurrentEpoch u = getCurrentEpoch b := by
        simp only [getCurrentEpoch, siteActive.1]
      have previousSame : getPreviousEpoch u = getPreviousEpoch b := by
        simp only [getPreviousEpoch, uEpoch]
      refine attestation_flagPotential altair attested credited
        (fun i member => by
          rw [previousSame, reads _ (getPreviousEpoch_le _)] at member
          exact List.mem_toFinset.mpr member)
        (fun i member => by
          rw [uEpoch, reads _ (UInt64.le_refl _)] at member
          exact List.mem_toFinset.mpr member)
        (fun total i reward _ totalOk rewardOk => ?_)
      -- A base reward reads the reward of one increment at the total.
      simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff] at rewardOk
      obtain ⟨_, _, _, _, perIncrement, per, _⟩ := rewardOk
      exact (unread siteEffective siteActive total perIncrement totalOk per).elim)
  obtain ⟨potential, sync, mute, -⟩ := kept
  simp only [zero, Nat.zero_add, Nat.le_zero, Nat.mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at potential
  exact ⟨potential, sync, mute⟩

/-- A slot within one epoch records no events and advances the slot by one. -/
private theorem slot_same_epoch_data {m l : ForkedBeaconState preset}
    -- One slot, with the upgrades due at the slot it reaches, takes `m` to `l`.
    (ok : advanceSlotAcross config checks m = .ok l)
    -- The slot stays in the current epoch of `m`.
    (same : getCurrentEpoch l.state = getCurrentEpoch m.state)
    -- The step of the slot records the events `added`.
    {added : List (BalanceEvent preset)} (addedOk : (Step.slot ok).balanceEvents = .ok added) :
    -- The slot records no event.
    added = [] ∧
      -- The slot number rises by one.
      l.state.slot.toNat = m.state.slot.toNat + 1 ∧
      -- The slot of the latest block header stays.
      l.state.latestBlockHeader.slot = m.state.latestBlockHeader.slot ∧
      -- The flag potential stays, for any two sets of keys and any weights.
      ∀ previous current base, flagPotential previous current base m =
        flagPotential previous current base l := by
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have sum := run.next_toNat
  have lSlot : l.state.slot = run.next := by rw [processUpgrades_slot upgrades, advancedEq]
  -- The slot stays inside the epoch, so it runs no epoch transition and no upgrade.
  have notLast : ¬ run.next % preset.SLOTS_PER_EPOCH = 0 := by
    intro last
    have epochs := nextSlot_epoch_of_boundary sum last
    have equal := congrArg UInt64.toNat same
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, lSlot] at equal
    omega
  have epochedEq := run.epochedOk
  rw [processEpochIfLastSlot_of_inside notLast, Except.ok.injEq] at epochedEq
  have due : upgradeDue config ⟨m.fork, advanced⟩ = false := by
    apply upgradeDue_of_not_first
    rw [advancedEq]
    exact notLast
  have kept := (Except.ok.inj ((processUpgrades_of_not_due due).symm.trans upgrades)).symm
  have none : added = [] := by
    have crossings : upgradeBalanceReplay (config := config) (checks := checks)
        ⟨m.fork, advanced⟩ = .ok [] := by
      unfold upgradeBalanceReplay
      simp [due, pure, Except.pure]
    have nextOk := run.liftedNextOk
    simp only [Step.balanceEvents, run.cachedOk, nextOk, notLast, ↓reduceIte, advanceOk,
      crossings, bind, Except.bind, pure, Except.pure, List.append_nil,
      Except.ok.injEq] at addedOk
    exact addedOk.symm
  subst kept
  obtain ⟨root, _, header⟩ := advanceSlot_latestBlockHeader advanceOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  refine ⟨none, by rw [advancedEq]; exact sum, by rw [header]; split <;> rfl, ?_⟩
  intro previous current base
  rw [advancedEq, AdvanceSlotRun.result, ← epochedEq, cachedEq]
  rfl

/-- A successfully replayed step within one epoch records no penalty or inactivity event. -/
theorem step_same_epoch_penaltyFree {m n : ForkedBeaconState preset}
    (step : Step config checks m n)
    (same : getCurrentEpoch n.state = getCurrentEpoch m.state)
    {added : List (BalanceEvent preset)} (addedOk : step.balanceEvents = .ok added) :
    PenaltyFree added := by
  cases step with
  | slot ok => rw [(slot_same_epoch_data ok same addedOk).1]; simp [PenaltyFree]
  | block engine signed due ok => exact Step.block_balanceEvents_no_penalties addedOk

private theorem step_credits_generic {r m l : ForkedBeaconState preset}
    -- The run `pre` goes from `r` to `m`.
    (pre : Run config checks r m)
    -- The step `step` goes from `m` to `l`.
    (step : Step config checks m l)
    -- The fork of `r` is Altair or later.
    (altairR : .altair ≤ r.fork)
    -- The current epoch of `l` is the one of `r`.
    (same : getCurrentEpoch l.state = getCurrentEpoch r.state)
    -- Each position of the registry of `r` has the same effective balance at `m` as at `r`.
    (prefixEffective : ∀ i, i < r.state.validators.data.size → effectiveAt m i = effectiveAt r i)
    {added : List (BalanceEvent preset)}
    -- The balance events of the step are the list `added`.
    (addedOk : step.balanceEvents = .ok added) :
    -- Each position of the registry of `r` has the same effective balance at `l` as at `r`.
    (∀ i, i < r.state.validators.data.size → effectiveAt l i = effectiveAt r i) ∧
    -- Either the total active balance of `r` is some `total`.
    ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      -- And the base reward per increment is read from that total.
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      -- Or the step records no proposer or sync credit, and no sync debit.
      (sourceCredits .rewards added = 0 ∧ sourceCredits .sync added = 0 ∧
        -- It also records no penalty or inactivity event.
        sourceDebits .sync added = 0 ∧ PenaltyFree added)) ∧
    ∀ (total perIncrement : Gwei) (_totalOk : getTotalActiveBalance r.state = .ok total)
    -- The base reward per increment is read from that total.
    (_per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    (previous current : Finset ValidatorIndex) (base : ValidatorIndex → Nat)
    -- The potential reads the keys active at the previous and the current epoch of the start `r`.
    (_previousEq :
      previous = (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset)
    (_currentEq : current = (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset)
    -- Each key weighs its base reward at the total of `r`.
    (_baseEq : ∀ i, base i =
      effectiveAt r i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat),
    -- The potential at `m`, plus `448` times the proposer credits, is at most the one at `l`.
    --
    -- The 448 is `(64 - 8) * 64 / 8`, from the proposer weight 8 and the denominator 64.
    --
    -- The Altair beacon chain specification sets both, §Constants, Incentivization weights.
    flagPotential previous current base m + 448 * sourceCredits .rewards added ≤
        flagPotential previous current base l ∧
      -- The sync debit limit of each step is at most its sync credit limit.
      sourceDebits .sync added ≤ sourceCredits .sync added ∧
      -- Either the step records no sync credit.
      ((sourceCredits .sync added = 0 ∧
          -- The slot of `l` is the slot of `m` plus one.
          l.state.slot.toNat = m.state.slot.toNat + 1 ∧
          -- The slot of the latest block header stays the same.
          l.state.latestBlockHeader.slot = m.state.latestBlockHeader.slot) ∨
        -- Or its sync credit, times `28` per epoch slot, is at most the envelope of `total`.
        (sourceCredits .sync added * (28 * preset.SLOTS_PER_EPOCH.toNat) ≤
            preset.epochIssuanceBeforeAltair total.toNat ∧
          -- It records no sync credit, or an epoch has at least one slot.
          (sourceCredits .sync added = 0 ∨ 0 < preset.SLOTS_PER_EPOCH.toNat) ∧
          -- The step stays at its slot.
          l.state.slot = m.state.slot ∧
          -- The slot of the latest block header at `m` is less than the slot of `m`.
          m.state.latestBlockHeader.slot.toNat < m.state.slot.toNat ∧
          -- The latest block header at `l` is at the slot of `l`.
          l.state.latestBlockHeader.slot = l.state.slot)) ∧
      -- No step records a penalty or an inactivity event.
      PenaltyFree added := by
  have mAltair : .altair ≤ m.fork := Nat.le_trans altairR (fork_le_of_chainSteps pre.chainSteps)
  have mEpoch : getCurrentEpoch m.state = getCurrentEpoch r.state :=
    UInt64.le_antisymm (same ▸ step.chainStep.currentEpoch_le)
      (currentEpoch_le_of_chainSteps pre.chainSteps)
  have oneEffective := step_same_epoch_effective step (same.trans mEpoch.symm)
  have effectiveEnd : ∀ i, i < r.state.validators.data.size →
      effectiveAt l i = effectiveAt r i := fun i inside =>
    (oneEffective i (Nat.lt_of_lt_of_le inside
      (registryGrows_of_chainSteps pre.chainSteps))).trans (prefixEffective i inside)
  -- Inside one epoch the run stays at one fork.
  have lFork : l.fork = r.fork := (pre.snoc step).fork_eq_of_same_epoch same
  have within : PqUncrossed r.fork l.fork := lFork ▸ PqUncrossed.refl _
  have activeL := activeKept_of_chainSteps (pre.snoc step).chainSteps within
  have endTotal : getTotalActiveBalance l.state = getTotalActiveBalance r.state :=
    total_active_congr (activeL.mono (getCurrentEpoch_le_activityFixedEpoch _)) same effectiveEnd
  cases step with
  | slot ok =>
    obtain ⟨rfl, sum, header, flags⟩ := slot_same_epoch_data ok (same.trans mEpoch.symm) addedOk
    refine ⟨effectiveEnd, ?_⟩
    refine ⟨.inr ⟨by simp [sourceCredits], by simp [sourceCredits],
      by simp [sourceDebits], by simp [PenaltyFree]⟩, ?_⟩
    intro total perIncrement totalOk per previous current base previousEq currentEq baseEq
    refine ⟨Nat.le_of_eq ?_, by simp [sourceDebits, sourceCredits],
      .inl ⟨by simp [sourceCredits], sum, header⟩, by simp [PenaltyFree]⟩
    simp only [sourceCredits, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    exact flags _ _ _
  | @block f before after engine signed due ok =>
    have altair : .altair ≤ f := mAltair
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have processed := run.processedOk
    -- The block starts with the effective balances, the activity and the total of `r`.
    have effective := prefixEffective
    have activeR := activeKept_of_chainSteps pre.chainSteps
      (lFork ▸ PqUncrossed.refl _ : PqUncrossed r.fork f)
    have sizeR := registryGrows_of_chainSteps pre.chainSteps
    have startTotal : getTotalActiveBalance before = getTotalActiveBalance r.state :=
      total_active_congr (activeR.mono (getCurrentEpoch_le_activityFixedEpoch _)) mEpoch effective
    -- A state that keeps the activity and the balances of the start reads the total of `r`.
    have siteTotal {u : BeaconState preset f} (siteEffective : EffectiveKept before u)
        (siteActive : ActiveStep before u) :
        getTotalActiveBalance u = getTotalActiveBalance r.state :=
      (total_active_congr (siteActive.2.mono (getCurrentEpoch_le_activityFixedEpoch _))
        (by simp only [getCurrentEpoch, siteActive.1]) siteEffective).trans startTotal
    by_cases reads : ∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement
    swap
    · -- Without the totals of `r`, the block is from PQ and records no reward and no sync event.
      have unread {u : BeaconState preset f} (siteEffective : EffectiveKept before u)
          (siteActive : ActiveStep before u) (total perIncrement : Gwei)
          (totalOk : getTotalActiveBalance u = .ok total)
          (per : getBaseRewardPerIncrement preset total = .ok perIncrement) : False :=
        reads ⟨total, perIncrement, (siteTotal siteEffective siteActive).symm.trans totalOk, per⟩
      have quiet : sourceCredits .rewards added = 0 ∧ sourceCredits .sync added = 0 ∧
          -- Either the step records no sync credit.
          sourceDebits .sync added = 0 := by
        by_cases late : .pq ≤ f
        · exact gloas_block_quiet (Nat.le_trans (by decide) late) late
            (Step.balanceEvents_block_gloas (Nat.le_trans (by decide) late) addedOk) unread
        -- Before PQ, the block reads the totals after it, which are those of `r`.
        have blockCredits := if mEarly : f < .glamsterdam then
            block_credits_generic mEarly altair (Step.balanceEvents_block mEarly addedOk)
          else gloas_block_credits (Nat.le_of_not_lt mEarly)
            (Step.balanceEvents_block_gloas (Nat.le_of_not_lt mEarly) addedOk)
            (fun pq => absurd pq late)
        obtain ⟨read, readPer, readOk, readComputed, -⟩ := blockCredits
        exact absurd ⟨read, readPer, endTotal.symm.trans readOk, readComputed⟩ reads
      refine ⟨effectiveEnd, .inr ⟨quiet.1, quiet.2.1, quiet.2.2,
        Step.block_balanceEvents_no_penalties addedOk⟩, ?_⟩
      -- For any total and any base reward per increment, the rest holds.
      intro total perIncrement totalOk per
      exact absurd ⟨total, perIncrement, totalOk, per⟩ reads
    -- Before Gloas the block replays its operations; from Gloas the payload of the parent first.
    have blockCredits := if mEarly : f < .glamsterdam then
        block_credits_generic mEarly altair (Step.balanceEvents_block mEarly addedOk)
      else gloas_block_credits (Nat.le_of_not_lt mEarly)
        (Step.balanceEvents_block_gloas (Nat.le_of_not_lt mEarly) addedOk)
        (fun _ => by
          obtain ⟨total, perIncrement, totalOk, per⟩ := reads
          exact ⟨total, perIncrement, endTotal.trans totalOk, per⟩)
    obtain ⟨read, readPer, readOk, readComputed, credits⟩ := blockCredits
    refine ⟨effectiveEnd, ?_⟩
    have rootRead : getTotalActiveBalance r.state = .ok read := endTotal.symm.trans readOk
    refine ⟨.inl ⟨read, readPer, rootRead, readComputed⟩, ?_⟩
    intro total perIncrement totalOk per previous current base previousEq currentEq baseEq
    have equal : read = total := Except.ok.inj (rootRead.symm.trans totalOk)
    subst read
    have totalBefore : getTotalActiveBalance before = .ok total := startTotal.trans totalOk
    have afterSlot := (frame_processBlock processed).slot
    have insideR : ∀ i ∈ previous ∪ current, i.toNat < r.state.validators.data.size := by
      intro i member
      rw [previousEq, currentEq] at member
      rcases Finset.mem_union.mp member with chosen | chosen <;>
      · exact lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp chosen)
    -- An attestation of the block reads the same activity, balances and total as `r`.
    have attest {u u' : BeaconState preset f} {att : Attestation preset f} {credit : Nat}
        (siteEffective : EffectiveKept before u) (siteActive : ActiveStep before u)
        (attested : processAttestation config checks u before.latestBlockHeader.slot att =
          .ok u')
        (credited : attestationCredit config u att before.latestBlockHeader.slot = .ok credit) :
        flagPotential previous current base ⟨f, u⟩ + 448 * credit ≤
          flagPotential previous current base ⟨f, u'⟩ := by
      have uEpoch : getCurrentEpoch u = getCurrentEpoch r.state := by
        rw [← mEpoch]
        simp only [getCurrentEpoch, siteActive.1]
      have reads (epoch : Epoch) (low : epoch ≤ getCurrentEpoch r.state) :
          getActiveValidatorIndices u epoch = getActiveValidatorIndices r.state epoch := by
        rw [siteActive.2.getActiveValidatorIndices_eq (UInt64.le_trans low
            (mEpoch ▸ getCurrentEpoch_le_activityFixedEpoch before)),
          activeR.getActiveValidatorIndices_eq
            (UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch _))]
      have previousSame : getPreviousEpoch u = getPreviousEpoch r.state := by
        simp only [getPreviousEpoch, uEpoch]
      have siteTotal : getTotalActiveBalance u = .ok total :=
        (siteTotal siteEffective siteActive).trans totalOk
      refine attestation_flagPotential altair attested credited
        (fun i member => by
          rw [previousSame, reads _ (getPreviousEpoch_le _)] at member
          exact previousEq ▸ List.mem_toFinset.mpr member)
        (fun i member => by
          rw [uEpoch, reads _ (UInt64.le_refl _)] at member
          exact currentEq ▸ List.mem_toFinset.mpr member)
        (fun total' i reward member totalU rewardOk => ?_)
      obtain rfl := Except.ok.inj (totalU.symm.trans siteTotal)
      obtain ⟨v, _, found, readPer, value⟩ := getBaseReward_eq_mul_of_altair altair rewardOk
      obtain rfl := Except.ok.inj (per.symm.trans readPer)
      have small := insideR i (Finset.mem_union.mpr member)
      have read : v.effectiveBalance.toNat = effectiveAt r i.toNat := by
        rw [← effective i.toNat small, ← siteEffective i.toNat (Nat.lt_of_lt_of_le small sizeR)]
        simp [effectiveAt, found]
      rw [value, read, baseEq]
    obtain ⟨potential, sync, mute, positive⟩ := credits previous current base
      (fun i member => Nat.lt_of_lt_of_le (insideR i member) sizeR) attest
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot processed
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
    exact ⟨potential, mute, .inr ⟨sync, positive, afterSlot,
      atSlot ▸ UInt64.lt_iff_toNat_lt.mp newer,
      by rw [header, afterSlot, atSlot]⟩, Step.block_balanceEvents_no_penalties addedOk⟩

/-- The flag potential is at most `54` times the base rewards of the two sets of keys.

The source, target and head weights, 14, 26 and 14 of 64, sum to 54.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem flagPotential_le (previous current : Finset ValidatorIndex)
    (base : ValidatorIndex → Nat) (u : ForkedBeaconState preset) :
    flagPotential previous current base u ≤
      54 * (∑ i ∈ previous, base i + ∑ i ∈ current, base i) := by
  simp only [flagPotential]
  split
  · rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    exact Nat.add_le_add
      (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (entryWeight_le _))
      (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (entryWeight_le _))
  · exact Nat.zero_le _

/-- The events of a run inside one epoch hold no penalty or inactivity event, at every fork. -/
theorem epoch_penaltyFree {r s : ForkedBeaconState preset} (inner : Run config checks r s)
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    (high : Nat) {events : List (BalanceEvent preset)}
    (replayed : inner.balanceEvents high = .ok events) : PenaltyFree events := by
  induction inner generalizing events with
  | nil =>
    cases replayed
    simp [PenaltyFree]
  | @snoc m l pre step ih =>
    have mEpoch : getCurrentEpoch m.state = getCurrentEpoch r.state :=
      UInt64.le_antisymm (same ▸ step.chainStep.currentEpoch_le)
        (currentEpoch_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have priorFree := ih mEpoch priorOk
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      exact priorFree.append (step_same_epoch_penaltyFree step (same.trans mEpoch.symm) addedOk)
    · cases rest
      simpa only [List.append_nil] using priorFree

/-- The proposer and sync credits of the blocks of a run inside one epoch, from Altair. -/
private theorem epoch_credits_generic {r s : ForkedBeaconState preset}
    -- The run `inner` goes from `r` to `s`.
    (inner : Run config checks r s)
    -- The fork of `r` is Altair or later.
    (altairR : .altair ≤ r.fork)
    -- The current epoch of `s` is the one of `r`.
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    (high : Nat) {events : List (BalanceEvent preset)}
    -- The events of the steps that start at an epoch of at most `high + 1` are the list `events`.
    (replayed : inner.balanceEvents high = .ok events) :
    -- Each position of the registry of `r` has the same effective balance at `s` as at `r`.
    (∀ i, i < r.state.validators.data.size → effectiveAt s i = effectiveAt r i) ∧
    -- Either the total active balance of `r` is some `total`.
    ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      -- And the base reward per increment is read from that total.
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      -- Or the run records no proposer or sync credit, and no sync debit.
      (sourceCredits .rewards events = 0 ∧ sourceCredits .sync events = 0 ∧
        -- It also records no penalty or inactivity event.
        sourceDebits .sync events = 0 ∧ PenaltyFree events)) ∧
    ∀ (total perIncrement : Gwei) (_totalOk : getTotalActiveBalance r.state = .ok total)
      -- The base reward per increment is read from that total.
      (_per : getBaseRewardPerIncrement preset total = .ok perIncrement),
    -- The proposer credits, times `448`, are at most `54` base rewards for each increment.
    --
    -- The Altair weights 8, 14, 26 and 14 of 64 give 448 and 54.
    --
    -- The Altair beacon chain specification sets them, §Constants, Incentivization weights.
    sourceCredits .rewards events * 448 ≤ 54 * perIncrement.toNat *
      -- One term counts in increments the stake at `r` of the keys active at its previous epoch.
      ((∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        -- The other counts that of the keys active at the current epoch of `r`.
        (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      -- The sync credits, times `28`, are at most the issuance envelope of `total`.
      sourceCredits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- So are the sync debit limits, since each block's debit limit is at most its credit limit.
      sourceDebits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- No event of the run is a penalty or an inactivity event.
      PenaltyFree events := by
  -- A slot holds at most one block, so an epoch pays at most the envelope over `28` for sync.
  set previous := (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset
  set current := (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset
  let base (perIncrement : Gwei) (i : ValidatorIndex) : Nat :=
    effectiveAt r i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat
  -- The potential rises by the proposer credits, and the blocks are at most one per slot.
  have key : ∀ {u : ForkedBeaconState preset} (tail : Run config checks r u),
      getCurrentEpoch u.state = getCurrentEpoch r.state →
      ∀ found, tail.balanceEvents high = .ok found →
      (∀ i, i < r.state.validators.data.size → effectiveAt u i = effectiveAt r i) ∧
      ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
        (sourceCredits .rewards found = 0 ∧ sourceCredits .sync found = 0 ∧
          sourceDebits .sync found = 0)) ∧
      ∀ (total perIncrement : Gwei) (_totalOk : getTotalActiveBalance r.state = .ok total)
        (_per : getBaseRewardPerIncrement preset total = .ok perIncrement),
      flagPotential previous current (base perIncrement) r + 448 * sourceCredits .rewards found ≤
          flagPotential previous current (base perIncrement) u ∧
        sourceDebits .sync found ≤ sourceCredits .sync found ∧
        (∃ count, sourceCredits .sync found * (28 * preset.SLOTS_PER_EPOCH.toNat) ≤
            count * preset.epochIssuanceBeforeAltair total.toNat ∧
          count + r.state.slot.toNat ≤ u.state.slot.toNat + 1 ∧
          (count + r.state.slot.toNat = u.state.slot.toNat + 1 →
            u.state.latestBlockHeader.slot.toNat = u.state.slot.toNat) ∧
          (sourceCredits .sync found = 0 ∨ 0 < preset.SLOTS_PER_EPOCH.toNat)) := by
    intro u tail
    induction tail with
    | nil =>
      intro _ found ok
      cases ok
      refine ⟨fun _ _ => rfl, ?_⟩
      refine ⟨.inr ⟨by simp [sourceCredits], by simp [sourceCredits],
        by simp [sourceDebits]⟩, ?_⟩
      -- For any total and any base reward per increment, the rest holds.
      intro total perIncrement totalOk per
      exact ⟨by simp [sourceCredits], by simp [sourceDebits], ⟨0, by simp [sourceCredits],
        by omega, by omega, .inl (by simp [sourceCredits])⟩⟩
    | @snoc m l pre step ih =>
      intro lEpoch found ok
      have mEpoch : getCurrentEpoch m.state = getCurrentEpoch r.state :=
        UInt64.le_antisymm (lEpoch ▸ step.chainStep.currentEpoch_le)
          (currentEpoch_le_of_chainSteps pre.chainSteps)
      simp only [Run.balanceEvents, bind_ok_iff] at ok
      obtain ⟨prior, priorOk, rest⟩ := ok
      obtain ⟨prefixEffective, priorReads, priorBound⟩ :=
        ih mEpoch prior priorOk
      obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
      obtain ⟨endEffective, addedReads, addedBound⟩ :=
        step_credits_generic pre step altairR lEpoch prefixEffective addedOk
      -- The step's events count only if it starts by `high + 1`.
      have events : ∃ taken, found = prior ++ taken ∧
          (taken = [] ∨ taken = added) := by
        split at rest
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, addedOk] at rest
          obtain ⟨_, rfl, rfl⟩ := rest
          exact ⟨added, rfl, .inr rfl⟩
        · cases rest
          exact ⟨[], (List.append_nil _).symm, .inl rfl⟩
      obtain ⟨taken, rfl, choice⟩ := events
      have reads : (∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
          getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
          (sourceCredits .rewards (prior ++ taken) = 0 ∧
            sourceCredits .sync (prior ++ taken) = 0 ∧
            sourceDebits .sync (prior ++ taken) = 0) := by
        rcases priorReads with one | zero
        · exact .inl one
        rcases addedReads with one | quiet
        · exact .inl one
        right
        rcases choice with rfl | rfl
        · simpa only [List.append_nil] using zero
        · exact ⟨by rw [sourceCredits_append, zero.1, quiet.1],
            by rw [sourceCredits_append, zero.2.1, quiet.2.1],
            by rw [sourceDebits_append, zero.2.2, quiet.2.2.1]⟩
      refine ⟨endEffective, reads, ?_⟩
      intro total perIncrement totalOk per
      obtain ⟨potential, debits, ⟨count, sync, counted, full, positive⟩⟩ :=
        priorBound total perIncrement totalOk per
      obtain ⟨raised, mute, kind, _⟩ := addedBound total perIncrement totalOk per
        previous current (base perIncrement) rfl rfl (fun _ => rfl)
      have bounded : sourceCredits .rewards taken ≤ sourceCredits .rewards added ∧
          sourceCredits .sync taken ≤ sourceCredits .sync added := by
        rcases choice with rfl | rfl
        · simp [sourceCredits]
        · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have takenMute : sourceDebits .sync taken ≤ sourceCredits .sync taken := by
        rcases choice with rfl | rfl
        · simp [sourceDebits]
        · exact mute
      simp only [sourceCredits_append, sourceDebits_append]
      refine ⟨by omega, by omega, ?_⟩
      rcases kind with ⟨silent, slot, header⟩ | ⟨blockSync, slotsPositive, slot, newer, header⟩
      · have none : sourceCredits .sync taken = 0 := by omega
        refine ⟨count, by rw [none, Nat.add_zero]; exact sync, by omega, by omega, ?_⟩
        rcases positive with zero | holds
        · exact .inl (by omega)
        · exact .inr holds
      · refine ⟨count + 1, ?_, ?_, ?_, ?_⟩
        · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add sync ((Nat.mul_le_mul_right _ bounded.2).trans blockSync)
        · have : count + r.state.slot.toNat ≠ m.state.slot.toNat + 1 := fun equal => by
            have := full equal
            omega
          rw [slot]
          omega
        · intro _
          rw [header]
        · -- A block without a sync credit leaves the earlier alternative as it was.
          rcases slotsPositive with silent | holds
          · rcases positive with quiet | holds
            · exact .inl (by omega)
            · exact .inr holds
          · exact .inr holds
  obtain ⟨effective, reads, bounds⟩ :=
    key inner same events replayed
  -- No step of the epoch charges a penalty, whatever the totals.
  have free := epoch_penaltyFree inner same high replayed
  refine ⟨effective, reads.imp_right fun zero => ⟨zero.1, zero.2.1, zero.2.2, free⟩, ?_⟩
  intro total perIncrement totalOk per
  obtain ⟨potential, debits, ⟨count, sync, counted, _, positive⟩⟩ :=
    bounds total perIncrement totalOk per
  have syncBound : sourceCredits .sync events * 28 ≤
      preset.epochIssuanceBeforeAltair total.toNat := by
    -- The blocks of the epoch are at most one per slot.
    rcases positive with zero | slotsPositive
    · rw [zero]
      exact Nat.zero_le _
    have epochs := congrArg UInt64.toNat same
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at epochs
    generalize preset.SLOTS_PER_EPOCH.toNat = slots at *
    have sDiv := Nat.div_add_mod s.state.slot.toNat slots
    have rDiv := Nat.div_add_mod r.state.slot.toNat slots
    have sMod := Nat.mod_lt s.state.slot.toNat slotsPositive
    rw [epochs] at sDiv
    have fewer : count ≤ slots := by omega
    have scaled : sourceCredits .sync events * 28 * slots ≤
        preset.epochIssuanceBeforeAltair total.toNat * slots := by
      calc sourceCredits .sync events * 28 * slots =
            sourceCredits .sync events * (28 * slots) := by ring
        _ ≤ count * preset.epochIssuanceBeforeAltair total.toNat := sync
        _ ≤ slots * preset.epochIssuanceBeforeAltair total.toNat := Nat.mul_le_mul_right _ fewer
        _ = preset.epochIssuanceBeforeAltair total.toNat * slots := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right scaled slotsPositive
  refine ⟨?_, syncBound, (Nat.mul_le_mul_right 28 debits).trans syncBound, free⟩
  -- The potential at `s` is at most `54` base rewards for each key.
  have most := flagPotential_le previous current (base perIncrement) s
  have stakes (keys : Finset ValidatorIndex) : ∑ i ∈ keys, base perIncrement i ≤
      perIncrement.toNat *
        ((∑ i ∈ keys, effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
    rw [← Finset.sum_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (sum_div_le _ _ _)
  have one := stakes previous
  have two := stakes current
  have joined := Nat.mul_le_mul_left 54 (Nat.add_le_add one two)
  rw [← Nat.mul_add] at joined
  rw [Nat.mul_assoc]
  omega

/-- From Altair, the credits of the blocks of a run inside one epoch meet the generic bounds. -/
theorem epoch_credits_data_of_altair {r s : ForkedBeaconState preset}
    -- A run of steps from `r` to `s`.
    (inner : Run config checks r s)
    -- The run starts at Altair or later.
    (altair : .altair ≤ r.fork)
    -- The run ends in the epoch where it starts.
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    -- A horizon, and the events of the steps that start by epoch `high + 1`.
    (high : Nat) {events : List (BalanceEvent preset)}
    -- Replaying those steps records `events`.
    (replayed : inner.balanceEvents high = .ok events) :
    -- Either the total active balance of `r` and its base reward per increment both read.
    ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      -- Or the run records no proposer credit, no sync credit or debit, and no penalty.
      (sourceCredits .rewards events = 0 ∧
        sourceCredits .sync events = 0 ∧
        sourceDebits .sync events = 0 ∧
        PenaltyFree events)) ∧
    -- The bounds below hold for each read of the total and of its base reward per increment.
    ∀ (total perIncrement : Gwei) (_totalOk : getTotalActiveBalance r.state = .ok total)
      (_per : getBaseRewardPerIncrement preset total = .ok perIncrement),
    -- The proposer credits, times `448`, are at most `54` base rewards for each increment below.
    --
    -- The Altair weights 8, 14, 26 and 14 of 64 give 448 and 54.
    --
    -- The Altair beacon chain specification sets them, §Constants, Incentivization weights.
    sourceCredits .rewards events * 448 ≤ 54 * perIncrement.toNat *
      -- The increments of the effective stake at `r` of the keys active at its previous epoch.
      ((∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        -- Plus the increments of the keys active at its current epoch.
        (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      -- The sync credits, times `28`, are at most the issuance envelope of the total.
      sourceCredits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- So are the sync debits.
      sourceDebits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- No event of the run is a penalty or an inactivity event.
      PenaltyFree events :=
  (epoch_credits_generic inner altair same high replayed).2

/-- The Electra credit interface projects the generic epoch certificate. -/
theorem epoch_credits_data {r s : ForkedBeaconState preset}
    -- A run of steps from `r` to `s`.
    (inner : Run config checks r s)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ r.fork)
    -- The run ends in the epoch where it starts.
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    -- A horizon, and the events of the steps that start by epoch `high + 1`.
    (high : Nat) {events : List (BalanceEvent preset)}
    -- Replaying those steps records `events`.
    (replayed : inner.balanceEvents high = .ok events) :
    -- Either the total active balance of `r` and its base reward per increment both read.
    ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      -- Or the run records no proposer credit, no sync credit or debit, and no penalty.
      (sourceCredits .rewards events = 0 ∧
        sourceCredits .sync events = 0 ∧
        sourceDebits .sync events = 0 ∧
        PenaltyFree events)) ∧
    -- The bounds below hold for each read of the total and of its base reward per increment.
    ∀ (total perIncrement : Gwei) (_totalOk : getTotalActiveBalance r.state = .ok total)
      (_per : getBaseRewardPerIncrement preset total = .ok perIncrement),
    -- The proposer credits, times `448`, are at most `54` base rewards for each increment below.
    --
    -- The Altair weights 8, 14, 26 and 14 of 64 give 448 and 54.
    --
    -- The Altair beacon chain specification sets them, §Constants, Incentivization weights.
    sourceCredits .rewards events * 448 ≤ 54 * perIncrement.toNat *
      -- The increments of the effective stake at `r` of the keys active at its previous epoch.
      ((∑ i ∈ (getActiveValidatorIndices r.state (getPreviousEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        -- Plus the increments of the keys active at its current epoch.
        (∑ i ∈ (getActiveValidatorIndices r.state (getCurrentEpoch r.state)).toFinset,
          effectiveAt r i.toNat) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      -- The sync credits, times `28`, are at most the issuance envelope of the total.
      sourceCredits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- So are the sync debits.
      sourceDebits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      -- No event of the run is a penalty or an inactivity event.
      PenaltyFree events :=
  epoch_credits_data_of_altair inner (Nat.le_trans (by decide) electra) same high replayed

/-- The generic epoch certificate supplies sync bounds without a supplied per-increment read. -/
theorem epoch_sync_data {r s : ForkedBeaconState preset}
    -- A run of steps from `r` to `s`.
    (inner : Run config checks r s)
    -- The run starts at Altair or later.
    (altair : .altair ≤ r.fork)
    -- The run ends in the epoch where it starts.
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state)
    -- A horizon, and the events of the steps that start by epoch `high + 1`.
    (high : Nat) {events : List (BalanceEvent preset)}
    -- Replaying those steps records `events`.
    (replayed : inner.balanceEvents high = .ok events) :
    -- Each validator of `r` keeps its effective balance at the end `s`.
    (∀ i, i < r.state.validators.data.size → effectiveAt s i = effectiveAt r i) ∧
    -- No event of the run is a penalty or an inactivity event.
    PenaltyFree events ∧
    -- Either the total active balance of `r` and its base reward per increment both read.
    ((∃ total perIncrement, getTotalActiveBalance r.state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      -- Or the run records no sync debit.
      sourceDebits .sync events = 0) ∧
    -- For each read of the total of `r`, the sync debits, times `28`, fit its issuance envelope.
    ∀ total, getTotalActiveBalance r.state = .ok total →
      sourceDebits .sync events * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat := by
  obtain ⟨effective, cases, bounds⟩ := epoch_credits_generic inner altair same high replayed
  refine ⟨effective, ?_⟩
  rcases cases with ⟨actual, perIncrement, actualOk, per⟩ | quiet
  · have certificate := bounds actual perIncrement actualOk per
    refine ⟨certificate.2.2.2, .inl ⟨actual, perIncrement, actualOk, per⟩, ?_⟩
    intro total totalOk
    obtain rfl := Except.ok.inj (actualOk.symm.trans totalOk)
    exact certificate.2.2.1
  · exact ⟨quiet.2.2.2, .inr quiet.2.2.1, fun _ _ => by
      rw [quiet.2.2.1, Nat.zero_mul]; exact Nat.zero_le _⟩

/-- Successful total reads transport backwards inside one epoch, at every fork. -/
theorem epoch_total_transport {r s : ForkedBeaconState preset}
    (inner : Run config checks r s)
    (same : getCurrentEpoch s.state = getCurrentEpoch r.state) {total : Gwei}
    (computed : getTotalActiveBalance s.state = .ok total) :
    getTotalActiveBalance r.state = .ok total :=
  (total_active_congr
    ((activeKept_of_chainSteps inner.chainSteps (inner.within_of_same_epoch same)).mono
      (getCurrentEpoch_le_activityFixedEpoch _)) same
    (run_same_epoch_effective inner same)).symm.trans computed

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
