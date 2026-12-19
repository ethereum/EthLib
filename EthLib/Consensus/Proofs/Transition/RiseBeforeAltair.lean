module

public import EthLib.Consensus.Proofs.Transition.PendingIncluders
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBeforeAltair
import Batteries.Data.UInt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proofs: what the rise of the effective balances reads before Altair

A genesis state built from deposits is within the bands of hysteresis.

Before Altair, the end of an epoch credits each validator its votes and its inclusion.

It also credits the proposers that included the votes of the previous epoch.

Those proposer rewards sum to a fraction of the base rewards of the previous epoch's validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## Genesis -/

/-- At one position, the effective balance is the balance rounded down, up to the largest. -/
private def RoundedAt (state : BeaconState preset fork) (position : Nat) : Prop :=
  ∀ (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance =
      min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE

/-- The activation at genesis rounds the effective balance at its position.

It keeps the rounding at every other position. -/
private theorem activateAtGenesis_roundedAt {state after : BeaconState preset fork} {index : Nat}
    (computed : activateAtGenesis state index = .ok after) :
    RoundedAt after index ∧ ∀ position, RoundedAt state position → RoundedAt after position := by
  simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, -, balance, read, set⟩ := computed
  obtain ⟨inside, equal⟩ := setValidatorAt_ok set
  have read := getBalanceAt_eq_ok_iff.mp read
  -- The written position holds the rounded balance of the balance it was computed from.
  have fresh : RoundedAt after index := by
    intro written current seen kept
    rw [equal] at seen kept
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self, Option.some.injEq] at seen kept
    rw [read, Option.some.injEq] at kept
    subst seen kept
    split <;> rfl
  refine ⟨fresh, fun position holds => ?_⟩
  by_cases same : index = position
  · subst same
    exact fresh
  · intro written current seen kept
    rw [equal] at seen kept
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, ↓reduceIte] at seen kept
    exact holds written current seen kept

/-- An effective balance rounded from its balance is within the bands of hysteresis.

The increment must be positive and at most the upward band. -/
private theorem rounded_bands (bands : preset.IncrementWithinUpwardBand)
    {balance effectiveBalance : Gwei}
    (rounded : effectiveBalance =
      min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE) :
    (effectiveBalance < preset.MAX_EFFECTIVE_BALANCE →
      balance.toNat ≤ effectiveBalance.toNat + preset.upwardBand) ∧
      effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand := by
  have value := toNat_rounded (preset := preset) (balance := balance)
  have small := Nat.mod_lt balance.toNat bands.1
  have le := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have upper : effectiveBalance ≤ balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT :=
    rounded ▸ Std.min_le_left
  have upper := UInt64.le_iff_toNat_le.mp upper
  refine ⟨fun below => ?_, by omega⟩
  have equal : effectiveBalance = balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [rounded, UInt64.min_def]
    split
    · rfl
    · rename_i over
      rw [rounded, UInt64.min_def] at below
      simp only [over, ↓reduceIte] at below
      exact absurd below (UInt64.lt_irrefl _)
  rw [equal, value]
  have := bands.2
  omega

/-- A genesis state built from deposits is within the bands of hysteresis.

Each effective balance is its balance rounded down to an increment, up to the largest value. -/
theorem Genesis.hysteresis {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand) : Hysteresis g.state := by
  obtain ⟨_, _, _, phase0, initialized⟩ := genesis
  obtain ⟨_, _, deposited, activated, _, -, activatedOk, stateEq⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  -- The activations keep the size of the registry.
  have sizes : activated.validators.data.size = deposited.validators.data.size :=
    foldlM_ok_invariant (fun s => s.validators.data.size = deposited.validators.data.size)
      (fun _ _ _ same ok => by
        simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨_, _, _, _, set⟩ := ok
        obtain ⟨_, rfl⟩ := setValidatorAt_ok set
        simpa [BeaconState.putValidator] using same) rfl activatedOk
  obtain ⟨-, steps⟩ := foldlM_ok_steps
    (fun first second => ∀ position, RoundedAt first position → RoundedAt second position)
    (fun _ _ => id) (fun one two position holds => two position (one position holds))
    (fun _ _ _ step => (activateAtGenesis_roundedAt step).2) activatedOk
  -- Each position of the registry is rounded by its own activation.
  have within (position : Nat) : RoundedAt activated position := by
    intro validator balance found read
    have inside : position < deposited.validators.data.size := by
      rw [← sizes]
      exact (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨_, next, _, step, kept⟩ := steps position (by simpa using inside)
    rw [List.getElem_range] at step
    exact kept position (activateAtGenesis_roundedAt step).1 validator balance found read
  -- At Phase 0, the largest effective balance is the same for every validator.
  have largest (validator : Validator) :
      maxEffectiveBalanceAtFork preset g.fork validator = preset.MAX_EFFECTIVE_BALANCE := by
    simp only [maxEffectiveBalanceAtFork, phase0]
    rfl
  rw [stateEq]
  exact ⟨fun position validator balance found read below =>
      (rounded_bands bands (within position validator balance found read)).1
        (largest validator ▸ below),
    fun position validator balance found read =>
      (rounded_bands bands (within position validator balance found read)).2⟩

/-! ## The rewards of an epoch before Altair -/

/-- Over a list with distinct keys, the amounts at one key sum to at most a bound of each. -/
private theorem sum_ite_le_of_nodup {α : Type} (key value : α → ℕ) (j bound : ℕ) :
    ∀ {l : List α}, (l.map key).Nodup → (∀ a ∈ l, key a = j → value a ≤ bound) →
      (l.map fun a => if key a = j then value a else 0).sum ≤ bound
  | [], _, _ => by simp
  | a :: rest, distinct, le => by
    rw [List.map_cons, List.nodup_cons] at distinct
    simp only [List.map_cons, List.sum_cons]
    by_cases named : key a = j
    · -- No other entry has the key.
      have zero : (rest.map fun a => if key a = j then value a else 0).sum = 0 := by
        refine List.sum_eq_zero fun x member => ?_
        obtain ⟨b, held, rfl⟩ := List.mem_map.mp member
        exact ite_eq_right fun same =>
          distinct.1 (List.mem_map.mpr ⟨b, held, same.trans named.symm⟩)
      rw [ite_eq_left named, zero, Nat.add_zero]
      exact le a List.mem_cons_self named
    · rw [ite_eq_right named, Nat.zero_add]
      exact sum_ite_le_of_nodup key value j bound distinct.2
        fun b held => le b (List.mem_cons_of_mem _ held)

/-- Amounts each paid to one position sum, over the first positions, to at most their total. -/
private theorem sum_range_ite_le {α : Type} (n : ℕ) (key value : α → ℕ) :
    ∀ l : List α, ∑ j ∈ Finset.range n, (l.map fun a => if key a = j then value a else 0).sum ≤
      (l.map value).sum
  | [] => by simp
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib]
    have later := sum_range_ite_le n key value rest
    -- The amount of the head is paid to one position at most.
    have first : ∑ j ∈ Finset.range n, (if key a = j then value a else 0) ≤ value a :=
      calc ∑ j ∈ Finset.range n, (if key a = j then value a else 0)
          ≤ ∑ j ∈ {key a}, (if key a = j then value a else 0) :=
            Finset.sum_le_sum_of_ne_zero fun j _ nonzero => by
              by_cases same : key a = j
              · exact Finset.mem_singleton.mpr same.symm
              · exact absurd (ite_eq_right same) nonzero
        _ = value a := by simp
    omega

/-- The unslashed signers of pending attestations of the previous epoch are active in it. -/
private theorem active_of_getUnslashedAttestingIndices {state : BeaconState preset fork}
    -- The pending attestations of the state are well formed.
    (wellFormed : PendingWellFormed state)
    -- The fork is before Altair.
    (before : fork < .altair)
    {attestations : Array (PendingAttestation preset)}
    -- Each of `attestations` is a pending attestation of the previous epoch.
    (sub : ∀ attestation ∈ attestations,
      attestation ∈ (state.previousEpochAttestations before).data)
    {attesters : List ValidatorIndex}
    -- Their unslashed attesting indices are `attesters`.
    (listed : getUnslashedAttestingIndices state attestations = .ok attesters) :
    -- Each of those validator indices is active at the previous epoch.
    ∀ index ∈ attesters, isActiveAt state (getPreviousEpoch state) index.toNat = true := by
  intro index member
  obtain ⟨⟨attestation, pending, signers, ok, signed⟩, -⟩ :=
    mem_getUnslashedAttestingIndices listed member
  have recent : attestation ∈ recentPending state before false := by
    simpa [recentPending] using sub attestation pending
  simpa using wellFormed.signer_active before recent ok signed

/-- Before Altair, an epoch end raises a balance by at most its credit and an includer share. -/
theorem processRewardsAndPenalties_credit_le_of_lt_altair {state after : BeaconState preset fork}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry holds at most `VALIDATOR_REGISTRY_LIMIT` validators.
    (within : state.RegistryWithinLimit)
    -- The pending attestations of the state are well formed.
    (wellFormed : PendingWellFormed state)
    -- The rewards and penalties step takes `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The function `base` bounds each successful read of the base reward at each position.
    {base : ℕ → ℕ} (based : ∀ j < state.validators.data.size, ∀ total reward,
      getTotalActiveBalance state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base j) :
    -- The value `inc` is the effective balance increment.
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The set `positions` holds the positions of the registry.
    let positions := Finset.range state.validators.data.size
    -- The value `effective i` is the effective balance at position `i`, or zero if none is there.
    let effective (i : ℕ) := ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
    -- The test `previous i` says whether position `i` is active in the previous epoch.
    let previous (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    -- The total is the active effective balance, at least one increment.
    let total := max inc
      (∑ i ∈ positions with isActiveAt state (getCurrentEpoch state) i, effective i)
    -- The numerator is the effective balance active in the previous epoch, in whole increments.
    let num := max 1 ((∑ i ∈ positions with previous i, effective i) / inc)
    -- The denominator is the total in whole increments, and both are at least one.
    let den := max 1 (total / inc)
    -- Some function `includer` gives the includer share of each position.
    ∃ includer : ℕ → ℕ,
      -- At each position `j` of the registry, the balance after is at most a bound.
      (∀ j < state.validators.data.size,
        ((after.balances.data[j]?).map (·.toNat)).getD 0 ≤
          -- The bound is the balance before, plus a credit and the includer share of `j`.
          ((state.balances.data[j]?).map (·.toNat)).getD 0 +
            -- The source, target and head votes each credit at most `base j * max num den / den`.
            (3 * (base j * max num den / den) +
              -- The inclusion of the validator credits at most `base j`.
              base j) + includer j) ∧
      -- Only a proposer named by a pending attestation of the previous epoch has a share.
      (∀ j, includer j ≠ 0 → ∃ attestation ∈ (state.previousEpochAttestations before).data,
        attestation.proposerIndex.toNat = j) ∧
      -- The shares sum to at most the proposer shares of `base` where `previous` holds.
      ∑ j ∈ positions, includer j ≤
        ∑ j ∈ positions with previous j, base j / preset.PROPOSER_REWARD_QUOTIENT.toNat := by
  intro inc positions effective previous total num den
  -- At the genesis epoch the step keeps the state, and no includer has a share.
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact ⟨fun _ => 0, fun _ _ => by omega, fun _ zero => absurd rfl zero, by simp⟩
  obtain ⟨rewards, penalties, deltasOk, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before genesis computed
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, ⟨targetRewards, targetPenalties⟩,
    ⟨headRewards, headPenalties⟩, ⟨inclusionRewards, inclusionPenalties⟩, inactivity, sourceOk,
    targetOk, headOk, inclusionOk, -, entries⟩ := getAttestationDeltas_getD before deltasOk
  obtain ⟨-, attestations, signers, attesters, total', matching, signersOk, among, totalOk,
    shares, named, facts, inclusionEntries⟩ := getInclusionDelayDeltas_getD before inclusionOk
  -- After the genesis epoch, the source votes of the previous epoch are its pending list.
  have distinctEpochs : getPreviousEpoch state ≠ getCurrentEpoch state := by
    intro same
    have value := getPreviousEpoch_toNat state
    rw [same] at value
    apply genesis
    apply UInt64.toNat_inj.mp
    change _ = 0
    omega
  have sourceEq : attestations = (state.previousEpochAttestations before).data := by
    simp only [getMatchingSourceAttestations, bind_ok_iff, ensure_ok_iff, pure, Except.pure,
      Except.ok.injEq] at matching
    obtain ⟨_, _, rfl⟩ := matching
    simp [distinctEpochs]
  have totalValue : total'.toNat = total := (getTotalActiveBalance_toNat totalOk).trans rfl
  -- A vote earns at most the base reward, scaled by the larger of the two counts.
  have scaled (j : ℕ) : base j ≤ base j * max num den / den :=
    (Nat.le_div_iff_mul_le (Nat.le_max_left 1 _)).mpr
      (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have vote {fewer : Array (PendingAttestation preset)} {votes misses : Array Gwei}
      (sub : ∀ attestation ∈ fewer,
        attestation ∈ (state.previousEpochAttestations before).data)
      (deltas : getAttestationComponentDeltas state fewer =
        .ok { rewards := votes, penalties := misses })
      {j : ℕ} (inside : j < state.validators.data.size) :
      (votes.getD j 0).toNat ≤ base j * max num den / den := by
    obtain ⟨read, few, weight, readOk, fewListed, fewWeighed, deltaFacts⟩ :=
      getAttestationComponentDeltas_getD within.indexable deltas
    obtain rfl : read = total' := Except.ok.inj (readOk.symm.trans totalOk)
    obtain ⟨eligible, -, no, yes⟩ := deltaFacts j inside
    cases eligible with
    | false => simp [(no rfl).1]
    | true =>
      obtain ⟨reward, rewardOk, present, absent⟩ := yes rfl
      have rewardLe : reward.toNat ≤ base j := based j inside read reward readOk rewardOk
      by_cases member : j.toUInt64 ∈ few
      · obtain ⟨leak, -, value, -⟩ := present member
        rw [value]
        split
        · exact rewardLe.trans (scaled j)
        rcases Nat.eq_zero_or_pos (read.toNat / inc) with zero | positive
        · simp [inc, zero]
        -- Out of a leak, the denominator is the total in increments.
        have sameDen : den = read.toNat / inc := by
          rw [totalValue]
          exact Nat.max_eq_right (totalValue ▸ positive)
        have numLe : weight.toNat / inc ≤ num :=
          getTotalBalance_increments_le within fewWeighed fun index member =>
            (mem_getActiveValidatorIndices within).mpr (isActiveAt_eq_true_iff.mp
              (active_of_getUnslashedAttestingIndices wellFormed before sub fewListed index member))
        calc reward.toNat * (weight.toNat / inc) / (read.toNat / inc)
            ≤ base j * num / den := by
              rw [← sameDen]
              exact Nat.div_le_div_right (Nat.mul_le_mul rewardLe numLe)
          _ ≤ base j * max num den / den :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      · simp [(absent member).1]
  -- The source, target and head votes are among the pending list of the previous epoch.
  have sourceSub : ∀ attestation ∈ attestations,
      attestation ∈ (state.previousEpochAttestations before).data :=
    fun attestation member => sourceEq ▸ member
  have sourceDeltas : getAttestationComponentDeltas state attestations =
      .ok { rewards := sourceRewards, penalties := sourcePenalties } := by
    unfold getSourceDeltas at sourceOk
    rw [matching] at sourceOk
    exact sourceOk
  unfold getTargetDeltas at targetOk
  obtain ⟨target, targetMatching, targetDeltas⟩ := bind_ok_iff.mp targetOk
  unfold getHeadDeltas at headOk
  obtain ⟨head, headMatching, headDeltas⟩ := bind_ok_iff.mp headOk
  have targetSub := mem_of_getMatchingTargetAttestations before matching targetMatching
  have headSub := mem_of_getMatchingHeadAttestations before targetMatching headMatching
  -- The attesters of the inclusion rewards are distinct, inside the registry and active.
  have listed : getUnslashedAttestingIndices state attestations = .ok attesters := by
    unfold getUnslashedAttestingIndices
    rw [signersOk]
    exact among
  have distinct : (attesters.map UInt64.toNat).Nodup := unslashedAmong_nodup among
  have active := active_of_getUnslashedAttestingIndices wellFormed before sourceSub listed
  have registered (index : ValidatorIndex) (member : index ∈ attesters) :
      index.toNat < state.validators.data.size := by
    obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp (active index member)
    exact (Array.getElem?_eq_some_iff.mp found).1
  have shareMember (share : ValidatorIndex × PendingAttestation preset × Gwei)
      (member : share ∈ shares) : share.1 ∈ attesters :=
    named ▸ List.mem_map_of_mem member
  -- The base reward of each share is at most the bound at its attester.
  have shareBase (share : ValidatorIndex × PendingAttestation preset × Gwei)
      (member : share ∈ shares) : share.2.2.toNat ≤ base share.1.toNat := by
    have same : share.1.toNat.toUInt64 = share.1 := by
      rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact based share.1.toNat (registered _ (shareMember share member)) total' share.2.2 totalOk
      (by rw [same]; exact (facts share member).2.1)
  refine ⟨fun j => (shares.map fun share =>
    if share.2.1.proposerIndex.toNat = j then
      share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0).sum, ?_, ?_, ?_⟩
  · intro j inside
    dsimp only
    obtain ⟨balance, found, fits, raised⟩ := (balances j).1 inside
    rw [raised, found]
    simp only [Option.map_some, Option.getD_some]
    rw [Uint64.toNat_saturatingSub, Uint64.toNat_add_of_lt fits, (entries j inside).1]
    dsimp only
    have source := vote sourceSub sourceDeltas inside
    have target := vote (fun attestation member => sourceSub _ (targetSub _ member))
      targetDeltas inside
    have head := vote (fun attestation member => sourceSub _ (targetSub _ (headSub _ member)))
      headDeltas inside
    -- The inclusion pays the proposer shares, and at most one base reward to the validator.
    rw [inclusionEntries j, List.sum_map_add]
    have own := sum_ite_le_of_nodup
      (fun share : ValidatorIndex × PendingAttestation preset × Gwei => share.1.toNat)
      (fun share => (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
        share.2.1.inclusionDelay.toNat) j (base j) (l := shares)
      (by rw [← named, List.map_map] at distinct; exact distinct)
      fun share member same => by
        have := shareBase share member
        rw [same] at this
        exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans this)
    omega
  · intro j nonzero
    dsimp only at nonzero
    -- Some share names the proposer.
    obtain ⟨share, member, proposer⟩ : ∃ share ∈ shares,
        share.2.1.proposerIndex.toNat = j := by
      by_contra none
      apply nonzero
      refine List.sum_eq_zero fun x held => ?_
      obtain ⟨share, member, rfl⟩ := List.mem_map.mp held
      exact ite_eq_right fun same => none ⟨share, member, same⟩
    -- Its attestation is the earliest inclusion of its attester, a source vote.
    obtain ⟨k, inRange, earliest, -, -⟩ := (earliestInclusions_getD
      (registered _ (shareMember share member))).2 share.2.1 (facts share member).1
    have listing := earliest ▸ List.getElem_mem inRange
    unfold attestationsListing at listing
    obtain ⟨pair, pairMember, same⟩ := List.mem_map.mp listing
    rw [Array.toList_zip] at pairMember
    have source := List.of_mem_zip (List.mem_filter.mp pairMember).1
    exact ⟨pair.1, sourceSub _ (Array.mem_toList_iff.mp source.1), same ▸ proposer⟩
  · -- Each share pays one proposer, at most the proposer share of its attester's bound.
    refine (sum_range_ite_le _ _ _ shares).trans ?_
    calc (shares.map fun share => share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat).sum
        ≤ (shares.map fun share =>
            base share.1.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat).sum :=
          sum_map_le_sum_map fun share member => Nat.div_le_div_right (shareBase share member)
      _ = ((attesters.map UInt64.toNat).map fun i =>
            base i / preset.PROPOSER_REWARD_QUOTIENT.toNat).sum := by
          rw [← named, List.map_map, List.map_map]
          rfl
      -- The attesters are distinct, inside the registry and active in the previous epoch.
      _ = ∑ i ∈ (attesters.map UInt64.toNat).toFinset,
            base i / preset.PROPOSER_REWARD_QUOTIENT.toNat :=
          (List.sum_toFinset _ distinct).symm
      _ ≤ ∑ j ∈ positions with previous j, base j / preset.PROPOSER_REWARD_QUOTIENT.toNat := by
          refine Finset.sum_le_sum_of_subset fun i held => ?_
          obtain ⟨index, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp held)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (registered index member), active index member⟩

end EthLib.Consensus
