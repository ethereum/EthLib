module

public import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Participation
import Mathlib.Data.Nat.Sqrt
import EthLib.Base.Proofs.FilterM

/-!
# Proofs: the amount of each reward and penalty

These proofs state the reward and the penalty of each validator.

Each position of the registry must fit a 64-bit validator index.

They cover the flag and inactivity deltas from Altair, and the attestation deltas before Altair.

Every quotient rounds down.

No sum or product overflows.

No EIP specifies these Phase 0 and Altair rules, so the theorems below state them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The eligible validators -/

/-- The eligible indices name each validator at most once. -/
theorem getEligibleValidatorIndices_ok {eligible : List ValidatorIndex}
    -- The eligible validator indices of the state are `eligible`.
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    -- No validator index appears twice among the eligible indices.
    (eligible.map UInt64.toNat).Nodup ∧
      -- The eligibility of each validator of the registry is decided without an error.
      ∀ j (inside : j < state.validators.data.size), ∃ decided,
        isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok decided ∧
          -- A position is listed exactly when its validator is eligible.
          ((∃ index ∈ eligible, index.toNat = j) ↔ decided = true) := by
  -- The indices increase strictly, so no position repeats.
  refine ⟨List.pairwise_map.mpr ((getEligibleValidatorIndices_sorted computed).imp
    fun lt => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp lt)), ?_⟩
  have succeeds := filterMapM_ok_of_mem computed
  have member {x : Validator × Nat} : x ∈ state.validators.data.toList.zipIdx ↔
      ∃ inside : x.2 < state.validators.data.size, state.validators.data[x.2] = x.1 := by
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList, Array.getElem?_eq_some_iff]
  -- Each step succeeds, so it keeps the position exactly when it decides that it is eligible.
  have fits := getEligibleValidatorIndices_fits computed
  have toNat_eq {n : Nat} (small : n < 2 ^ 64) : n.toUInt64.toNat = n := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  obtain rfl := getEligibleValidatorIndices_eq computed
  intro j inside
  obtain ⟨_, found⟩ := succeeds (state.validators.data[j], j) (member.mpr ⟨inside, rfl⟩)
  simp only [bind_ok_iff] at found
  obtain ⟨decided, ok, -⟩ := found
  refine ⟨decided, ok, ⟨fun ⟨index, chosen, named⟩ => ?_, fun yes => ?_⟩⟩
  · obtain ⟨⟨validator, k⟩, kInside, image⟩ := List.mem_filterMap.mp chosen
    obtain ⟨lt, same⟩ := member.mp kInside
    dsimp only at image lt same
    subst same
    split at image
    · rename_i passes chose
      obtain ⟨passed, picked⟩ := Option.ite_none_right_eq_some.mp image
      obtain rfl := Option.some.inj picked
      obtain rfl : k = j :=
        (toNat_eq (fits _ kInside (by simp [chose, passed]))).symm.trans named
      rw [ok, Except.ok.injEq] at chose
      exact chose ▸ passed
    · simp at image
  · refine ⟨j.toUInt64, List.mem_filterMap.mpr ⟨(state.validators.data[j], j),
      member.mpr ⟨inside, rfl⟩, by simp [ok, yes]⟩,
      toNat_eq (fits (state.validators.data[j], j) (member.mpr ⟨inside, rfl⟩) (by simp [ok, yes]))⟩

/-- The unslashed attesters name each validator at most once. -/
theorem unslashedAmong_nodup {signers : List (List ValidatorIndex)}
    {attesters : List ValidatorIndex} (computed : unslashedAmong state signers = .ok attesters) :
    (attesters.map UInt64.toNat).Nodup := by
  unfold unslashedAmong at computed
  exact List.pairwise_map.mpr (((sortedSet_sorted _).sublist
    (sublist_of_filterM_ok computed)).imp fun lt => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp lt))

/-- Each unslashed attester of some pending attestations signs one of them and is not slashed. -/
theorem mem_getUnslashedAttestingIndices {attestations : Array (PendingAttestation preset)}
    {attesters : List ValidatorIndex}
    (listed : getUnslashedAttestingIndices state attestations = .ok attesters)
    {index : ValidatorIndex} (member : index ∈ attesters) :
    (∃ attestation ∈ attestations, ∃ signers,
      getPendingAttestingIndices state attestation = .ok signers ∧ index ∈ signers) ∧
      ∃ validator, getValidator state index = .ok validator ∧ validator.slashed = false := by
  unfold getUnslashedAttestingIndices at listed
  obtain ⟨lists, listsOk, among⟩ := bind_ok_iff.mp listed
  unfold unslashedAmong at among
  constructor
  -- The filter keeps only indices of the union of the signers.
  · have inSet := mem_of_filterM_ok among member
    rw [mem_sortedSet] at inSet
    obtain ⟨signers, held, signed⟩ := List.mem_flatten.mp inSet
    obtain ⟨attestation, pending, signersOk⟩ := mapM_ok_mem listsOk signers held
    exact ⟨attestation, Array.mem_toList_iff.mp pending, signers, signersOk, signed⟩
  -- The filter keeps an index only when its validator is not slashed.
  · have passes := passes_of_mem_filterM_ok among member
    obtain ⟨validator, found, kept⟩ := bind_ok_iff.mp passes
    refine ⟨validator, found, ?_⟩
    simpa [pure, Except.pure] using kept

/-! ## One entry of a fold over distinct indices -/

/-- A fold over indices that name each position at most once, read at one position. -/
theorem foldlM_entry {σ ε β : Type} {step : σ → ValidatorIndex → Except ε σ} {entry : σ → β}
    -- Each step keeps the entry at the position `j` when its index names another position.
    {j : Nat} (keeps : ∀ last index next, step last index = .ok next → index.toNat ≠ j →
      entry next = entry last) :
    -- For indices that name each position at most once, the fold takes `start` to `result`.
    ∀ {indices : List ValidatorIndex} {start result : σ}, (indices.map UInt64.toNat).Nodup →
      indices.foldlM step start = .ok result →
      -- If no index names the position, its entry stays.
      ((∀ index ∈ indices, index.toNat ≠ j) → entry result = entry start) ∧
        -- If one does, its entry is the one its step leaves from the starting entry.
        ∀ index ∈ indices, index.toNat = j →
          ∃ last next, entry last = entry start ∧ step last index = .ok next ∧
            entry result = entry next
  | [], start, result, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => rfl, fun _ absent => absurd absent List.not_mem_nil⟩
  | first :: rest, start, result, distinct, computed => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, folded⟩ := computed
    have later := foldlM_entry keeps distinct.2 folded
    refine ⟨fun absent => ?_, fun index member named => ?_⟩
    · rw [later.1 fun index inside => absent index (List.mem_cons_of_mem _ inside)]
      exact keeps _ _ _ stepped (absent first List.mem_cons_self)
    rcases List.mem_cons.mp member with rfl | inside
    -- The first index names the position, so no later index does.
    · refine ⟨start, middle, rfl, stepped, later.1 fun other inside same => ?_⟩
      exact distinct.1 (named ▸ same ▸ List.mem_map_of_mem inside)
    · have other : first.toNat ≠ j := fun same =>
        distinct.1 (same ▸ named ▸ List.mem_map_of_mem inside)
      obtain ⟨last, next, start', step', result'⟩ := later.2 index inside named
      exact ⟨last, next, start'.trans (keeps _ _ _ stepped other), step', result'⟩

/-! ## The flag deltas from Altair -/

/-- One step of the flag deltas, read at the entries of its own validator. -/
theorem addFlagDelta_getD_self {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    -- The step for the validator `index` takes the deltas `deltas` to `next`.
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    -- The validator has a base reward `base` under the total `total`.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- If the validator set the flag, the leak check gives `leak`.
      (participated.getD index.toNat false = true → ∃ leak, isInInactivityLeak state = .ok leak ∧
        -- Its reward entry then grows, without overflow, by nothing in a leak.
        (next.rewards.getD index.toNat 0).toNat = (deltas.rewards.getD index.toNat 0).toNat +
          -- Outside a leak it grows by its base reward times the weight of the flag.
          (if leak then 0 else base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
            -- That product is multiplied by the participating increments.
            participatingIncrements.toNat /
              -- It is divided by the active increments times the weight denominator, rounding down.
              (activeIncrements.toNat * WEIGHT_DENOMINATOR.toNat)) ∧
        -- Its penalty entry stays.
        next.penalties.getD index.toNat 0 = deltas.penalties.getD index.toNat 0) ∧
      -- The next two facts hold if the validator did not set the flag.
      (participated.getD index.toNat false = false →
        -- Its reward entry stays.
        next.rewards.getD index.toNat 0 = deltas.rewards.getD index.toNat 0 ∧
        -- Its penalty entry grows, without overflow, by nothing for the head flag.
        (next.penalties.getD index.toNat 0).toNat = (deltas.penalties.getD index.toNat 0).toNat +
          (if flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX then 0
            -- For another flag it grows by its base reward times the weight of the flag.
            else base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat /
              -- That product is divided, rounding down, by the weight denominator.
              WEIGHT_DENOMINATOR.toNat)) := by
  obtain ⟨base, baseOk⟩ := addFlagDelta_base computed
  refine ⟨base, baseOk, fun set => ?_, fun unset => ?_⟩
  · -- The set branch adds the reward of a set flag, and keeps the penalty.
    obtain ⟨leak, leakOk⟩ := addFlagDelta_leak computed set
    exact ⟨leak, leakOk, addFlagDelta_reward_of_set computed set baseOk leakOk,
      addFlagDelta_penalty computed (.inl set)⟩
  refine ⟨addFlagDelta_reward computed (.inl unset), ?_⟩
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, baseOk, Except.ok.injEq,
    exists_eq_left', unset, Bool.false_eq_true, ↓reduceIte] at computed
  split at computed
  · rename_i head
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp [head]
  · rename_i notHead
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨scaled, scaledOk, added, addedOk, rfl⟩ := computed
    rw [mulChecked_ok_iff] at scaledOk
    rw [addDelta_getD_self addedOk, UInt64.toNat_div, scaledOk.2]
    simp only [notHead, ↓reduceIte]

/-- One step of the flag deltas keeps the entries of the other validators. -/
theorem addFlagDelta_getD_of_ne {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) {j : Nat} (other : j ≠ index.toNat) :
    (next.rewards.getD j 0, next.penalties.getD j 0) =
      (deltas.rewards.getD j 0, deltas.penalties.getD j 0) := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, ok, rfl⟩ := computed
      rw [addDelta_getD_of_ne ok other]
  · split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, ok, rfl⟩ := computed
      rw [addDelta_getD_of_ne ok other]

/-- A validator of the registry is marked exactly when its own index is listed.

Each position of the registry must fit 64 bits. -/
theorem markIndices_getD_iff (indexable : state.RegistryIndexable) {j : Nat}
    (inside : j < state.validators.data.size) (indices : List ValidatorIndex) :
    (markIndices state.validators.data.size indices).getD j false = true ↔
      j.toUInt64 ∈ indices := by
  have small := toNat_toUInt64_of_indexable indexable inside
  rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
  simp only [inside, ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨index, member, named⟩
    rwa [show index = j.toUInt64 from UInt64.toNat_inj.mp (named.trans small.symm)] at member
  · exact fun member => ⟨_, member, small⟩

/-- From Altair, the flag deltas of each validator. -/
theorem getFlagIndexDeltas_getD
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The deltas of the flag `flagIndex` are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas state altair flagIndex = .ok { rewards, penalties }) :
    -- The participants, their balance and the total active balance are read without an error.
    ∃ participating participatingBalance total,
      -- The unslashed participants of the flag in the previous epoch are `participating`.
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
        (getPreviousEpoch state) = .ok participating ∧
      -- Their total effective balance, at least one increment, is `participatingBalance`.
      getTotalBalance state participating = .ok participatingBalance ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- Each position `j` of the registry has an eligibility `eligible`.
      ∀ j (inside : j < state.validators.data.size), ∃ eligible,
        -- The eligibility check of its validator for the previous epoch gives `eligible`.
        isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok eligible ∧
        -- A validator that is not eligible has no reward and no penalty.
        (eligible = false → rewards.getD j 0 = 0 ∧ penalties.getD j 0 = 0) ∧
        -- An eligible validator has a base reward `base` under `total`.
        (eligible = true → ∃ base, getBaseReward state total j.toUInt64 = .ok base ∧
          -- For an unslashed participant, the leak check gives `leak`.
          (j.toUInt64 ∈ participating → ∃ leak, isInInactivityLeak state = .ok leak ∧
            -- Its reward is nothing in a leak.
            (rewards.getD j 0).toNat = (if leak then 0 else
              -- Outside a leak it is its base reward times the weight of the flag.
              base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
                -- That product is multiplied by the whole increments of `participatingBalance`.
                (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
                -- That is divided, rounding down, by the whole increments of `total`.
                (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
                  -- The divisor is also multiplied by the weight denominator.
                  WEIGHT_DENOMINATOR.toNat)) ∧
            -- It pays no penalty.
            penalties.getD j 0 = 0) ∧
          -- An eligible validator that is not among the participants earns nothing.
          (j.toUInt64 ∉ participating → rewards.getD j 0 = 0 ∧
            -- Its penalty is nothing for the head flag.
            (penalties.getD j 0).toNat = (if flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX then 0
              -- For another flag it is its base reward times the weight of the flag.
              else base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat /
                -- That product is divided, rounding down, by the weight denominator.
                WEIGHT_DENOMINATOR.toNat))) := by
  have whole := computed
  obtain ⟨participating, participatingBalance, total, eligible, participatingOk, balanceOk,
    totalOk, -, eligibleOk, folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  obtain ⟨distinct, decided⟩ := getEligibleValidatorIndices_ok eligibleOk
  refine ⟨participating, participatingBalance, total, participatingOk, balanceOk, totalOk,
    fun j inside => ?_⟩
  obtain ⟨isEligible, eligibleJ, named⟩ := decided j inside
  have small := toNat_toUInt64_of_indexable indexable inside
  -- Only the step of the validator itself changes its entries, and they start at zero.
  have entry := foldlM_entry (entry := fun deltas : RewardsAndPenalties =>
      (deltas.rewards.getD j 0, deltas.penalties.getD j 0)) (j := j)
    (fun _ _ _ step other => addFlagDelta_getD_of_ne step (Ne.symm other)) distinct folded
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, inside, ↓reduceIte,
    Option.getD_some] at entry
  refine ⟨isEligible, eligibleJ, fun no => ?_, fun yes => ?_⟩
  · have absent : ∀ index ∈ eligible, index.toNat ≠ j := fun index member same =>
      Bool.false_ne_true (no ▸ named.mp ⟨index, member, same⟩)
    have := entry.1 absent
    simp only [Prod.mk.injEq] at this
    simp only [Array.getD_eq_getD_getElem?, this, and_self]
  · obtain ⟨index, member, same⟩ := named.mpr yes
    obtain ⟨last, next, start, step, result⟩ := entry.2 index member same
    obtain rfl : index = j.toUInt64 := UInt64.toNat_inj.mp (same.trans small.symm)
    simp only [Prod.mk.injEq] at start result
    obtain ⟨base, baseOk, -, unset⟩ := addFlagDelta_getD_self step
    simp only [Array.getD_eq_getD_getElem?, small] at unset
    refine ⟨base, baseOk, fun present => ?_, fun absent => ?_⟩
    -- A participant's reward and penalty are the merged theorems on the set flag.
    · obtain ⟨base', leak, baseOk', leakOk, reward⟩ :=
        getFlagIndexDeltas_reward indexable whole participatingOk balanceOk totalOk present
      obtain rfl : base' = base := Except.ok.inj (baseOk'.symm.trans baseOk)
      have penalty := getFlagIndexDeltas_present whole participatingOk present
        (by rw [small]; exact inside)
      rw [small] at reward penalty
      exact ⟨leak, leakOk, reward, penalty⟩
    · have unmarked : (markIndices state.validators.data.size participating)[j]?.getD false =
          false := by
        rw [← Array.getD_eq_getD_getElem?]
        simpa using mt (markIndices_getD_iff indexable inside participating).mp absent
      obtain ⟨-, penalty⟩ := unset unmarked
      refine ⟨getFlagIndexDeltas_absent whole participatingOk fun participant member named =>
        absent (UInt64.toNat_inj.mp (named.trans small.symm) ▸ member), ?_⟩
      simp only [Array.getD_eq_getD_getElem?, result.2, penalty, start.2]
      simp

/-- One step of the flag deltas adds less than `2^58` to both deltas of its validator.

A reward is a 64-bit product over a nonzero multiple of the weight denominator, 64.

A penalty is a 64-bit product over that denominator.

The Altair beacon chain specification sets the denominator, §Constants, Incentivization weights. -/
theorem addFlagDelta_getD_self_lt {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    -- One step of the flag deltas at `index` takes `deltas` to `next`.
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    -- The reward at `index` is below its old value plus `2^58`.
    (next.rewards.getD index.toNat 0).toNat < (deltas.rewards.getD index.toNat 0).toNat + 2 ^ 58 ∧
      -- The penalty at `index` is below its old value plus `2^58`.
      (next.penalties.getD index.toNat 0).toNat <
        (deltas.penalties.getD index.toNat 0).toNat + 2 ^ 58 := by
  have weight : WEIGHT_DENOMINATOR.toNat = 64 := rfl
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    -- In a leak the step keeps both entries.
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      omega
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨numerator, -, denominator, denominatorOk, reward, rewardOk, added, addedOk, rfl⟩ :=
        computed
      rw [mulChecked_ok_iff, weight] at denominatorOk
      rw [divChecked_ok_iff] at rewardOk
      -- The denominator is not zero, so it is at least the weight denominator.
      have nonzero : denominator.toNat ≠ 0 := fun zero =>
        rewardOk.1 (UInt64.toNat_inj.mp (by rw [zero, UInt64.toNat_zero]))
      have least : 64 ≤ denominator.toNat := by omega
      have quotient : reward.toNat ≤ numerator.toNat / 64 := by
        rw [rewardOk.2]
        exact Nat.div_le_div_left least (by decide)
      have wide := numerator.toNat_lt_size
      simp only [UInt64.size] at wide
      dsimp only
      rw [addDelta_getD_self addedOk]
      omega
  · split at computed
    -- A validator that did not set the head flag pays no penalty.
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      omega
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨scaled, -, added, addedOk, rfl⟩ := computed
      have wide := scaled.toNat_lt_size
      simp only [UInt64.size] at wide
      dsimp only
      rw [addDelta_getD_self addedOk, UInt64.toNat_div, weight]
      omega

/-- Each reward and each penalty of the flag deltas from Altair is below `2^58`. -/
theorem getFlagIndexDeltas_getD_lt {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas state altair flagIndex = .ok { rewards, penalties }) (j : Nat) :
    (rewards.getD j 0).toNat < 2 ^ 58 ∧ (penalties.getD j 0).toNat < 2 ^ 58 := by
  obtain ⟨_, _, _, eligible, -, -, -, -, eligibleOk, folded⟩ :=
    getFlagIndexDeltas_ok_iff.mp computed
  -- Only the step of the validator at the position changes its entries, and they start at zero.
  have entry := foldlM_entry (entry := fun deltas : RewardsAndPenalties =>
      (deltas.rewards.getD j 0, deltas.penalties.getD j 0)) (j := j)
    (fun _ _ _ step other => addFlagDelta_getD_of_ne step (Ne.symm other))
    (getEligibleValidatorIndices_ok eligibleOk).1 folded
  simp only [replicate_getD_zero] at entry
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, same⟩ := named
    obtain ⟨last, next, start, step, ended⟩ := entry.2 index member same
    simp only [Prod.mk.injEq] at start ended
    have bound := addFlagDelta_getD_self_lt step
    rw [same, start.1, start.2, UInt64.toNat_zero, Nat.zero_add, ← ended.1, ← ended.2] at bound
    exact bound
  · have kept := entry.1 fun index member same => named ⟨index, member, same⟩
    simp only [Prod.mk.injEq] at kept
    rw [kept.1, kept.2, UInt64.toNat_zero]
    omega

/-! ## The inactivity deltas from Altair -/

/-- One step of the inactivity penalties from Altair keeps the entries of the other validators. -/
theorem addInactivityScorePenalty_getD_of_ne {config : Config} {altair : .altair ≤ fork}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    (computed : addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next)
    {j : Nat} (other : j ≠ index.toNat) : next.getD j 0 = penalties.getD j 0 := by
  unfold addInactivityScorePenalty at computed
  split at computed
  · cases computed
    rfl
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, _, _, ok⟩ := computed
      exact addDelta_getD_of_ne ok other
    · cases computed

/-- One step of the inactivity penalties from Altair, read at the index of its own validator. -/
theorem addInactivityScorePenalty_getD_self {config : Config}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The target flags, the penalties before and after, and a validator index.
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    -- The step for the index takes `penalties` to `next`.
    (computed : addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next)
    -- The validator missed the target.
    (missed : targetMatched.getD index.toNat false = false) :
    -- The index reads a validator `validator`.
    ∃ validator score, getValidator state index = .ok validator ∧
      -- The index reads an inactivity score `score`.
      (state.inactivityScores altair).data[index.toNat]? = some score ∧
      -- The entry grows, without overflow, by effective balance * score / (bias * quotient).
      (next.getD index.toNat 0).toNat = (penalties.getD index.toNat 0).toNat +
        validator.effectiveBalance.toNat * score.toNat / (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  unfold addInactivityScorePenalty at computed
  simp only [missed, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, validatorOk, computed⟩ := computed
  split at computed
  · rename_i score scoreOk
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨numerator, numeratorOk, denominator, denominatorOk, penalty, penaltyOk, added⟩ :=
      computed
    rw [mulChecked_ok_iff] at numeratorOk denominatorOk
    rw [divChecked_ok_iff] at penaltyOk
    refine ⟨validator, score, validatorOk, scoreOk, ?_⟩
    rw [addDelta_getD_self added, penaltyOk.2, numeratorOk.2, denominatorOk.2]
  · cases computed

/-- A validator of the registry is the one that its own index reads. -/
theorem getValidator_toUInt64 (indexable : state.RegistryIndexable) {j : Nat}
    (inside : j < state.validators.data.size) :
    getValidator state j.toUInt64 = .ok state.validators.data[j] := by
  simp [getValidator, toNat_toUInt64_of_indexable indexable inside, inside]

/-- From Altair, in a leak and outside one, the inactivity deltas of each validator. -/
theorem getInactivityPenaltyDeltas_getD_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {rewards penalties : Array Gwei}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The inactivity deltas are `rewards` and `penalties`.
    (computed : getInactivityPenaltyDeltas config state = .ok { rewards, penalties }) :
    -- The unslashed validators with a timely target in the previous epoch are `matching`.
    ∃ matching, getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
        (getPreviousEpoch state) = .ok matching ∧
      -- Each position `j` of the registry has an eligibility `eligible`.
      ∀ j (inside : j < state.validators.data.size), ∃ eligible,
        -- The eligibility check of its validator for the previous epoch gives `eligible`.
        isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok eligible ∧
        -- The deltas hold no reward.
        rewards.getD j 0 = 0 ∧
        -- A validator that is not eligible, or is among `matching`, pays no inactivity penalty.
        (eligible = false ∨ j.toUInt64 ∈ matching → penalties.getD j 0 = 0) ∧
        -- The next facts hold for an eligible validator that is not among `matching`.
        (eligible = true → j.toUInt64 ∉ matching → ∃ score,
          -- Its inactivity score is `score`.
          (state.inactivityScores altair).data[j]? = some score ∧
          -- It pays its effective balance times its inactivity score.
          (penalties.getD j 0).toNat = state.validators.data[j].effectiveBalance.toNat *
            -- That product is divided, rounding down, by the score bias times the penalty quotient.
            score.toNat / (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  have noRewards := getInactivityPenaltyDeltas_rewards computed
  have whole := computed
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨matching, matchingOk, eligible, eligibleOk, penalties, folded, -, rfl⟩ := computed
  obtain ⟨distinct, decided⟩ := getEligibleValidatorIndices_ok eligibleOk
  refine ⟨matching, matchingOk, fun j inside => ?_⟩
  obtain ⟨isEligible, eligibleJ, named⟩ := decided j inside
  have small := toNat_toUInt64_of_indexable indexable inside
  -- Only the step of the validator itself changes its entry, and it starts at zero.
  have entry := foldlM_entry (entry := fun deltas : Array Gwei => deltas.getD j 0) (j := j)
    (fun _ _ _ step other => addInactivityScorePenalty_getD_of_ne step (Ne.symm other))
    distinct folded
  rw [replicate_getD_zero] at entry
  refine ⟨isEligible, eligibleJ, noRewards j, fun exempt => ?_, fun yes missed => ?_⟩
  · rcases exempt with no | present
    · exact entry.1 fun index member same =>
        Bool.false_ne_true (no ▸ named.mp ⟨index, member, same⟩)
    -- A timely target is the merged theorem.
    · have penalty := getInactivityPenaltyDeltas_target altair whole matchingOk present
        (by rw [small]; exact inside)
      rwa [small] at penalty
  · obtain ⟨index, member, same⟩ := named.mpr yes
    obtain ⟨last, next, start, step, result⟩ := entry.2 index member same
    obtain rfl : index = j.toUInt64 := UInt64.toNat_inj.mp (same.trans small.symm)
    have unmarked : (markIndices state.validators.data.size matching).getD j.toUInt64.toNat false =
        false := by
      rw [small]
      simpa using mt (markIndices_getD_iff indexable inside matching).mp missed
    obtain ⟨validator, score, validatorOk, scoreOk, penalty⟩ :=
      addInactivityScorePenalty_getD_self step unmarked
    rw [getValidator_toUInt64 indexable inside, Except.ok.injEq] at validatorOk
    subst validatorOk
    rw [small] at scoreOk penalty
    refine ⟨score, scoreOk, ?_⟩
    rw [result, penalty, start]
    simp

/-- One step of the inactivity penalties from Altair adds at most a bound to its validator. -/
private theorem addInactivityScorePenalty_getD_self_le {config : Config}
    -- The target flags, the penalties before and after, and a validator index.
    {altair : .altair ≤ fork} {targetMatched : Array Bool} {penalties next : Array Gwei}
    {index : ValidatorIndex}
    -- The step for the index takes `penalties` to `next`.
    (computed : addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next) :
    -- The entry grows by at most `floor((2^64 - 1) / (B * Q))`, for bias `B` and quotient `Q`.
    (next.getD index.toNat 0).toNat ≤ (penalties.getD index.toNat 0).toNat +
      (2 ^ 64 - 1) / (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  unfold addInactivityScorePenalty at computed
  split at computed
  -- A validator that hit the target pays nothing.
  · cases computed
    exact Nat.le_add_right _ _
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
      obtain ⟨numerator, -, denominator, denominatorOk, penalty, penaltyOk, added⟩ := computed
      rw [mulChecked_ok_iff] at denominatorOk
      rw [divChecked_ok_iff] at penaltyOk
      rw [addDelta_getD_self added, penaltyOk.2, ← denominatorOk.2]
      -- The numerator has 64 bits, so it is at most `2^64 - 1`.
      have wide := numerator.toNat_lt_size
      simp only [UInt64.size] at wide
      exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
    · cases computed

/-- From Altair, each inactivity penalty is at most `floor((2^64 - 1) / (B * Q))`.

Here `B` is the inactivity score bias and `Q` the inactivity penalty quotient of the fork. -/
theorem getInactivityPenaltyDeltas_getD_le_of_altair {config : Config} (altair : .altair ≤ fork)
    {rewards penalties : Array Gwei}
    (computed : getInactivityPenaltyDeltas config state = .ok { rewards, penalties }) (j : Nat) :
    (penalties.getD j 0).toNat ≤ (2 ^ 64 - 1) / (config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, -, eligible, eligibleOk, final, folded, -, rfl⟩ := computed
  -- Only the step of the validator at the position changes its entry, and it starts at zero.
  have entry := foldlM_entry (entry := fun deltas : Array Gwei => deltas.getD j 0) (j := j)
    (fun _ _ _ step other => addInactivityScorePenalty_getD_of_ne step (Ne.symm other))
    (getEligibleValidatorIndices_ok eligibleOk).1 folded
  rw [replicate_getD_zero] at entry
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, same⟩ := named
    obtain ⟨last, next, start, step, ended⟩ := entry.2 index member same
    have bound := addInactivityScorePenalty_getD_self_le step
    rw [same, start, UInt64.toNat_zero, Nat.zero_add] at bound
    rw [ended]
    exact bound
  · rw [entry.1 fun index member same => named ⟨index, member, same⟩, UInt64.toNat_zero]
    exact Nat.zero_le _

/-! ## The deltas of each kind of vote before Altair -/

/-- Outside a leak, a matching vote divides by zero exactly as stated here. -/
theorem componentDelta_eq_divisionByZero_iff {base attestingBalance total : Gwei}
    -- The chain is not in a leak.
    (calm : isInInactivityLeak state = .ok false) :
    -- The delta of a matching vote fails with a division by zero exactly in the cases below.
    componentDelta state true base attestingBalance total =
        .error (.accessor (.arith .divisionByZero)) ↔
      -- The increment is zero.
      preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∨
        -- Or the total is below one increment, and the product of the reward fits in 64 bits.
        (total < preset.EFFECTIVE_BALANCE_INCREMENT ∧
          base.toNat * (attestingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) <
            2 ^ 64) := by
  simp only [componentDelta, ↓reduceIte, calm, ok_bind, Bool.false_eq_true]
  by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
  · simp [zero, divChecked, liftAccessor, liftArith, Except.mapError, bind, Except.bind]
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun same => zero (UInt64.toNat_inj.mp same)
  -- The total has no whole increment exactly when it is below one increment.
  have empty : total / preset.EFFECTIVE_BALANCE_INCREMENT = 0 ↔
      total < preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_zero, UInt64.lt_iff_toNat_lt,
      Nat.div_eq_zero_iff_lt positive]
  by_cases fits : base.toNat *
      (attestingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64 <;>
    by_cases below : total / preset.EFFECTIVE_BALANCE_INCREMENT = 0 <;>
      simp [zero, divChecked, mulChecked, UInt64.toNat_div, fits, below, empty.symm, liftAccessor,
        liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A validator whose vote matches pays no penalty for that kind of vote. -/
theorem componentDelta_matched {base attestingBalance total reward penalty : Gwei}
    -- The delta of a matching vote with the base reward `base` is `reward` and `penalty`.
    (computed : componentDelta state true base attestingBalance total = .ok (reward, penalty)) :
    -- The leak check gives `leak`, and the penalty is zero.
    ∃ leak, isInInactivityLeak state = .ok leak ∧ penalty = 0 ∧
      -- In a leak the reward is the base reward.
      reward.toNat = if leak then base.toNat else
        -- Otherwise it is the base reward times the whole increments of `attestingBalance`.
        base.toNat * (attestingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
          -- That product is divided, rounding down, by the whole increments of `total`.
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  simp only [componentDelta, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨leak, leakOk, computed⟩ := computed
  refine ⟨leak, leakOk, ?_⟩
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, divChecked_ok_iff, mulChecked_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨_, ⟨_, ⟨-, attesting⟩, _, ⟨-, product⟩, _, ⟨-, active⟩, -, value⟩, rfl, rfl⟩ := computed
    simp [value, product, attesting, active]
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    simp

/-- The deltas of each validator for one kind of vote, matched by some pending attestations. -/
theorem getAttestationComponentDeltas_getD {attestations : Array (PendingAttestation preset)}
    {rewards penalties : Array Gwei}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The deltas for the votes of `attestations` are `rewards` and `penalties`.
    (computed : getAttestationComponentDeltas state attestations = .ok { rewards, penalties }) :
    -- The total active balance is `total`.
    ∃ total attesters attestingBalance, getTotalActiveBalance state = .ok total ∧
      -- The unslashed signers of `attestations` are `attesters`.
      getUnslashedAttestingIndices state attestations = .ok attesters ∧
      -- Their total effective balance, at least one increment, is `attestingBalance`.
      getTotalBalance state attesters = .ok attestingBalance ∧
      -- Each position `j` of the registry has an eligibility `eligible`.
      ∀ j (inside : j < state.validators.data.size), ∃ eligible,
        -- The eligibility check of its validator for the previous epoch gives `eligible`.
        isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok eligible ∧
        -- A validator that is not eligible has no reward and no penalty.
        (eligible = false → rewards.getD j 0 = 0 ∧ penalties.getD j 0 = 0) ∧
        -- An eligible validator has a base reward `base` under `total`.
        (eligible = true → ∃ base, getBaseReward state total j.toUInt64 = .ok base ∧
          -- For an eligible validator among the unslashed signers, the leak check gives `leak`.
          (j.toUInt64 ∈ attesters → ∃ leak, isInInactivityLeak state = .ok leak ∧
            -- In a leak its reward is its base reward.
            (rewards.getD j 0).toNat = (if leak then base.toNat else
              -- Otherwise it is its base reward times the whole increments of `attestingBalance`.
              base.toNat * (attestingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
                -- That product is divided, rounding down, by the whole increments of `total`.
                (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ∧
            -- It pays no penalty.
            penalties.getD j 0 = 0) ∧
          -- An eligible validator that is not among them earns nothing and pays its base reward.
          (j.toUInt64 ∉ attesters → rewards.getD j 0 = 0 ∧ penalties.getD j 0 = base)) := by
  have whole := computed
  simp only [getAttestationComponentDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨total, totalOk, attesters, attestersOk, attestingBalance, balanceOk, eligible,
    eligibleOk, folded⟩ := computed
  obtain ⟨distinct, decided⟩ := getEligibleValidatorIndices_ok eligibleOk
  refine ⟨total, attesters, attestingBalance, totalOk, attestersOk, balanceOk,
    fun j inside => ?_⟩
  obtain ⟨isEligible, eligibleJ, named⟩ := decided j inside
  have small := toNat_toUInt64_of_indexable indexable inside
  -- Only the step of the validator itself changes its entries, and they start at zero.
  have entry := foldlM_entry (entry := fun deltas : RewardsAndPenalties =>
      (deltas.rewards.getD j 0, deltas.penalties.getD j 0)) (j := j)
      (fun ⟨rewards, penalties⟩ index next step other => by
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, _, ⟨_, _⟩, _, _, rewardsOk, _, penaltiesOk, rfl⟩ := step
      rw [addDelta_getD_of_ne rewardsOk (Ne.symm other),
        addDelta_getD_of_ne penaltiesOk (Ne.symm other)]) distinct folded
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, inside, ↓reduceIte,
    Option.getD_some] at entry
  refine ⟨isEligible, eligibleJ, fun no => ?_, fun yes => ?_⟩
  · have := entry.1 fun index member same =>
      Bool.false_ne_true (no ▸ named.mp ⟨index, member, same⟩)
    simp only [Prod.mk.injEq] at this
    simp only [Array.getD_eq_getD_getElem?, this, and_self]
  · obtain ⟨index, member, same⟩ := named.mpr yes
    obtain ⟨⟨lastRewards, lastPenalties⟩, next, start, step, result⟩ := entry.2 index member same
    obtain rfl : index = j.toUInt64 := UInt64.toNat_inj.mp (same.trans small.symm)
    simp only [Prod.mk.injEq] at start result
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨base, baseOk, ⟨reward, penalty⟩, delta, newRewards, rewardsOk, newPenalties,
      penaltiesOk, rfl⟩ := step
    have rewardAdded := addDelta_getD_self rewardsOk
    have penaltyAdded := addDelta_getD_self penaltiesOk
    simp only [small, Array.getD_eq_getD_getElem?, start] at rewardAdded penaltyAdded
    refine ⟨base, baseOk, fun present => ?_, fun absent => ?_⟩
    · have marked := (markIndices_getD_iff indexable inside attesters).mpr present
      rw [Array.getD_eq_getD_getElem?] at marked
      rw [small, marked] at delta
      obtain ⟨leak, leakOk, rfl, value⟩ := componentDelta_matched delta
      refine ⟨leak, leakOk, ?_, ?_⟩
      · simp only [Array.getD_eq_getD_getElem?, result.1, rewardAdded, value]
        simp
      · apply UInt64.toNat_inj.mp
        simp only [Array.getD_eq_getD_getElem?, result.2, penaltyAdded]
        simp
    · have unmarked : (markIndices state.validators.data.size attesters).getD j false = false := by
        simpa using mt (markIndices_getD_iff indexable inside attesters).mp absent
      rw [Array.getD_eq_getD_getElem?] at unmarked
      rw [small, unmarked, componentDelta_unmatched, Except.ok.injEq, Prod.mk.injEq] at delta
      obtain ⟨rfl, rfl⟩ := delta
      -- An absent signer earns nothing, by the merged theorem.
      refine ⟨getAttestationComponentDeltas_absent whole attestersOk fun attester member named =>
        absent (UInt64.toNat_inj.mp (named.trans small.symm) ▸ member), ?_⟩
      apply UInt64.toNat_inj.mp
      simp only [Array.getD_eq_getD_getElem?, result.2, penaltyAdded]
      simp

/-- One step of the inactivity penalties before Altair keeps the entries of the other validators. -/
theorem addInactivityPenalty_getD_of_ne {total : Gwei} {delay : Epoch}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    (computed : addInactivityPenalty state total delay targetMatched penalties index = .ok next)
    {j : Nat} (other : j ≠ index.toNat) : next.getD j 0 = penalties.getD j 0 := by
  simp only [addInactivityPenalty, bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, paid, paidOk, computed⟩ := computed
  rw [← addDelta_getD_of_ne paidOk other]
  split at computed
  · cases computed
    rfl
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, added⟩ := computed
    exact addDelta_getD_of_ne added other

/-- The proposer share of a base reward is that reward over the proposer reward quotient.

It fails exactly when that quotient is zero. -/
theorem proposerReward_ok_iff {base share : Gwei} :
    proposerReward preset base = .ok share ↔ preset.PROPOSER_REWARD_QUOTIENT ≠ 0 ∧
      share.toNat = base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat :=
  divChecked_ok_iff

/-- Adding an amount to the deltas succeeds exactly when the index is inside and the sum fits. -/
private theorem addDelta_exists_ok_iff {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} :
    (∃ result, addDelta deltas index amount = .ok result) ↔ index.toNat < deltas.size ∧
      (deltas.getD index.toNat 0).toNat + amount.toNat < 2 ^ 64 := by
  refine ⟨fun ⟨result, added⟩ => ⟨?_, addDelta_getD_self added ▸ UInt64.toNat_lt _⟩,
    fun ⟨inside, fits⟩ => addDelta_exists_ok inside fits⟩
  unfold addDelta at added
  split at added
  · assumption
  · cases added

/-- Adding an amount to the deltas never divides by zero. -/
private theorem addDelta_ne_divisionByZero {deltas : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} :
    addDelta deltas index amount ≠ .error (.accessor (.arith .divisionByZero)) := by
  unfold addDelta addChecked
  split
  · split <;> simp [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
  · simp [throw, throwThe, MonadExceptOf.throw]

/-- After its base reward, an inactivity penalty before Altair divides by zero exactly as stated.
-/
theorem addInactivityPenalty_eq_divisionByZero_iff {total base : Gwei} {delay : Epoch}
    {targetMatched : Array Bool} {penalties : Array Gwei} {index : ValidatorIndex}
    {validator : Validator}
    -- The base reward of the validator is `base`.
    (based : getBaseReward state total index = .ok base)
    -- The index names `validator`, which that read finds.
    (found : getValidator state index = .ok validator) :
    -- The step fails with a division by zero exactly when the facts below hold, in its order.
    addInactivityPenalty state total delay targetMatched penalties index =
        .error (.accessor (.arith .divisionByZero)) ↔
      -- The base rewards of an epoch fit in 64 bits.
      BASE_REWARDS_PER_EPOCH.toNat * base.toNat < 2 ^ 64 ∧
        -- The quotient of the proposer reward is zero.
        (preset.PROPOSER_REWARD_QUOTIENT = 0 ∨
          -- Or the penalties have an entry for the validator.
          (index.toNat < penalties.size ∧
            -- That entry has room for those base rewards less the proposer share.
            (penalties.getD index.toNat 0).toNat + (BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
              base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) < 2 ^ 64 ∧
            -- The validator missed the target.
            targetMatched.getD index.toNat false = false ∧
            -- Its effective balance times the delay fits in 64 bits.
            validator.effectiveBalance.toNat * delay.toNat < 2 ^ 64 ∧
            -- The inactivity penalty quotient is zero.
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT = 0)) := by
  unfold addInactivityPenalty
  simp only [based, liftAccessor, liftArith, Except.mapError, ok_bind]
  -- A product that does not fit fails with an overflow, before each quotient.
  by_cases large : 2 ^ 64 ≤ BASE_REWARDS_PER_EPOCH.toNat * base.toNat
  · rw [(mulChecked_error_iff (fault := .overflow)).mpr ⟨rfl, large⟩]
    simp [Nat.not_lt.mpr large, bind, Except.bind]
  have full := Nat.lt_of_not_le large
  simp only [mulChecked_of_lt full, ok_bind, full, true_and]
  -- A zero quotient of the proposer reward gives the first division by zero.
  by_cases share : preset.PROPOSER_REWARD_QUOTIENT = 0
  · simp [share, proposerReward, divChecked, bind, Except.bind]
  -- The share is at most the base reward, so the difference computes.
  have shareLe : base / preset.PROPOSER_REWARD_QUOTIENT ≤ BASE_REWARDS_PER_EPOCH * base := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt full]
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ (by decide))
  have paidBack : (BASE_REWARDS_PER_EPOCH * base - base / preset.PROPOSER_REWARD_QUOTIENT).toNat =
      BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
        base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ shareLe, UInt64.toNat_mul, Nat.mod_eq_of_lt full,
      UInt64.toNat_div]
  simp only [proposerReward, divChecked, share, ↓reduceIte, ok_bind, subChecked, shareLe, false_or]
  -- The entry then takes what the validator pays back, or the step fails with another error.
  rw [bind_eq_error_iff, or_iff_right addDelta_ne_divisionByZero, ← and_assoc, ← paidBack,
    ← addDelta_exists_ok_iff, ← exists_and_right]
  refine exists_congr fun paid => and_congr_right fun _ => ?_
  -- A validator that voted for the target pays nothing more.
  by_cases matched : targetMatched.getD index.toNat false = true
  · simp [matched, pure, Except.pure]
  simp only [matched, Bool.false_eq_true, ↓reduceIte, found, ok_bind, true_and]
  -- A scaled balance that does not fit fails with an overflow, before the last quotient.
  by_cases wide : 2 ^ 64 ≤ validator.effectiveBalance.toNat * delay.toNat
  · rw [(mulChecked_error_iff (fault := .overflow)).mpr ⟨rfl, wide⟩]
    simp [Nat.not_lt.mpr wide, bind, Except.bind]
  have scaled := Nat.lt_of_not_le wide
  by_cases quotient : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT = 0
  · simp [quotient, scaled, mulChecked_of_lt scaled, bind, Except.bind]
  · simp only [mulChecked_of_lt scaled, quotient, ↓reduceIte, ok_bind, and_false, iff_false]
    exact addDelta_ne_divisionByZero

/-- One step of the inactivity penalties before Altair, read at the entry of its own validator. -/
theorem addInactivityPenalty_getD_self {total : Gwei} {delay : Epoch}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    -- The step for the validator `index` takes the penalties `penalties` to `next`.
    (computed : addInactivityPenalty state total delay targetMatched penalties index = .ok next) :
    -- The validator has a base reward `base` under the total `total`.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- The next fact holds if the validator matched the target.
      (targetMatched.getD index.toNat false = true →
        -- Its entry grows, without overflow or underflow, by the amount on the lines below.
        (next.getD index.toNat 0).toNat = (penalties.getD index.toNat 0).toNat +
          -- That amount is `BASE_REWARDS_PER_EPOCH` base rewards.
          (BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
            -- The proposer share of one base reward is taken off that amount.
            base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat)) ∧
      -- The next facts hold if the validator missed the target.
      (targetMatched.getD index.toNat false = false → ∃ validator,
        -- The index reads the validator `validator`.
        getValidator state index = .ok validator ∧
        -- Its entry grows, without overflow or underflow, by the same amount.
        (next.getD index.toNat 0).toNat = (penalties.getD index.toNat 0).toNat +
          (BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
            base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) +
          -- It also grows by the effective balance of the validator times `delay`.
          validator.effectiveBalance.toNat * delay.toNat /
            -- That product is divided, rounding down, by the inactivity penalty quotient.
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  simp only [addInactivityPenalty, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, proposerReward_ok_iff] at computed
  obtain ⟨base, baseOk, full, fullOk, paidBack, ⟨share, ⟨-, shareValue⟩, paidBackOk⟩, paid, paidOk,
    computed⟩ := computed
  rw [mulChecked_ok_iff] at fullOk
  rw [subChecked_ok_iff] at paidBackOk
  have first := addDelta_getD_self paidOk
  rw [paidBackOk.2, fullOk.2, shareValue] at first
  refine ⟨base, baseOk, fun matched => ?_, fun missed => ?_⟩
  · simp only [matched, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact first
  · simp only [missed, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok,
      mapError_ok_iff, divChecked_ok_iff] at computed
    obtain ⟨validator, validatorOk, penalty, ⟨scaled, scaledOk, -, penaltyValue⟩, added⟩ := computed
    rw [mulChecked_ok_iff] at scaledOk
    refine ⟨validator, validatorOk, ?_⟩
    rw [addDelta_getD_self added, first, penaltyValue, scaledOk.2]

/-- Before Altair, the inactivity deltas of each validator. -/
theorem getInactivityPenaltyDeltas_getD_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    {rewards penalties : Array Gwei}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The inactivity deltas are `rewards` and `penalties`.
    (computed : getInactivityPenaltyDeltas config state = .ok { rewards, penalties }) :
    -- The deltas hold no reward, and the leak check gives `leak`.
    (∀ j, rewards.getD j 0 = 0) ∧ ∃ leak, isInInactivityLeak state = .ok leak ∧
      -- Outside a leak they hold no penalty.
      (leak = false → ∀ j, penalties.getD j 0 = 0) ∧
      -- The next facts hold in a leak.
      (leak = true → ∃ attestations attesters total delay,
        -- The attestations of the previous epoch that target its first block are `attestations`.
        getMatchingTargetAttestations state before (getPreviousEpoch state) = .ok attestations ∧
        -- Their unslashed signers are `attesters`.
        getUnslashedAttestingIndices state attestations = .ok attesters ∧
        -- The total active balance is `total`, and the finality delay is `delay`.
        getTotalActiveBalance state = .ok total ∧ getFinalityDelay state = .ok delay ∧
        -- Each position `j` of the registry has an eligibility `eligible`.
        ∀ j (inside : j < state.validators.data.size), ∃ eligible,
          -- The eligibility check of its validator for the previous epoch gives `eligible`.
          isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok eligible ∧
          -- In a leak, a validator that is not eligible pays nothing.
          (eligible = false → penalties.getD j 0 = 0) ∧
          -- An eligible validator has a base reward `base` under `total`.
          (eligible = true → ∃ base, getBaseReward state total j.toUInt64 = .ok base ∧
            -- It pays `BASE_REWARDS_PER_EPOCH` base rewards.
            (penalties.getD j 0).toNat = BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
              -- The proposer share of one base reward is taken off that amount.
              base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat +
              -- An unslashed signer of the target pays nothing more.
              (if j.toUInt64 ∈ attesters then 0 else
                -- Any other validator also pays its effective balance times the finality delay.
                state.validators.data[j].effectiveBalance.toNat * delay.toNat /
                  -- That product is divided, rounding down, by the inactivity penalty quotient.
                  (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat))) := by
  refine ⟨getInactivityPenaltyDeltas_rewards computed, ?_⟩
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [notAltair, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨leak, leakOk, computed⟩ := computed
  refine ⟨leak, leakOk, fun outside j => ?_, fun leaking => ?_⟩
  · subst outside
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨-, rfl⟩ := computed
    exact replicate_getD_zero _ _
  subst leaking
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at computed
  obtain ⟨attestations, attestationsOk, attesters, attestersOk, total, totalOk, delay, delayOk,
    eligible, eligibleOk, penalties, folded, -, rfl⟩ := computed
  obtain ⟨distinct, decided⟩ := getEligibleValidatorIndices_ok eligibleOk
  refine ⟨attestations, attesters, total, delay, attestationsOk, attestersOk, totalOk, delayOk,
    fun j inside => ?_⟩
  obtain ⟨isEligible, eligibleJ, named⟩ := decided j inside
  have small := toNat_toUInt64_of_indexable indexable inside
  -- Only the step of the validator itself changes its entry, and it starts at zero.
  have entry := foldlM_entry (entry := fun deltas : Array Gwei => deltas.getD j 0) (j := j)
    (fun _ _ _ step other => addInactivityPenalty_getD_of_ne step (Ne.symm other))
    distinct folded
  rw [replicate_getD_zero] at entry
  refine ⟨isEligible, eligibleJ, fun no => ?_, fun yes => ?_⟩
  · exact entry.1 fun index member same =>
      Bool.false_ne_true (no ▸ named.mp ⟨index, member, same⟩)
  · obtain ⟨index, member, same⟩ := named.mpr yes
    obtain ⟨last, next, start, step, result⟩ := entry.2 index member same
    obtain rfl : index = j.toUInt64 := UInt64.toNat_inj.mp (same.trans small.symm)
    obtain ⟨base, baseOk, matched, missed⟩ := addInactivityPenalty_getD_self step
    refine ⟨base, baseOk, ?_⟩
    rw [small] at matched missed
    rw [result]
    by_cases present : j.toUInt64 ∈ attesters
    · rw [matched ((markIndices_getD_iff indexable inside attesters).mpr present), start]
      simp [present]
    · obtain ⟨validator, validatorOk, value⟩ :=
        missed (by simpa using mt (markIndices_getD_iff indexable inside attesters).mp present)
      rw [getValidator_toUInt64 indexable inside, Except.ok.injEq] at validatorOk
      subst validatorOk
      rw [value, start]
      simp [present]

/-! ## The inclusion rewards before Altair -/

/-- Adding a delta adds the amount to the entry at its index, and keeps the other entries. -/
theorem addDelta_getD {deltas result : Array Gwei} {index : ValidatorIndex} {amount : Gwei}
    (computed : addDelta deltas index amount = .ok result) (j : Nat) :
    (result.getD j 0).toNat =
      (deltas.getD j 0).toNat + if index.toNat = j then amount.toNat else 0 := by
  by_cases same : index.toNat = j
  · subst same
    simpa using addDelta_getD_self computed
  · simp [addDelta_getD_of_ne computed (Ne.symm same), same]

/-- Keeping the earliest of the same attestation twice keeps it once. -/
private theorem keepEarliest_keepEarliest (attestation : PendingAttestation preset)
    (kept : Option (PendingAttestation preset)) :
    keepEarliest attestation (keepEarliest attestation kept) = keepEarliest attestation kept := by
  cases kept with
  | none => simp [keepEarliest]
  | some kept =>
    by_cases earlier : attestation.inclusionDelay < kept.inclusionDelay
    · simp [keepEarliest, earlier]
    · simp [keepEarliest, earlier]

/-- The positions are exactly the in-range signers, with order and repetitions unchanged. -/
private theorem signerPositions_map_val (size : Nat) (signers : List ValidatorIndex) :
    (signers.filterMap (signerPosition? size)).map Fin.val =
      (signers.map UInt64.toNat).filter (· < size) := by
  induction signers with
  | nil => rfl
  | cons index rest ih =>
    by_cases inside : index.toNat < size <;> simp [signerPosition?, inside, ih]

/-- The signers of one attestation each keep the earlier of their inclusion and this one. -/
private theorem foldl_signers_getElem (attestation : PendingAttestation preset) {size i : Nat}
    (inside : i < size) (positions : List (Fin size))
    (best : Vector (Option (PendingAttestation preset)) size) :
    ((positions.foldl (init := best) fun best index =>
      best.set index.val (keepEarliest attestation best[index.val]))[i]'inside) =
      if i ∈ positions.map Fin.val then keepEarliest attestation best[i] else best[i] := by
  induction positions generalizing best with
  | nil => simp
  | cons index positions ih =>
    rw [List.foldl_cons, ih, Vector.getElem_set, List.map_cons]
    simp only [List.mem_cons]
    -- For a repeated signer, keeping this vote twice gives the same entry as once.
    by_cases same : index.val = i
    · subst same
      simp only [↓reduceIte, true_or, keepEarliest_keepEarliest]
      split <;> rfl
    · simp [same, Ne.symm same]

/-- Keeping the earliest over a list of attestations of a given length, from none. -/
private theorem foldl_keepEarliest_of_length (count : Nat) :
    -- The list holds `count` attestations.
    ∀ attestations : List (PendingAttestation preset), attestations.length = count →
      -- It keeps none exactly when the list is empty.
      (attestations.foldl (fun kept attestation => keepEarliest attestation kept) none = none ↔
        attestations = []) ∧
      -- Otherwise it keeps an attestation `earliest`, at a position `k` of the list.
      ∀ earliest, attestations.foldl (fun kept attestation => keepEarliest attestation kept) none =
          some earliest →
        ∃ k, ∃ inside : k < attestations.length, attestations[k] = earliest ∧
          -- Its inclusion delay is the least of the list.
          (∀ other ∈ attestations, earliest.inclusionDelay ≤ other.inclusionDelay) ∧
          -- Every attestation before it has a larger delay.
          ∀ k' (before : k' < k), earliest.inclusionDelay < attestations[k'].inclusionDelay := by
  -- The fold reads the attestations from the left, so take off the last one.
  induction count with
  | zero =>
    intro attestations counted
    obtain rfl := List.eq_nil_of_length_eq_zero counted
    simp
  | succ count ih =>
    intro attestations counted
    obtain rfl | ⟨attestations, last, rfl⟩ := List.eq_nil_or_concat attestations
    · cases counted
    rw [List.concat_eq_append, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at counted
    have ih := ih attestations counted
    rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun earliest kept => ?_⟩
    · cases attestations.foldl (fun kept attestation => keepEarliest attestation kept) none with
      | none => simp [keepEarliest]
      | some first =>
        simp only [keepEarliest]
        split <;> simp
    cases found : attestations.foldl (fun kept attestation => keepEarliest attestation kept)
      none with
    | none =>
      rw [found] at kept
      obtain rfl := ih.1.mp found
      simp only [keepEarliest, Option.some.injEq] at kept
      subst kept
      exact ⟨0, by simp, rfl, by simp, fun _ before => absurd before (Nat.not_lt_zero _)⟩
    | some first =>
      obtain ⟨k, inside, named, least, strictly⟩ := ih.2 first found
      rw [found] at kept
      simp only [keepEarliest] at kept
      split at kept
      · rename_i earlier
        simp only [Option.some.injEq] at kept
        subst kept
        refine ⟨attestations.length, by simp, by simp, fun other member => ?_,
          fun k' before => ?_⟩
        · rcases List.mem_append.mp member with member | member
          · exact Nat.le_of_lt (Nat.lt_of_lt_of_le earlier (least other member))
          · simp only [List.mem_singleton] at member
            subst member
            exact Nat.le_refl _
        · rw [List.getElem_append_left before]
          exact Nat.lt_of_lt_of_le earlier (least _ (List.getElem_mem _))
      · rename_i later
        simp only [Option.some.injEq] at kept
        subst kept
        refine ⟨k, (by simp; omega), (by rw [List.getElem_append_left inside]; exact named),
          fun other member => ?_, fun k' before => ?_⟩
        · rcases List.mem_append.mp member with member | member
          · exact least other member
          · simp only [List.mem_singleton] at member
            subst member
            exact Nat.le_of_not_lt later
        · rw [List.getElem_append_left (by omega)]
          exact strictly k' before

/-- Keeping the earliest over a list of attestations, from none, keeps the first earliest one. -/
theorem foldl_keepEarliest (attestations : List (PendingAttestation preset)) :
    -- It keeps none exactly when the list is empty.
    (attestations.foldl (fun kept attestation => keepEarliest attestation kept) none = none ↔
      attestations = []) ∧
    -- Otherwise it keeps an attestation `earliest`, at a position `k` of the list.
    ∀ earliest, attestations.foldl (fun kept attestation => keepEarliest attestation kept) none =
        some earliest →
      ∃ k, ∃ inside : k < attestations.length, attestations[k] = earliest ∧
        -- Its inclusion delay is the least of the list.
        (∀ other ∈ attestations, earliest.inclusionDelay ≤ other.inclusionDelay) ∧
        -- Every attestation before it has a larger delay.
        ∀ k' (before : k' < k), earliest.inclusionDelay < attestations[k'].inclusionDelay :=
  foldl_keepEarliest_of_length _ attestations rfl

/-- The attestations of some signed pairs that list a validator as a signer, in their order. -/
def attestationsListing (signed : List (PendingAttestation preset × List ValidatorIndex))
    (i : Nat) : List (PendingAttestation preset) :=
  (signed.filter fun pair => pair.2.any fun signer => signer.toNat == i).map Prod.fst

/-- At each registry position the table keeps the earliest of the votes that list it, in order. -/
theorem earliestInclusions_eq (size : Nat)
    (signed : Array (PendingAttestation preset × List ValidatorIndex)) :
    earliestInclusions size signed = Array.ofFn fun i : Fin size =>
      (attestationsListing signed.toList i.val).foldl
        (fun kept attestation => keepEarliest attestation kept) none := by
  rw [earliestInclusions_eq_foldl]
  refine Array.ext (by simp) fun i inside _ => ?_
  rw [Vector.getElem_toArray, Array.getElem_ofFn]
  rw [Vector.size_toArray] at inside
  -- At this position the pass sees just the votes signed by this validator, in order.
  have entry (pairs : List (PendingAttestation preset × List ValidatorIndex))
      (best : Vector (Option (PendingAttestation preset)) size) :
      ((pairs.foldl (init := best) fun best (attestation, signers) =>
          (signers.filterMap (signerPosition? size)).foldl (init := best) fun best j =>
            best.set j.val (keepEarliest attestation best[j.val]))[i]'inside) =
        (attestationsListing pairs i).foldl
          (fun kept attestation => keepEarliest attestation kept) best[i] := by
    induction pairs generalizing best with
    | nil => simp [attestationsListing]
    | cons pair pairs ih =>
      obtain ⟨attestation, signers⟩ := pair
      rw [List.foldl_cons, ih, foldl_signers_getElem, signerPositions_map_val]
      simp only [List.mem_filter, List.mem_map, inside, decide_true, and_true,
        attestationsListing, List.filter_cons, List.any_eq_true, beq_iff_eq]
      split <;> rfl
  rw [entry, Vector.getElem_replicate]

/-- The earliest inclusion of a validator, among the signed attestations, in their order. -/
theorem earliestInclusions_getD {size : Nat}
    -- The attestations, each with its signers, and a position.
    {signed : Array (PendingAttestation preset × List ValidatorIndex)} {i : Nat}
    -- The position is below `size`.
    (inside : i < size) :
    -- It has no earliest inclusion exactly when no attestation lists it as a signer.
    ((earliestInclusions size signed).getD i none = none ↔
      ∀ pair ∈ signed.toList, ∀ signer ∈ pair.2, signer.toNat ≠ i) ∧
    -- Otherwise its earliest inclusion is at a position `k` of the attestations that list it.
    ∀ earliest, (earliestInclusions size signed).getD i none = some earliest →
      ∃ k, ∃ listed : k < (attestationsListing signed.toList i).length,
        (attestationsListing signed.toList i)[k] = earliest ∧
        -- Its inclusion delay is the least of those attestations.
        (∀ other ∈ attestationsListing signed.toList i,
          earliest.inclusionDelay ≤ other.inclusionDelay) ∧
        -- Every one of them before it has a larger delay.
        ∀ k' (before : k' < k), earliest.inclusionDelay <
          (attestationsListing signed.toList i)[k'].inclusionDelay := by
  rw [earliestInclusions_eq, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left inside, Option.getD_some]
  obtain ⟨empty, chosen⟩ := foldl_keepEarliest
    (attestationsListing signed.toList i)
  refine ⟨empty.trans ?_, chosen⟩
  simp only [attestationsListing, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.any_eq_true,
    beq_iff_eq, not_exists, not_and]

/-- The attester part of an inclusion reward succeeds exactly when both divisors are not zero.

It is then the base reward less the proposer share, divided by the delay. -/
theorem inclusionAttesterReward_ok_iff {base reward : Gwei} {inclusionDelay : Slot} :
    inclusionAttesterReward preset base inclusionDelay = .ok reward ↔
      preset.PROPOSER_REWARD_QUOTIENT ≠ 0 ∧ inclusionDelay ≠ 0 ∧
        reward.toNat = (base.toNat - base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
          inclusionDelay.toNat := by
  simp only [inclusionAttesterReward, liftAccessor_ok, liftArith, mapError_ok_iff, bind_ok_iff,
    proposerReward_ok_iff, subChecked_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨most, ⟨share, ⟨quotient, shareValue⟩, -, mostValue⟩, _, nonzero, rfl⟩
    exact ⟨quotient, nonzero, by rw [UInt64.toNat_div, mostValue, shareValue]⟩
  · rintro ⟨quotient, nonzero, value⟩
    have le : base / preset.PROPOSER_REWARD_QUOTIENT ≤ base := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_div]
      exact Nat.div_le_self _ _
    refine ⟨base - base / preset.PROPOSER_REWARD_QUOTIENT, ⟨_, ⟨quotient, UInt64.toNat_div _ _⟩,
      UInt64.le_iff_toNat_le.mp le, UInt64.toNat_sub_of_le _ _ le⟩, (), nonzero,
      UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_div, value]

/-- The attester part of an inclusion reward divides by zero exactly on a zero proposer quotient.

A zero delay has an error of its own. -/
theorem inclusionAttesterReward_eq_divisionByZero_iff {base : Gwei} {inclusionDelay : Slot} :
    inclusionAttesterReward preset base inclusionDelay =
        .error (.accessor (.arith .divisionByZero)) ↔ preset.PROPOSER_REWARD_QUOTIENT = 0 := by
  by_cases quotient : preset.PROPOSER_REWARD_QUOTIENT = 0
  · simp [inclusionAttesterReward, proposerReward, divChecked, quotient, liftAccessor, liftArith,
      Except.mapError, bind, Except.bind]
  · by_cases delay : inclusionDelay = 0
    · -- The share is at most the base reward, so only the check of the delay fails.
      have le : base / preset.PROPOSER_REWARD_QUOTIENT ≤ base := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_div]
        exact Nat.div_le_self _ _
      simp [inclusionAttesterReward, proposerReward, divChecked, quotient, subChecked, le, delay,
        ensure, liftAccessor, liftArith, Except.mapError, bind, Except.bind]
    · simp only [quotient, iff_false]
      obtain ⟨reward, named⟩ := Uint64.exists_toNat_eq (n := (base.toNat - base.toNat /
        preset.PROPOSER_REWARD_QUOTIENT.toNat) / inclusionDelay.toNat)
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) base.toNat_lt)
      rw [inclusionAttesterReward_ok_iff.mpr ⟨quotient, delay, named⟩]
      simp

/-- One step of the inclusion rewards, for one attester. -/
theorem addInclusionReward_getD {total : Gwei}
    {earliest : Array (Option (PendingAttestation preset))} {rewards next : Array Gwei}
    {index : ValidatorIndex}
    -- The step for the attester `index` takes the rewards `rewards` to `next`.
    (computed : addInclusionReward state total earliest rewards index = .ok next) :
    -- The entry of the attester in `earliest` is an inclusion `attestation`.
    ∃ attestation base, earliest.getD index.toNat none = some attestation ∧
      -- The attester has a base reward `base`, and the inclusion delay is not zero.
      getBaseReward state total index = .ok base ∧ attestation.inclusionDelay ≠ 0 ∧
      -- Each entry grows, without overflow or underflow, by the amounts on the lines below.
      ∀ j, (next.getD j 0).toNat = (rewards.getD j 0).toNat +
        -- The proposer of that inclusion earns the proposer share of the base reward.
        ((if attestation.proposerIndex.toNat = j then
            base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0) +
          -- The attester earns the rest of its base reward over the inclusion delay, rounding down.
          if index.toNat = j then
            (base.toNat - base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
              attestation.inclusionDelay.toNat else 0) := by
  unfold addInclusionReward at computed
  split at computed
  · rename_i attestation found
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, proposerReward_ok_iff]
      at computed
    obtain ⟨base, baseOk, share, ⟨-, shareValue⟩, raised, raisedOk, rest, restOk, added⟩ := computed
    obtain ⟨-, nonzero, restValue⟩ := inclusionAttesterReward_ok_iff.mp restOk
    refine ⟨attestation, base, by rw [Array.getD_eq_getD_getElem?, found]; rfl, baseOk,
      nonzero, fun j => ?_⟩
    rw [addDelta_getD added, addDelta_getD raisedOk, shareValue, restValue, Nat.add_assoc]
  · cases computed

/-- A fold of inclusion rewards over some attesters adds the share of each one to each entry. -/
theorem foldlM_addInclusionReward_getD {total : Gwei}
    -- The earliest inclusion at each position.
    {earliest : Array (Option (PendingAttestation preset))} :
    -- For attesters, the fold takes the rewards `start` to `result`.
    ∀ {attesters : List ValidatorIndex} {start result : Array Gwei},
      attesters.foldlM (addInclusionReward state total earliest) start = .ok result →
      -- The shares name the attesters in order, each with an inclusion and a base reward.
      ∃ shares : List (ValidatorIndex × PendingAttestation preset × Gwei),
        shares.map (·.1) = attesters ∧
        -- The inclusion is its earliest, with a nonzero delay, and the base reward is its own.
        (∀ share ∈ shares, earliest.getD share.1.toNat none = some share.2.1 ∧
          getBaseReward state total share.1 = .ok share.2.2 ∧ share.2.1.inclusionDelay ≠ 0) ∧
        -- Each entry gains, over the shares, the sum of two parts.
        ∀ j, (result.getD j 0).toNat = (start.getD j 0).toNat + (shares.map fun share =>
          -- The proposer part, base / quotient, when the entry proposed the inclusion.
          (if share.2.1.proposerIndex.toNat = j then
            share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0) +
          -- The rest of the base reward over the delay, when the entry is the attester.
          if share.1.toNat = j then
            (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
              share.2.1.inclusionDelay.toNat else 0).sum
  | [], start, result, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], rfl, fun _ absent => absurd absent List.not_mem_nil, fun _ => by simp⟩
  | index :: rest, start, result, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, folded⟩ := computed
    obtain ⟨attestation, base, found, baseOk, nonzero, added⟩ := addInclusionReward_getD stepped
    obtain ⟨shares, named, facts, sums⟩ := foldlM_addInclusionReward_getD folded
    refine ⟨(index, attestation, base) :: shares, by simp [named], fun share member => ?_,
      fun j => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨found, baseOk, nonzero⟩
      · exact facts share member
    · rw [sums j, added j, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The inclusion rewards before Altair, at each entry. -/
theorem getInclusionDelayDeltas_getD
    -- The fork is before Altair.
    (before : fork < .altair)
    {rewards penalties : Array Gwei}
    -- The inclusion delay deltas are `rewards` and `penalties`.
    (computed : getInclusionDelayDeltas state before = .ok { rewards, penalties }) :
    -- They hold no penalty.
    (∀ j, penalties.getD j 0 = 0) ∧
    -- The attestations, their signers, the unslashed signers and the total are read.
    ∃ attestations signers attesters total,
      -- The pending attestations of the previous epoch with a matching source are `attestations`.
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations ∧
      -- The signers of each of them are listed in `signers`.
      attestations.toList.mapM (getPendingAttestingIndices state) = .ok signers ∧
      -- The unslashed validators among those signers are `attesters`.
      unslashedAmong state signers = .ok attesters ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- Each attester has a share, with an inclusion and a base reward.
      ∃ shares : List (ValidatorIndex × PendingAttestation preset × Gwei),
        -- The shares list the attesters, in order.
        shares.map (·.1) = attesters ∧
        -- Each share holds the earliest inclusion of its signer.
        (∀ share ∈ shares, (earliestInclusions state.validators.data.size
            (attestations.zip signers.toArray)).getD share.1.toNat none = some share.2.1 ∧
          -- It holds the base reward of the signer, and its inclusion delay is not zero.
          getBaseReward state total share.1 = .ok share.2.2 ∧ share.2.1.inclusionDelay ≠ 0) ∧
        -- A reward entry sums, over the shares, the amounts for the validator of that entry.
        ∀ j, (rewards.getD j 0).toNat = (shares.map fun share =>
          -- A proposer earns a proposer share of each signer whose earliest inclusion it proposed.
          (if share.2.1.proposerIndex.toNat = j then
            share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0) +
          -- The signer earns the rest of its base reward over the inclusion delay, rounding down.
          if share.1.toNat = j then
            (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
              share.2.1.inclusionDelay.toNat else 0).sum := by
  simp only [getInclusionDelayDeltas, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨attestations, attestationsOk, signers, signersOk, attesters, attestersOk, total,
    totalOk, rewards, folded, rfl, rfl⟩ := computed
  have zero := replicate_getD_zero state.validators.data.size
  obtain ⟨shares, named, facts, sums⟩ := foldlM_addInclusionReward_getD folded
  refine ⟨zero, attestations, signers, attesters, total, attestationsOk, signersOk, attestersOk,
    totalOk, shares, named, facts, fun j => ?_⟩
  rw [sums j, zero j]
  simp

/-! ## The attestation deltas before Altair -/

/-- Adding a delta keeps the number of entries. -/
theorem addDelta_size {deltas result : Array Gwei} {index : ValidatorIndex} {amount : Gwei}
    (computed : addDelta deltas index amount = .ok result) : result.size = deltas.size := by
  unfold addDelta at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    simp
  · cases computed

/-- The deltas for one kind of vote have one reward and one penalty for each validator. -/
theorem getAttestationComponentDeltas_size {attestations : Array (PendingAttestation preset)}
    {rewards penalties : Array Gwei}
    (computed : getAttestationComponentDeltas state attestations = .ok { rewards, penalties }) :
    rewards.size = state.validators.data.size ∧ penalties.size = state.validators.data.size := by
  simp only [getAttestationComponentDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, folded⟩ := computed
  refine foldlM_ok_invariant (fun deltas : RewardsAndPenalties =>
      deltas.rewards.size = state.validators.data.size ∧
        deltas.penalties.size = state.validators.data.size)
    (fun ⟨rewards, penalties⟩ index next sizes step => ?_) (by simp) folded
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, _, _, _, _, rewardsOk, _, penaltiesOk, rfl⟩ := step
  exact ⟨(addDelta_size rewardsOk).trans sizes.1, (addDelta_size penaltiesOk).trans sizes.2⟩

/-- The deltas of each participation flag cover the registry. -/
theorem getFlagIndexDeltas_size {altair : .altair ≤ fork}
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {deltas : RewardsAndPenalties}
    (computed : getFlagIndexDeltas state altair flag = .ok deltas) :
    deltas.rewards.size = state.validators.data.size ∧
      deltas.penalties.size = state.validators.data.size := by
  obtain ⟨_, _, _, _, -, -, -, -, -, folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  refine foldlM_ok_invariant (fun deltas : RewardsAndPenalties =>
      deltas.rewards.size = state.validators.data.size ∧
        deltas.penalties.size = state.validators.data.size)
    (fun ⟨rewards, penalties⟩ _ _ sizes step => ?_) (by simp) folded
  simp only [addFlagDelta, bind_ok_iff] at step
  obtain ⟨_, _, step⟩ := step
  split at step
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    split at step
    · cases step
      exact sizes
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, _, _, _, _, _, _, added, rfl⟩ := step
      exact ⟨(addDelta_size added).trans sizes.1, sizes.2⟩
  · split at step
    · cases step
      exact sizes
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨_, _, _, added, rfl⟩ := step
      exact ⟨sizes.1, (addDelta_size added).trans sizes.2⟩

/-- The inactivity deltas cover the registry at every fork. -/
theorem getInactivityPenaltyDeltas_size {config : Config} {deltas : RewardsAndPenalties}
    (computed : getInactivityPenaltyDeltas config state = .ok deltas) :
    deltas.rewards.size = state.validators.data.size ∧
      deltas.penalties.size = state.validators.data.size := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, folded, rfl⟩ := computed
    refine ⟨by simp, foldlM_ok_invariant (fun a : Array Gwei => a.size = state.validators.data.size)
      (fun _ _ _ size step => ?_) (by simp) folded⟩
    unfold addInactivityScorePenalty at step
    split at step
    · cases step
      exact size
    · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      split at step
      · simp only [bind_ok_iff] at step
        obtain ⟨_, _, _, _, _, _, added⟩ := step
        exact (addDelta_size added).trans size
      · cases step
  · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, folded, rfl⟩ := computed
      refine ⟨by simp, foldlM_ok_invariant
        (fun a : Array Gwei => a.size = state.validators.data.size)
        (fun _ _ _ size step => ?_) (by simp) folded⟩
      simp only [addInactivityPenalty, bind_ok_iff] at step
      obtain ⟨_, _, _, _, _, _, _, paid, step⟩ := step
      split at step
      · cases step
        exact (addDelta_size paid).trans size
      · simp only [bind_ok_iff] at step
        obtain ⟨_, _, _, _, added⟩ := step
        exact (addDelta_size added).trans ((addDelta_size paid).trans size)
    · cases computed
      simp

/-- Inclusion rewards and their zero penalties cover the registry. -/
theorem getInclusionDelayDeltas_size {before : fork < .altair} {deltas : RewardsAndPenalties}
    (computed : getInclusionDelayDeltas state before = .ok deltas) :
    deltas.rewards.size = state.validators.data.size ∧
      deltas.penalties.size = state.validators.data.size := by
  simp only [getInclusionDelayDeltas, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, folded, rfl⟩ := computed
  refine ⟨foldlM_ok_invariant (fun a : Array Gwei => a.size = state.validators.data.size)
    (fun _ _ _ size step => ?_) (by simp) folded, by simp⟩
  unfold addInclusionReward at step
  split at step
  · simp only [bind_ok_iff] at step
    obtain ⟨_, _, _, _, _, paid, _, _, added⟩ := step
    exact (addDelta_size added).trans ((addDelta_size paid).trans size)
  · cases step

/-- A successful sum has one entry per position, and each list covers those positions. -/
theorem sumDeltas_size {size : Nat} {first second third fourth result : Array Gwei}
    (computed : sumDeltas size first second third fourth = .ok result) :
    result.size = size ∧ size ≤ first.size ∧ size ≤ second.size ∧ size ≤ third.size ∧
      size ≤ fourth.size := by
  obtain ⟨sizes, entries⟩ := array_mapM_ok computed
  rw [Array.size_range] at sizes
  refine ⟨sizes, ?_⟩
  -- The last position is read from each list.
  rcases Nat.eq_zero_or_pos size with empty | positive
  · simp [empty]
  have entry := entries (size - 1) (by simp; omega) (by omega)
  simp only [Array.getElem_range, liftAccessor_ok, bind_ok_iff, exists_rewardEntry (0 : Gwei)]
    at entry
  omega

/-- Below the size an entry is the sum of the four entries, without overflow, and past it zero. -/
theorem sumDeltas_getD {size : Nat} {first second third fourth result : Array Gwei}
    (computed : sumDeltas size first second third fourth = .ok result) (j : Nat) :
    (result.getD j 0).toNat = if j < size then (first.getD j 0).toNat +
      (second.getD j 0).toNat + (third.getD j 0).toNat + (fourth.getD j 0).toNat else 0 := by
  obtain ⟨sizes, entries⟩ := array_mapM_ok computed
  rw [Array.size_range] at sizes
  by_cases inside : j < size
  · simp only [inside, ↓reduceIte]
    have entry := entries j (by simpa using inside) (sizes ▸ inside)
    simp only [Array.getElem_range, liftAccessor_ok, liftArith, mapError_ok_iff,
      bind_ok_iff, exists_rewardEntry (0 : Gwei)] at entry
    obtain ⟨_, _, _, _, pair, pairOk, triple, tripleOk, totalOk⟩ := entry
    rw [addChecked_ok_iff] at pairOk tripleOk totalOk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizes ▸ inside),
      Option.getD_some, totalOk.2, tripleOk.2, pairOk.2]
  · simp [Array.getD_eq_getD_getElem?, sizes, inside]

/-- Before Altair, the attestation deltas of each validator are the sums of their parts. -/
theorem getAttestationDeltas_getD {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The rewards and the penalties.
    {rewards penalties : Array Gwei}
    -- The attestation deltas are `rewards` and `penalties`.
    (computed : getAttestationDeltas config state before = .ok { rewards, penalties }) :
    -- The deltas of the source, target and head votes, of the inclusion and of inactivity.
    ∃ source target head inclusion inactivity,
      -- The source deltas are `source`.
      getSourceDeltas state before = .ok source ∧
      -- The target deltas are `target`.
      getTargetDeltas state before = .ok target ∧
      -- The head deltas are `head`.
      getHeadDeltas state before = .ok head ∧
      -- The inclusion delay deltas are `inclusion`.
      getInclusionDelayDeltas state before = .ok inclusion ∧
      -- The inactivity penalty deltas are `inactivity`.
      getInactivityPenaltyDeltas config state = .ok inactivity ∧
      -- The two sums below hold, without overflow, at each position of the registry.
      ∀ j, j < state.validators.data.size →
        -- The reward sums those of the source, target and head votes, and of the inclusion.
        (rewards.getD j 0).toNat = (source.rewards.getD j 0).toNat +
          (target.rewards.getD j 0).toNat + (head.rewards.getD j 0).toNat +
          (inclusion.rewards.getD j 0).toNat ∧
        -- The penalty sums those of the source, target and head votes, and of inactivity.
        (penalties.getD j 0).toNat = (source.penalties.getD j 0).toNat +
          (target.penalties.getD j 0).toNat + (head.penalties.getD j 0).toNat +
          (inactivity.penalties.getD j 0).toNat := by
  simp only [getAttestationDeltas, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, sourceOk, ⟨targetRewards, targetPenalties⟩, targetOk,
    ⟨headRewards, headPenalties⟩, headOk, ⟨inclusionRewards, inclusionPenalties⟩, inclusionOk,
    ⟨inactivityRewards, inactivityPenalties⟩, inactivityOk, summedRewards, rewardsOk,
    summedPenalties, penaltiesOk, computed⟩ := computed
  simp only [RewardsAndPenalties.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  refine ⟨_, _, _, _, _, sourceOk, targetOk, headOk, inclusionOk, inactivityOk,
    fun j inside => ⟨?_, ?_⟩⟩
  · rw [sumDeltas_getD rewardsOk j]
    simp only [inside, ↓reduceIte]
  · rw [sumDeltas_getD penaltiesOk j]
    simp only [inside, ↓reduceIte]

section

variable {config : Config}

/-- A successful base reward per increment is the scaled factor over the integer square root. -/
theorem toNat_getBaseRewardPerIncrement {total perIncrement : Gwei}
    (computed : getBaseRewardPerIncrement preset total = .ok perIncrement) :
    perIncrement.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / total.toNat.sqrt := by
  simp only [getBaseRewardPerIncrement, liftArith, mapError_ok_iff, bind_ok_iff] at computed
  obtain ⟨scaled, scaledOk, rootOk⟩ := computed
  rw [mulChecked_ok_iff] at scaledOk
  rw [divChecked_ok_iff] at rootOk
  rw [rootOk.2, scaledOk.2, toNat_integerSquareroot]

/-- The base reward of a validator, from Altair, is its whole increments times the scaled factor.

The factor times the increment is divided by the integer square root of the total. -/
theorem toNat_getBaseReward_le (altair : .altair ≤ fork) {base : Gwei}
    {index : ValidatorIndex} (computed : getBaseReward state total index = .ok base)
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator) :
    base.toNat ≤ validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        total.toNat.sqrt) := by
  obtain ⟨validator', _, found', perOk, value⟩ := getBaseReward_eq_mul_of_altair altair computed
  obtain rfl : validator' = validator := Option.some.inj (found'.symm.trans found)
  rw [value, toNat_getBaseRewardPerIncrement perOk]

/-- From Altair, the penalty entries of a validator in the rewards pass are zero or bounded. -/
theorem penaltyEntries_le
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The total active balance is `total`.
    (active : getTotalActiveBalance state = .ok total)
    {source target head inactivity : RewardsAndPenalties}
    -- The deltas of the source flag are `source`.
    (sourceOk : getFlagIndexDeltas state altair ⟨0, by decide⟩ = .ok source)
    -- The deltas of the target flag are `target`.
    (targetOk : getFlagIndexDeltas state altair ⟨1, by decide⟩ = .ok target)
    -- The deltas of the head flag are `head`.
    (headOk : getFlagIndexDeltas state altair ⟨2, by decide⟩ = .ok head)
    -- The inactivity deltas, in a leak or outside one, are `inactivity`.
    (inactivityOk : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The position `j` is in the registry.
    {j : Nat} (inside : j < state.validators.data.size) :
    -- Either the four penalty entries at `j` are all zero.
    (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
        (head.penalties.getD j 0).toNat +
        (inactivity.penalties.getD j 0).toNat = 0 ∨
      -- Or the validator at `j` is eligible.
      ∃ base, isEligibleValidator (getPreviousEpoch state) state.validators.data[j] = .ok true ∧
        -- It then has a base reward `base` under `total`.
        getBaseReward state total j.toUInt64 = .ok base ∧
        -- The four penalty entries at `j` then sum to at most a bound of two terms.
        (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
            (head.penalties.getD j 0).toNat +
            (inactivity.penalties.getD j 0).toNat ≤
          -- The first term is the base reward times the source and target weights together.
          base.toNat * (TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat) /
              -- It rounds down once, which can only raise the bound over two separate quotients.
              WEIGHT_DENOMINATOR.toNat +
            -- The second is the inactivity penalty of its score, a missing score counting as zero.
            state.validators.data[j].effectiveBalance.toNat *
              (((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0) /
              (config.INACTIVITY_SCORE_BIAS.toNat *
                (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  obtain ⟨sourceRewards, sourcePenalties⟩ := source
  obtain ⟨targetRewards, targetPenalties⟩ := target
  obtain ⟨headRewards, headPenalties⟩ := head
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivity
  dsimp only
  obtain ⟨sourced, _, total', -, -, totalOk, sourceFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) sourceOk
  obtain ⟨targeted, _, total'', -, -, totalOk', targetFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) targetOk
  obtain ⟨headed, _, total''', -, -, totalOk'', headFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) headOk
  obtain rfl : total' = total := Except.ok.inj (totalOk.symm.trans active)
  obtain rfl : total'' = total' := Except.ok.inj (totalOk'.symm.trans active)
  obtain rfl : total''' = total'' := Except.ok.inj (totalOk''.symm.trans active)
  obtain ⟨matching, matchingOk, inactivityFacts⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair (by exact indexable) inactivityOk
  obtain ⟨eligible, eligibleOk, sourceNo, sourceYes⟩ := sourceFacts j inside
  obtain ⟨eligible₂, eligibleOk₂, targetNo, targetYes⟩ := targetFacts j inside
  obtain ⟨eligible₃, eligibleOk₃, headNo, headYes⟩ := headFacts j inside
  obtain ⟨eligible₄, eligibleOk₄, -, inactivityExempt, inactivityPaid⟩ :=
    inactivityFacts j inside
  obtain rfl : eligible = eligible₂ := Except.ok.inj (eligibleOk.symm.trans eligibleOk₂)
  obtain rfl : eligible = eligible₃ := Except.ok.inj (eligibleOk.symm.trans eligibleOk₃)
  obtain rfl : eligible = eligible₄ := Except.ok.inj (eligibleOk.symm.trans eligibleOk₄)
  cases eligible with
  | false =>
    -- A validator that is not eligible pays nothing.
    left
    rw [(sourceNo rfl).2, (targetNo rfl).2, (headNo rfl).2, inactivityExempt (.inl rfl)]
    rfl
  | true =>
    right
    obtain ⟨base, baseOk, sourceIn, sourceOut⟩ := sourceYes rfl
    obtain ⟨base₂, baseOk₂, targetIn, targetOut⟩ := targetYes rfl
    obtain ⟨base₃, baseOk₃, headIn, headOut⟩ := headYes rfl
    obtain rfl : base = base₂ := Except.ok.inj (baseOk.symm.trans baseOk₂)
    obtain rfl : base = base₃ := Except.ok.inj (baseOk.symm.trans baseOk₃)
    -- A missed source or target costs its weight, and a missed head costs nothing.
    have sourceLe : (sourcePenalties.getD j 0).toNat ≤
        base.toNat * TIMELY_SOURCE_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ sourced
      · obtain ⟨_, _, _, penalty⟩ := sourceIn mem
        rw [penalty]
        exact Nat.zero_le _
      · exact Nat.le_of_eq (by rw [(sourceOut mem).2]; rfl)
    have targetLe : (targetPenalties.getD j 0).toNat ≤
        base.toNat * TIMELY_TARGET_WEIGHT.toNat / WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ targeted
      · obtain ⟨_, _, _, penalty⟩ := targetIn mem
        rw [penalty]
        exact Nat.zero_le _
      · exact Nat.le_of_eq (by rw [(targetOut mem).2]; rfl)
    have headZero : (headPenalties.getD j 0).toNat = 0 := by
      by_cases mem : j.toUInt64 ∈ headed
      · obtain ⟨_, _, _, penalty⟩ := headIn mem
        rw [penalty]
        rfl
      · rw [(headOut mem).2]
        rfl
    -- A missed target also costs the inactivity penalty of the score.
    have inactivityLe : (inactivityPenalties.getD j 0).toNat ≤
        state.validators.data[j].effectiveBalance.toNat *
          (((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0) /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
      by_cases mem : j.toUInt64 ∈ matching
      · rw [inactivityExempt (.inr mem)]
        exact Nat.zero_le _
      · obtain ⟨score, found, penalty⟩ := inactivityPaid rfl mem
        rw [penalty, found]
        exact Nat.le_refl _
    refine ⟨base, by exact eligibleOk, by exact baseOk, ?_⟩
    have split := Nat.div_add_div_le_add_div (x := base.toNat * TIMELY_SOURCE_WEIGHT.toNat)
      (y := base.toNat * TIMELY_TARGET_WEIGHT.toNat) (z := WEIGHT_DENOMINATOR.toNat)
    rw [← Nat.mul_add] at split
    omega

end

end EthLib.Consensus
