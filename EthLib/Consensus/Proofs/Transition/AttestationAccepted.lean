module

public import EthLib.Consensus.Proofs.Transition.TargetFlags
import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Consensus.Proofs.Transition.BlockRewards

/-!
# Proofs: an attestation that meets its checks is accepted, and flags its attesters

From Altair, an attestation in a block passes checks, then sets flags and pays the proposer.

The checks are these:

- Its target is the epoch of its slot, and the current or the previous epoch of the state.
- It comes at least the least inclusion delay of its fork after its slot.
- Before Deneb it comes within one epoch of its slot.
- Its bits fit its committees.
- Its source is the current justified checkpoint when its target is the current epoch.
- Otherwise its source is the previous justified checkpoint.
- Before PQ its indexed form passes the signature check.

The rest of the step reads the state and adds rewards with checked arithmetic.

Under a budget on the balances with room for the rewards, none of it fails.

Each attester then holds the timely target flag, when the target root is the root of its epoch.

That is the root that the state holds for the first slot of the target epoch.

This is the step of plausible liveness that makes honest votes count.

[Casper FFG] states that property as its Theorem 2.

From Gloas the step also reads the payload vote, with index 0 for a vote at its own slot.

It then weighs the pending payment of the builder of that slot by the new attesters.

Each payment needs room for the effective balances of the validators that may still weigh it.

An attestation keeps that room, since a validator is a new attester of an epoch at most once.

[Casper FFG]: https://arxiv.org/abs/1710.09437v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset fork}

/-- One flag of one attester succeeds when its base reward is read and the sum fits.

The numerator then grows by at most the base reward times the weight of the flag. -/
private theorem addFlagReward_exists_ok {total base : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} (based : getBaseReward state total index = .ok base)
    (flags : ParticipationFlags) (numerator : Gwei) (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    (fits : numerator.toNat + base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat < 2 ^ 64) :
    ∃ flags' numerator', addFlagReward state total earned index (flags, numerator) flag =
        .ok (flags', numerator') ∧
      numerator'.toNat ≤ numerator.toNat + base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat := by
  have weighted : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat < 2 ^ 64 := by omega
  have product : (base * PARTICIPATION_FLAG_WEIGHTS[flag]).toNat =
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt weighted]
  unfold addFlagReward
  dsimp only
  split
  · -- A newly set flag adds the weighted base reward, which fits by assumption.
    refine ⟨addFlag flags flag.val.toUInt64, numerator + base * PARTICIPATION_FLAG_WEIGHTS[flag],
      ?_, ?_⟩
    · simp only [based, liftAccessor, liftArith, mulChecked_of_lt weighted,
        addChecked_of_lt (product ▸ fits), Except.mapError, bind, Except.bind, pure, Except.pure]
    · rw [toNat_add_of_lt (product ▸ fits), product]
  · exact ⟨flags, numerator, rfl, by omega⟩

/-- The flags of one attester, set in turn, succeed when its base reward is read and the sum fits.

The numerator then grows by at most the base reward times the weights of the flags. -/
private theorem foldlM_addFlagReward_exists_ok {total base : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} (based : getBaseReward state total index = .ok base) :
    ∀ (flagList : List (Fin PARTICIPATION_FLAG_WEIGHTS.length)) (flags : ParticipationFlags)
      (numerator : Gwei),
      numerator.toNat + base.toNat * (flagList.map (PARTICIPATION_FLAG_WEIGHTS[·].toNat)).sum <
        2 ^ 64 →
      ∃ flags' numerator', flagList.foldlM (addFlagReward state total earned index)
          (flags, numerator) = .ok (flags', numerator') ∧
        numerator'.toNat ≤ numerator.toNat +
          base.toNat * (flagList.map (PARTICIPATION_FLAG_WEIGHTS[·].toNat)).sum
  | [], flags, numerator, _ => ⟨flags, numerator, rfl, by simp⟩
  | flag :: rest, flags, numerator, fits => by
    rw [List.map_cons, List.sum_cons, Nat.mul_add] at fits ⊢
    obtain ⟨middleFlags, middle, stepped, grown⟩ :=
      addFlagReward_exists_ok (earned := earned) based flags numerator flag (by omega)
    obtain ⟨flags', numerator', folded, bound⟩ :=
      foldlM_addFlagReward_exists_ok based rest middleFlags middle (by omega)
    refine ⟨flags', numerator', ?_, by omega⟩
    rw [List.foldlM_cons, stepped]
    exact folded

/-- The weights of the three flags sum to 54, at most the weight denominator 64. -/
private theorem flagWeights_sum_le :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map
      (PARTICIPATION_FLAG_WEIGHTS[·].toNat)).sum ≤ 64 := by
  decide

/-- The flags of one attester of the list succeed when its base reward is read and the sum fits.

The list keeps its size, and the numerator grows by at most 64 times the base reward. -/
private theorem addAttesterFlags_exists_ok {total base : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} (based : getBaseReward state total index = .ok base)
    (participation : EpochParticipation preset fork) (numerator : Gwei)
    (inside : index.toNat < participation.data.size)
    (fits : numerator.toNat + 64 * base.toNat < 2 ^ 64) :
    ∃ updated numerator', addAttesterFlags state total earned (participation, numerator) index =
        .ok (updated, numerator') ∧ updated.data.size = participation.data.size ∧
      numerator'.toNat ≤ numerator.toNat + 64 * base.toNat := by
  have scaled := Nat.mul_le_mul_left base.toNat flagWeights_sum_le
  obtain ⟨flags, numerator', folded, bound⟩ := foldlM_addFlagReward_exists_ok (earned := earned)
    based (List.finRange PARTICIPATION_FLAG_WEIGHTS.length) participation.data[index.toNat]
    numerator (by omega)
  refine ⟨⟨participation.data.set index.toNat flags inside,
    by simpa using participation.bound⟩, numerator', ?_, by simp, by omega⟩
  simp only [addAttesterFlags, inside, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
  rw [folded]

/-- The flags of attesters of the registry, set in turn, succeed when the numerator stays small.

Each attester must be below a size, with a base reward of at most a ceiling.

The list of flags must have that size.

The numerator grows by at most 64 times the ceiling for each attester. -/
theorem foldlM_addAttesterFlags_exists_ok {total : Gwei} {earned : List UInt64}
    {size ceiling : Nat}
    (baseOk : ∀ index : ValidatorIndex, index.toNat < size →
      ∃ base, getBaseReward state total index = .ok base ∧ base.toNat ≤ ceiling) :
    ∀ (attesters : List ValidatorIndex) (participation : EpochParticipation preset fork)
      (numerator : Gwei), participation.data.size = size →
      (∀ attester ∈ attesters, attester.toNat < size) →
      numerator.toNat + attesters.length * (64 * ceiling) < 2 ^ 64 →
      ∃ updated numerator', attesters.foldlM (addAttesterFlags state total earned)
          (participation, numerator) = .ok (updated, numerator') ∧
        numerator'.toNat ≤ numerator.toNat + attesters.length * (64 * ceiling)
  | [], participation, numerator, _, _, _ => ⟨participation, numerator, rfl, by simp⟩
  | attester :: rest, participation, numerator, sized, inside, fits => by
    rw [List.length_cons, Nat.add_mul] at fits ⊢
    obtain ⟨base, based, baseLe⟩ := baseOk attester (inside attester List.mem_cons_self)
    have scaled : 64 * base.toNat ≤ 64 * ceiling := Nat.mul_le_mul_left 64 baseLe
    obtain ⟨middle, middleNumerator, stepped, middleSize, grown⟩ :=
      addAttesterFlags_exists_ok (earned := earned) based participation numerator
        (sized ▸ inside attester List.mem_cons_self) (by omega)
    obtain ⟨updated, numerator', folded, bound⟩ :=
      foldlM_addAttesterFlags_exists_ok baseOk rest middle middleNumerator
        (middleSize.trans sized) (fun other member => inside other (List.mem_cons_of_mem _ member))
        (by omega)
    refine ⟨updated, numerator', ?_, by omega⟩
    rw [List.foldlM_cons, stepped]
    exact folded

/-- From Altair, under a budget each validator of the registry has a base reward up to a ceiling.

The total must be at least one positive increment, and the ceiling must fit in 64 bits. -/
theorem getBaseReward_exists_le {budget scoreBound : Nat} (altair : .altair ≤ fork)
    (holds : WithinBudget budget scoreBound state)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (fits : preset.baseRewardCeiling < 2 ^ 64) {total : Gwei}
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) (index : ValidatorIndex)
    (inside : index.toNat < state.validators.data.size) :
    ∃ base, getBaseReward state total index = .ok base ∧ base.toNat ≤ preset.baseRewardCeiling := by
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le increment scaled low
  have capped := holds.capped _ (Array.getElem_mem inside)
  exact getBaseReward_le altair perOk perLe fits (Array.getElem?_eq_getElem inside)
    ((UInt64.le_iff_toNat_le.mp capped).trans
      (withdrawalMaxEffectiveBalance_le_largestEffectiveBalance preset fork _))

/-- A valid indexed attestation names only validators of the registry.

Its signature check reads the key of each of them. -/
theorem isValidIndexedAttestation_lt_size {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks state indexed = .ok true) :
    ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < state.validators.data.size := by
  intro index member
  -- The key of the index is read, so its validator is found.
  obtain ⟨validator, found⟩ := isValidIndexedAttestation_getValidator valid index member
  exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1

/-- Distinct indices below a size are at most that many. -/
theorem length_le_of_toNat_nodup {indices : List ValidatorIndex} {size : Nat}
    (distinct : (indices.map UInt64.toNat).Nodup)
    (inside : ∀ index ∈ indices, index.toNat < size) : indices.length ≤ size := by
  have sub := List.subperm_of_subset (l₂ := List.range size) distinct fun n member => by
    obtain ⟨index, chosen, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (inside index chosen)
  simpa using sub.length_le

/-- The flags of a vote with the right source are earned when two roots are read.

They are the root of its target epoch and the root of its slot.

From Gloas its payload vote must also be read.

The target flag is among them when the target root matches.

Before Deneb its inclusion delay must also be at most one epoch. -/
private theorem getAttestationParticipationFlagIndices_target {data : AttestationData}
    {inclusionDelay : UInt64} {parentSlot : Slot} {root headRoot : Root}
    (payload : ∀ gloas : .glamsterdam ≤ fork,
      ∃ matching, payloadMatches state gloas data parentSlot = .ok matching)
    (rootOk : getBlockRoot state data.target.epoch = .ok root)
    (headOk : getBlockRootAtSlot state data.slot = .ok headRoot)
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
    (timely : fork < .dencun → inclusionDelay ≤ preset.SLOTS_PER_EPOCH) :
    ∃ earned, getAttestationParticipationFlagIndices state data inclusionDelay parentSlot =
        .ok earned ∧ (data.target.root = root → TIMELY_TARGET_FLAG_INDEX ∈ earned) := by
  -- From Deneb the delay does not count, and before it is at most one epoch.
  have onTime : (decide (Fork.dencun ≤ fork) ||
      decide (inclusionDelay ≤ preset.SLOTS_PER_EPOCH)) = true := by
    by_cases dencun : Fork.dencun ≤ fork
    · simp [dencun]
    · simp [timely (Nat.lt_of_not_le dencun)]
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the payload vote is read, and it changes only the head flag.
    obtain ⟨matching, matched⟩ := payload gloas
    simp only [getAttestationParticipationFlagIndices, rootOk, headOk, gloas, ↓reduceDIte,
      matched, ← source]
    refine ⟨_, rfl, fun same => ?_⟩
    simp [same, onTime]
  · simp only [getAttestationParticipationFlagIndices, rootOk, headOk, gloas, ↓reduceDIte,
      ← source]
    refine ⟨_, rfl, fun same => ?_⟩
    simp [same, onTime]

/-- From Altair, the flags of an epoch just written are read back after a balance is set. -/
private theorem recentParticipation_putBalance_setEpochParticipation (altair : .altair ≤ fork)
    (current : Bool) (updated : EpochParticipation preset fork) (index : Nat)
    (inside : index < (setEpochParticipation state current updated).balances.data.size)
    (balance : Gwei) :
    recentParticipation ((setEpochParticipation state current updated).putBalance index inside
      balance) altair current = updated := by
  cases current <;> rfl

/-! ## The payload vote and the builder payment, from Gloas -/

/-- Whether a vote is at the block of its own slot is read, when the buffer reaches the slot before.

The vote must come after its slot, and the slot of the state plus the buffer must fit. -/
theorem isAttestationSameSlot_exists {data : AttestationData}
    (past : data.slot.toNat < state.slot.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (reach : state.slot.toNat + 1 ≤ data.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∃ same, isAttestationSameSlot state data = .ok same := by
  unfold isAttestationSameSlot
  by_cases zero : data.slot = 0
  · simp only [zero, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl⟩
  have positive : 0 < data.slot.toNat := by
    rcases Nat.eq_zero_or_pos data.slot.toNat with none | some
    · exact absurd (UInt64.toNat_inj.mp (by simpa using none)) zero
    · exact some
  have previous : (data.slot - 1).toNat = data.slot.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  obtain ⟨slotRoot, slotOk⟩ := getBlockRootAtSlot_exists (state := state) (slot := data.slot) past
    (by omega) (by omega) nonempty
  obtain ⟨previousRoot, previousOk⟩ := getBlockRootAtSlot_exists (state := state)
    (slot := data.slot - 1) (by omega) (by omega) (by omega) nonempty
  simp only [zero, ↓reduceIte, slotOk, previousOk, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Whether a vote is for the block of its own slot reads only the slot and the block roots. -/
theorem isAttestationSameSlot_congr {other : BeaconState preset fork}
    (slot : other.slot = state.slot) (roots : other.blockRoots = state.blockRoots)
    (data : AttestationData) :
    isAttestationSameSlot other data = isAttestationSameSlot state data := by
  simp only [isAttestationSameSlot, getBlockRootAtSlot_congr slot roots]

/-- From PQ, the search back for the slot of a block has a value from any slot up to the state's.

The slot of the state plus the buffer of roots must fit, and the buffer must not be empty. -/
private theorem latestBlockSlotSearch_exists {blockRoot : Root}
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∀ (count : Nat) (slot : Slot), slot.toNat = count → slot.toNat ≤ state.slot.toNat →
      ∃ found, latestBlockSlotSearch state blockRoot slot = .ok found := by
  intro count
  induction count using Nat.strong_induction_on with
  | _ count ih =>
    intro slot counted atMost
    rw [latestBlockSlotSearch]
    split
    · rename_i inside
      -- The slot before keeps a root, since it is before the slot of the state and in the buffer.
      have previous : (slot - 1).toNat = slot.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
      obtain ⟨root, rootOk⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot - 1)
        (by omega) (by omega) (by omega) nonempty
      simp only [rootOk, bind, Except.bind]
      split
      · exact ih _ (by omega) (slot - 1) rfl (by omega)
      · exact ⟨slot, rfl⟩
    · exact ⟨slot, rfl⟩

/-- From PQ, the slot of the latest block at or before the slot of a vote has a value.

The vote must come after its slot, and the buffer of roots must reach that slot. -/
private theorem getLatestBlockSlot_exists {data : AttestationData} {parentSlot : Slot}
    (past : data.slot.toNat < state.slot.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (reach : state.slot.toNat + 1 ≤ data.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∃ found, getLatestBlockSlot state data.slot parentSlot = .ok found := by
  unfold getLatestBlockSlot
  split
  · exact ⟨parentSlot, rfl⟩
  · obtain ⟨root, rootOk⟩ := getBlockRootAtSlot_exists (state := state) (slot := data.slot) past
      (by omega) (by omega) nonempty
    simp only [rootOk, bind, Except.bind]
    exact latestBlockSlotSearch_exists slotRoom nonempty _ data.slot rfl (by omega)

/-- From Gloas, the payload vote of an attestation is read, when its own slot is known.

A vote for the block of its own slot must have index 0, and the buffer of roots must not be empty.

From PQ the vote reads the slot of the latest block at or before its own.

That needs the vote after its slot, and the buffer of roots to reach that slot.
-/
theorem payloadMatches_exists (gloas : .glamsterdam ≤ fork) {data : AttestationData}
    {parentSlot : Slot} {same : Bool} (sameOk : isAttestationSameSlot state data = .ok same)
    (zero : same = true → data.index = 0)
    (nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (located : .pq ≤ fork → data.slot.toNat < state.slot.toNat ∧
      state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 ∧
      state.slot.toNat + 1 ≤ data.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∃ matching, payloadMatches state gloas data parentSlot = .ok matching := by
  have below : ∀ blockSlot : Slot, (blockSlot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat <
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat := fun blockSlot => by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ nonempty
  -- The slot of the block whose payload the vote reads has a value.
  obtain ⟨blockSlot, blockOk⟩ : ∃ blockSlot, (if .pq ≤ fork then
      getLatestBlockSlot state data.slot parentSlot else pure parentSlot) = .ok blockSlot := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨past, slotRoom, reach⟩ := located pq
      rw [ite_eq_left pq]
      exact getLatestBlockSlot_exists past slotRoom reach nonempty
    · rw [ite_eq_right pq]
      exact ⟨parentSlot, rfl⟩
  cases same
  · exact ⟨_, payloadMatches_of_not_sameSlot sameOk blockOk
      (Vector.getElem?_eq_getElem (below blockSlot))⟩
  · exact ⟨true, by rw [payloadMatches_of_sameSlot sameOk, ite_eq_left (zero rfl)]⟩

/-- The sum of the effective balances of the validators with no flag in a list of flags. -/
def unflaggedBalance (state : BeaconState preset fork)
    (participation : EpochParticipation preset fork) : Nat :=
  ((List.range state.validators.data.size).map fun position =>
    if participation.data[position]? = some 0 then
      ((state.validators.data[position]?).map (·.effectiveBalance.toNat)).getD 0
    else 0).sum

/-- From Gloas, each pending payment has room for the validators that may still weigh it.

A payment of the first half belongs to the previous epoch, and of the second half to the current.

Its weight plus the effective balances of the validators with no flag in that epoch fits. -/
def PaymentRoom (state : BeaconState preset fork) : Prop :=
  ∀ (gloas : .glamsterdam ≤ fork) (position : Nat)
    (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
    (state.builderPendingPayments gloas)[position].weight.toNat +
      unflaggedBalance state (recentParticipation state (Nat.le_trans (by decide) gloas)
        (decide (preset.SLOTS_PER_EPOCH.toNat ≤ position))) < 2 ^ 64

/-- The effective balances of the validators with no flag are at most all effective balances. -/
theorem unflaggedBalance_le (participation : EpochParticipation preset fork) :
    unflaggedBalance state participation ≤ effectiveBalanceSum state := by
  have whole : ((List.range state.validators.data.size).map fun position =>
      ((state.validators.data[position]?).map (·.effectiveBalance.toNat)).getD 0) =
      state.validators.data.toList.map (·.effectiveBalance.toNat) := by
    apply List.ext_getElem (by simp)
    intro position inside _
    simp only [List.length_map, List.length_range] at inside
    simp [inside]
  unfold unflaggedBalance effectiveBalanceSum
  rw [← whole]
  refine List.sum_le_sum fun position _ => ?_
  split <;> omega

/-- From Gloas, each payment has room when its weight plus a budget of the state fits in 64 bits.

The budget bounds the effective balances, so it bounds those of the validators with no flag. -/
theorem paymentRoom_of_weight {budget scoreBound : Nat}
    (holds : WithinBudget budget scoreBound state)
    (paid : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64) :
    PaymentRoom state := by
  intro gloas position inside
  have weighed := paid gloas (state.builderPendingPayments gloas).elements[position]
    (by simp)
  have unflagged := unflaggedBalance_le (state := state) (recentParticipation state
    (Nat.le_trans (by decide) gloas) (decide (preset.SLOTS_PER_EPOCH.toNat ≤ position)))
  have summed := holds.effectiveBalanceSum_le
  change (state.builderPendingPayments gloas).elements[position].weight.toNat + _ < _
  omega

/-- The position of the payment that an attestation weighs is in the half of its epoch.

The epoch must have a slot, and twice its slots must fit in 64 bits. -/
theorem attestationPaymentPosition_spec (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64) (current : Bool) (slot : Slot) :
    attestationPaymentPosition preset current slot < 2 * preset.SLOTS_PER_EPOCH.toNat ∧
      decide (preset.SLOTS_PER_EPOCH.toNat ≤ attestationPaymentPosition preset current slot) =
        current := by
  have below := Nat.mod_lt slot.toNat positive
  unfold attestationPaymentPosition
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero,
      UInt64.toNat_mod, Nat.zero_add, decide_eq_false_iff_not, Nat.not_le]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- One flag of one attester keeps a byte that is not zero. -/
private theorem addFlagReward_ne_zero {total : Gwei} {earned : List UInt64}
    {index : ValidatorIndex} {flags flags' : ParticipationFlags} {numerator numerator' : Gwei}
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    (computed :
      addFlagReward state total earned index (flags, numerator) flag = .ok (flags', numerator'))
    (set : flags ≠ 0) : flags' ≠ 0 := by
  unfold addFlagReward at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := computed
    exact fun zero => set (UInt8.or_eq_zero_iff.mp zero).1
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, _⟩ := computed
    exact set

/-- The flags of attesters, set in turn, keep each byte that is not zero, and the size. -/
theorem foldlM_addAttesterFlags_zero {total : Gwei} {earned : List UInt64}
    {attesters : List ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    (computed : attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
      .ok (updated, numerator')) :
    updated.data.size = participation.data.size ∧ ∀ position : Nat,
      updated.data[position]? = some 0 → participation.data[position]? = some 0 := by
  refine foldlM_ok_rel (fun (first last : EpochParticipation preset fork × Gwei) =>
      last.1.data.size = first.1.data.size ∧ ∀ position : Nat,
        last.1.data[position]? = some 0 → first.1.data[position]? = some 0)
    (fun _ => ⟨rfl, fun _ held => held⟩)
    (fun one two => ⟨two.1.trans one.1, fun position held => one.2 position (two.2 position held)⟩)
    (fun ⟨before, _⟩ index ⟨after, _⟩ step => ?_) computed
  unfold addAttesterFlags at step
  dsimp only at step
  split at step
  · rename_i inside
    simp only [bind_ok_iff] at step
    obtain ⟨⟨flags, _⟩, fold, final⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, _⟩ := final
    refine ⟨by simp, fun position zero => ?_⟩
    by_cases same : index.toNat = position
    · subst same
      simp only [Array.getElem?_set_self inside, Option.some.injEq] at zero
      rw [Array.getElem?_eq_getElem inside, Option.some.injEq]
      by_contra set
      exact foldlM_ok_invariant (fun step : ParticipationFlags × Gwei => step.1 ≠ 0)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ held ok => addFlagReward_ne_zero ok held) set fold zero
    · simpa [Array.getElem?_set, same] using zero
  · cases step

/-- A list of distinct numbers below a bound sums a function to at most its sum below the bound.
-/
private theorem sum_map_le_sum_range {indices : List Nat} {size : Nat} (f : Nat → Nat)
    (distinct : indices.Nodup) (inside : ∀ index ∈ indices, index < size) :
    (indices.map f).sum ≤ ((List.range size).map f).sum := by
  obtain ⟨others, permuted, sub⟩ := List.subperm_of_subset distinct fun index member =>
    List.mem_range.mpr (inside index member)
  rw [← (permuted.map f).sum_eq]
  exact (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- The new attesters of a list weigh at most the validators that lose their last unflagged byte.

The attesters must be distinct validators of the registry, and no byte may lose a flag. -/
theorem paymentWeight_add_unflagged_le {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (kept : ∀ position : Nat,
      updated.data[position]? = some 0 → before.data[position]? = some 0)
    (distinct : (attesters.map UInt64.toNat).Nodup)
    (inside : ∀ attester ∈ attesters, attester.toNat < state.validators.data.size) :
    (attesters.map fun index =>
        if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
        else 0).sum + unflaggedBalance state updated ≤ unflaggedBalance state before := by
  -- The new attesters among all validators, by position.
  let fresh := fun position : Nat =>
    if before.data[position]? = some 0 ∧ updated.data[position]? ≠ some 0 then
      ((state.validators.data[position]?).map (·.effectiveBalance.toNat)).getD 0
    else 0
  have listed : (attesters.map fun index => fresh index.toNat) =
      (attesters.map UInt64.toNat).map fresh := by
    rw [List.map_map]
    rfl
  have summed := sum_map_le_sum_range fresh distinct fun position member => by
    obtain ⟨attester, chosen, rfl⟩ := List.mem_map.mp member
    exact inside attester chosen
  -- A byte unflagged before is unflagged after or new, never both.
  have split : unflaggedBalance state before =
      ((List.range state.validators.data.size).map fresh).sum + unflaggedBalance state updated := by
    unfold unflaggedBalance
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun position _ => ?_
    simp only [fresh]
    by_cases zero : updated.data[position]? = some 0
    · simp [zero, kept position zero]
    · by_cases old : before.data[position]? = some 0 <;> simp [zero, old]
  change (attesters.map fun index => fresh index.toNat).sum + _ ≤ _
  rw [listed, split]
  omega

/-- The new attesters of a list, each added in turn, weigh a payment when the sum fits.

Each attester must have a byte before and after, and be a validator of the registry. -/
private theorem foldlM_addPaymentWeight_exists {before updated : EpochParticipation preset fork} :
    ∀ (attesters : List ValidatorIndex) (weight : Gwei),
      (∀ attester ∈ attesters, attester.toNat < before.data.size ∧
        attester.toNat < updated.data.size ∧ attester.toNat < state.validators.data.size) →
      weight.toNat + (attesters.map fun index =>
        if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
        else 0).sum < 2 ^ 64 →
      ∃ result, attesters.foldlM (addPaymentWeight state before updated) weight = .ok result
  | [], weight, _, _ => ⟨weight, rfl⟩
  | attester :: rest, weight, inside, fits => by
    obtain ⟨oldInside, newInside, registered⟩ := inside attester List.mem_cons_self
    rw [List.map_cons, List.sum_cons] at fits
    have oldAt := Array.getElem?_eq_getElem oldInside
    have newAt := Array.getElem?_eq_getElem newInside
    have found := Array.getElem?_eq_getElem registered
    -- The first attester adds its effective balance when it is new, which fits.
    obtain ⟨next, step, nextFits⟩ : ∃ next,
        addPaymentWeight state before updated weight attester = .ok next ∧
        next.toNat + (rest.map fun index =>
          if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
            ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
          else 0).sum < 2 ^ 64 := by
      by_cases fresh : before.data[attester.toNat] = 0 ∧ updated.data[attester.toNat] ≠ 0
      · have head : (if before.data[attester.toNat]? = some 0 ∧
            updated.data[attester.toNat]? ≠ some 0 then
              ((state.validators.data[attester.toNat]?).map (·.effectiveBalance.toNat)).getD 0
            else 0) = state.validators.data[attester.toNat].effectiveBalance.toNat := by
          simp [oldAt, newAt, found, fresh]
        rw [head] at fits
        have added : weight.toNat + state.validators.data[attester.toNat].effectiveBalance.toNat <
            2 ^ 64 := by omega
        refine ⟨weight + state.validators.data[attester.toNat].effectiveBalance,
          addPaymentWeight_eq_ok_iff.mpr ⟨_, _, oldAt, newAt, ?_⟩, ?_⟩
        · rw [ite_eq_left fresh]
          exact ⟨_, found, added, Uint64.toNat_add_of_lt added⟩
        · rw [Uint64.toNat_add_of_lt added]
          omega
      · have head : (if before.data[attester.toNat]? = some 0 ∧
            updated.data[attester.toNat]? ≠ some 0 then
              ((state.validators.data[attester.toNat]?).map (·.effectiveBalance.toNat)).getD 0
            else 0) = 0 := by
          simp only [oldAt, newAt, Option.some.injEq, ne_eq]
          exact ite_eq_right fresh
        rw [head] at fits
        refine ⟨weight, addPaymentWeight_eq_ok_iff.mpr ⟨_, _, oldAt, newAt, ?_⟩, ?_⟩
        · rw [ite_eq_right fresh]
        · omega
    obtain ⟨result, folded⟩ := foldlM_addPaymentWeight_exists rest next
      (fun other member => inside other (List.mem_cons_of_mem _ member)) nextFits
    exact ⟨result, by rw [List.foldlM_cons, step]; exact folded⟩

/-- From Gloas, a vote weighs the payment of its slot when its own slot is known and the sum fits.

The position must be in the vector of payments. -/
private theorem recordPaymentWeight_exists {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {same : Bool}
    (sameOk : isAttestationSameSlot state data = .ok same)
    (position : attestationPaymentPosition preset current data.slot <
      2 * preset.SLOTS_PER_EPOCH.toNat)
    (inside : ∀ attester ∈ attesters, attester.toNat < before.data.size ∧
      attester.toNat < updated.data.size ∧ attester.toNat < state.validators.data.size)
    (fits : (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].weight.toNat +
      (attesters.map fun index =>
        if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
        else 0).sum < 2 ^ 64) :
    ∃ after, recordPaymentWeight state gloas data current before updated attesters = .ok after := by
  unfold recordPaymentWeight
  have size : attestationPaymentPosition preset current data.slot <
      (state.builderPendingPayments gloas).elements.size := by simpa using position
  rw [dite_eq_left size]
  obtain ⟨weight, weighed⟩ : ∃ weight, (if same = true ∧ 0 < (state.builderPendingPayments
      gloas)[attestationPaymentPosition preset current data.slot].withdrawal.amount then
        attesters.foldlM (addPaymentWeight state before updated) (state.builderPendingPayments
          gloas)[attestationPaymentPosition preset current data.slot].weight
      else pure (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].weight) = .ok weight := by
    split
    · exact foldlM_addPaymentWeight_exists _ _ inside fits
    · exact ⟨_, rfl⟩
  simp only [liftAccessor, sameOk, Except.mapError, bind, Except.bind]
  rw [weighed]
  exact ⟨_, rfl⟩

/-- From Gloas, a payment that a vote weighs has read whether the vote is at its own slot. -/
private theorem recordPaymentWeight_sameSlot {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {after : BeaconState preset fork}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    ∃ same, isAttestationSameSlot state data = .ok same := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨same, sameOk, -⟩ := computed
  exact ⟨same, sameOk⟩

/-- Each signer of an attestation names a validator of the registry, since it is active. -/
theorem lt_size_of_getAttestingIndices {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices config state attestation = .ok attesters) :
    ∀ attester ∈ attesters, attester.toNat < state.validators.data.size := fun _ mem =>
  lt_size_of_mem_getActiveValidatorIndices
    (mem_getActiveValidatorIndices_of_getAttestingIndices computed mem)

/-- From Gloas, an attestation keeps the room of each pending payment.

The payment it weighs gains at most the balances of its new attesters, who leave the unflagged set.

The epoch must have a slot, and twice its slots must fit in 64 bits. -/
theorem processAttestation_paymentRoom {attestation : Attestation preset fork}
    {parentSlot : Slot} {after : BeaconState preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (fits : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (room : PaymentRoom state) : PaymentRoom after := by
  intro gloas position inside
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, result⟩ := processAttestationAltair_steps computed
  -- From Gloas the weighing gives the state after.
  --
  -- The proof generalizes over the epoch of the flags, so it names the facts that read it.
  have final : _ = Except.ok run.result := run.weighedOk gloas
  rw [← result] at final
  have folded := run.foldedOk
  have raisedOk := run.raisedOk
  generalize (attestation.data.target.epoch == getCurrentEpoch state) = current
    at final folded raisedOk
  -- The attesters are distinct validators of the registry, and no byte loses a flag.
  have registered := lt_size_of_getAttestingIndices run.attestersOk
  have distinct := getAttestingIndices_nodup run.attestersOk
  obtain ⟨-, kept⟩ := foldlM_addAttesterFlags_zero folded
  obtain ⟨raisedInside, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have shaped := recordPaymentWeight_eq final
  -- The step keeps the registry and the payments up to the weight, and writes one list of flags.
  have raisedValidators : run.raised.validators = state.validators := by
    rw [raisedEq]
    cases current <;> rfl
  have raisedPayments : run.raised.builderPendingPayments = state.builderPendingPayments := by
    rw [raisedEq]
    cases current <;> rfl
  have validators : after.validators = state.validators := by
    rw [shaped]
    exact raisedValidators
  have flags : ∀ epoch, recentParticipation after altair epoch =
      if epoch = current then run.updated else recentParticipation state altair epoch := by
    intro epoch
    rw [shaped, raisedEq]
    cases current <;> cases epoch <;> rfl
  have unflagged : ∀ (other : BeaconState preset fork), other.validators = state.validators →
      ∀ participation, unflaggedBalance other participation =
        unflaggedBalance state participation := by
    intro other same participation
    unfold unflaggedBalance
    rw [same]
  obtain ⟨below, side⟩ := attestationPaymentPosition_spec positive fits current
    attestation.data.slot
  have earlier := room gloas position inside
  rw [unflagged after validators, flags]
  by_cases target : position = attestationPaymentPosition preset current attestation.data.slot
  · subst target
    rw [side, ite_eq_left rfl]
    rw [side] at earlier
    -- The payment gains at most the balances of the new attesters.
    obtain ⟨sameSlot, sameOk⟩ := recordPaymentWeight_sameSlot final
    have found : (run.raised.builderPendingPayments gloas)[
        attestationPaymentPosition preset current attestation.data.slot]? =
        some (state.builderPendingPayments gloas)[
          attestationPaymentPosition preset current attestation.data.slot] := by
      rw [raisedPayments, Serialization.Ssz.RootedVector.getElem?_eq,
        Vector.getElem?_eq_getElem inside]
      rfl
    obtain ⟨weight, weighed, weightEq⟩ := recordPaymentWeight_weight final sameOk found
    have read : (after.builderPendingPayments gloas)[
        attestationPaymentPosition preset current attestation.data.slot] =
        { (state.builderPendingPayments gloas)[
          attestationPaymentPosition preset current attestation.data.slot] with weight } := by
      rw [Serialization.Ssz.RootedVector.getElem?_eq, Vector.getElem?_eq_getElem inside] at weighed
      exact Option.some.inj weighed
    rw [read]
    have bound := paymentWeight_add_unflagged_le (state := run.raised) kept distinct
      (by rw [raisedValidators]; exact registered)
    rw [unflagged run.raised raisedValidators, unflagged run.raised raisedValidators] at bound
    have recent : recentParticipation state altair current = (if current = true then
        state.currentEpochParticipation altair else state.previousEpochParticipation altair) := rfl
    rw [recent] at earlier
    dsimp only
    split at weightEq <;> omega
  · -- Every other payment keeps its weight.
    have other := recordPaymentWeight_other final target
    have read : (after.builderPendingPayments gloas)[position] =
        (state.builderPendingPayments gloas)[position] := by
      rw [raisedPayments, Serialization.Ssz.RootedVector.getElem?_eq,
        Serialization.Ssz.RootedVector.getElem?_eq,
        Vector.getElem?_eq_getElem inside, Vector.getElem?_eq_getElem inside] at other
      exact Option.some.inj other
    rw [read]
    split
    · rename_i same
      rw [same] at earlier
      -- The list of its epoch only gains flags.
      have bound := paymentWeight_add_unflagged_le (state := state) (attesters := []) kept
        List.nodup_nil nofun
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at bound
      have recent : recentParticipation state altair current = (if current = true then
          state.currentEpochParticipation altair
        else state.previousEpochParticipation altair) := rfl
      rw [recent] at earlier
      omega
    · exact earlier

/-- Writing flags and then one balance keeps the registry, the payments, the slot and the roots. -/
private theorem putBalance_setEpochParticipation_fields (current : Bool)
    (updated : EpochParticipation preset fork) (index : Nat)
    (inside : index < (setEpochParticipation state current updated).balances.data.size)
    (balance : Gwei) :
    ((setEpochParticipation state current updated).putBalance index inside balance).validators =
        state.validators ∧
      ((setEpochParticipation state current updated).putBalance index inside
        balance).builderPendingPayments = state.builderPendingPayments ∧
      ((setEpochParticipation state current updated).putBalance index inside balance).slot =
        state.slot ∧
      ((setEpochParticipation state current updated).putBalance index inside
        balance).blockRoots = state.blockRoots := by
  cases current <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- From Altair, an attestation that meets the checks of its step is accepted.

The state is within a budget with room for the rewards, and the preset fits its bounds.

From Gloas the step also reads the payload vote and weighs a payment of the builder.

From PQ the step checks no signature, and the inclusion delay is that of PQ.

Each attester then holds the timely target flag in the epoch of the target, when the root matches.
-/
theorem processAttestation_exists_ok {budget scoreBound : Nat}
    (altair : .altair ≤ fork)
    {attestation : Attestation preset fork} (parentSlot : Slot)
    -- The buffer of block roots must reach the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it must reach the slot before the first slot of the previous epoch.
    --
    -- The payload vote reads the root of the slot before that of the attestation.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the length of that buffer must fit.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product of that increment with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within a budget.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry for each validator.
    (participation : ParticipationMatches state)
    -- The budget plus 64 times the base reward ceiling for each validator must fit in 64 bits.
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target is the current or the previous epoch of the state.
    (recent : attestation.data.target.epoch = getPreviousEpoch state ∨
      attestation.data.target.epoch = getCurrentEpoch state)
    -- The target is the epoch of the slot of the attestation.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The attestation comes after its slot.
    (past : attestation.data.slot.toNat < state.slot.toNat)
    -- Before PQ it comes at least the least inclusion delay after its slot.
    (early : fork < .pq → attestation.data.slot.toNat +
      preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- From PQ it comes at least the least inclusion delay of PQ after its slot.
    (earlyPq : .pq ≤ fork → attestation.data.slot.toNat +
      preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Before Deneb it also comes within one epoch of its slot.
    (deadline : fork < .dencun →
      state.slot.toNat ≤ attestation.data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The committee check is a hypothesis here: the bits fit the committees.
    (committees : checkAttestationCommittees config state attestation = .ok ())
    -- The source is the justified checkpoint of the target epoch.
    (source : attestation.data.source =
      if attestation.data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- From Gloas a vote for the block of its own slot has index 0.
    (payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot state attestation.data = .ok true → attestation.data.index = 0)
    -- From Gloas each pending payment has room for the validators that may still weigh it.
    (paid : PaymentRoom state)
    -- Before PQ the signature check is a hypothesis here: the indexed form passes it.
    (valid : ∀ before : fork < .pq, ∃ indexed, getIndexedAttestation config state attestation
        (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config checks state indexed = .ok true)
    -- From PQ, with no indexed form, the attesters are read: an assumption here.
    (named : .pq ≤ fork → ∃ attesters, getAttestingIndices config state attestation = .ok attesters)
    -- The proposer of the slot is a validator of the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    ∃ after, processAttestation config checks state parentSlot attestation = .ok after ∧
      ∀ attesters, getAttestingIndices config state attestation = .ok attesters →
        -- The target root is the root that the state holds for the first slot of the target epoch.
        getBlockRoot state attestation.data.target.epoch = .ok attestation.data.target.root →
        ∀ attester ∈ attesters, TargetFlagAt (recentParticipation after altair
          (attestation.data.target.epoch == getCurrentEpoch state)) attester.toNat := by
  rw [processAttestation_of_altair altair]
  set data := attestation.data with dataEq
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  -- The slots of the state, of the attestation and of the start of its target, as numbers.
  have currentNat := getCurrentEpoch_toNat state
  have previousNat := getPreviousEpoch_toNat state
  have targetNat : data.target.epoch.toNat = data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [slotEpoch]
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have startLe : data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ data.slot.toNat := by
    rw [targetNat]
    exact Nat.div_mul_le_self _ _
  have stateBelow : state.slot.toNat <
      (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat := by
    rw [currentNat, Nat.mul_comm]
    have := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have := Nat.mod_lt state.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
    omega
  -- The target epoch is at least the previous epoch, so its start is at most an epoch back.
  have startHigh : (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    have recentNat : (getCurrentEpoch state).toNat ≤ data.target.epoch.toNat + 1 := by
      rcases recent with same | same <;> rw [same] <;> omega
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat recentNat
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  obtain ⟨root, rootOk⟩ := getBlockRoot_exists (state := state) (epoch := data.target.epoch)
    (by omega) (by omega) (by omega)
  obtain ⟨headRoot, headOk⟩ := getBlockRootAtSlot_exists (state := state) (slot := data.slot)
    past (by omega) (by omega) (by omega)
  -- The inclusion delay is the difference of the slots, without wrapping.
  have delayNat : (state.slot - data.slot).toNat = state.slot.toNat - data.slot.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  -- From Gloas the payload vote is read, since the buffer reaches the slot before the vote.
  have payload : ∀ gloas : .glamsterdam ≤ fork,
      ∃ matching, payloadMatches state gloas data parentSlot = .ok matching := by
    intro gloas
    have wide := gloasRoots gloas
    obtain ⟨same, sameOk⟩ := isAttestationSameSlot_exists (state := state) (data := data) past
      slotRoom (by omega) (by omega)
    exact payloadMatches_exists gloas sameOk (fun yes => payloadIndex gloas (yes ▸ sameOk))
      (by omega) fun _ => ⟨past, slotRoom, by omega⟩
  obtain ⟨earned, earnedOk, targetEarned⟩ := getAttestationParticipationFlagIndices_target
    (inclusionDelay := state.slot - data.slot) (parentSlot := parentSlot) payload rootOk
    headOk source fun before => UInt64.le_iff_toNat_le.mpr (by
      have := deadline before
      omega)
  -- The attesters are read: before PQ from the indexed form, from PQ by a hypothesis.
  obtain ⟨attesters, attestersOk⟩ :
      ∃ attesters, getAttestingIndices config state attestation = .ok attesters := by
    by_cases before : fork < .pq
    · obtain ⟨indexed, indexedOk, -⟩ := valid before
      obtain ⟨attesters, attestersOk, -⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
      exact ⟨attesters, attestersOk⟩
    · exact named (Nat.le_of_not_lt before)
  -- The attesters are distinct validators of the registry, so there are at most that many.
  have inside := lt_size_of_getAttestingIndices attestersOk
  have distinct := getAttestingIndices_nodup attestersOk
  have counted := Nat.mul_le_mul_right (64 * preset.baseRewardCeiling)
    (length_le_of_toNat_nodup distinct inside)
  obtain ⟨proposerIndex, proposerOk, proposerInside⟩ := proposer
  -- The budget bounds the effective balances, so the total active balance is read.
  have budgetLt : budget < 2 ^ 64 := by omega
  obtain ⟨total, totalOk, low, -⟩ := getTotalActiveBalance_exists_ok holds.within
    (Nat.lt_of_le_of_lt holds.effectiveBalanceSum_le budgetLt)
  -- One validator makes the room bound the ceiling of a base reward.
  have ceilingLe : 64 * preset.baseRewardCeiling ≤
      state.validators.data.size * (64 * preset.baseRewardCeiling) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have baseOk := getBaseReward_exists_le altair holds increment scaled (by omega) low
  -- The flags of the epoch of the target have one entry for each validator.
  obtain ⟨previousSize, currentSize⟩ := participation altair
  have sized : (if (data.target.epoch == getCurrentEpoch state) then
      state.currentEpochParticipation altair
    else state.previousEpochParticipation altair).data.size = state.validators.data.size := by
    split <;> assumption
  obtain ⟨updated, numerator, folded, numeratorLe⟩ :=
    foldlM_addAttesterFlags_exists_ok (earned := earned) baseOk attesters _ 0 sized inside
      (by simp only [UInt64.toNat_zero]; omega)
  rw [UInt64.toNat_zero, Nat.zero_add] at numeratorLe
  -- Writing the flags keeps the balances, and the proposer's balance has room for the reward.
  have kept : (setEpochParticipation state (data.target.epoch == getCurrentEpoch state)
      updated).balances = state.balances := by
    unfold setEpochParticipation
    split <;> rfl
  have matched : state.balances.data.size = state.validators.data.size := holds.matched
  have balanceLe := holds.balance_le _ (Array.getElem_mem (xs := state.balances.data)
    (i := proposerIndex.toNat) (by omega))
  have rewardLe : (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT)).toNat ≤ numerator.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _
  obtain ⟨raised, raisedOk⟩ : ∃ raised, increaseBalance (setEpochParticipation state
      (data.target.epoch == getCurrentEpoch state) updated) proposerIndex
      (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
        PROPOSER_WEIGHT)) = .ok raised := by
    generalize setEpochParticipation state (data.target.epoch == getCurrentEpoch state) updated =
      written at kept ⊢
    refine ⟨_, increaseBalance_eq_ok_iff.mpr ⟨by rw [kept]; omega, ?_, rfl⟩⟩
    simp only [kept]
    omega
  -- Before Deneb the slot of the state is within one epoch of the slot, which fits.
  have deadlineOk : checkInclusionDeadline state data.slot = .ok () := by
    by_cases before : fork < .dencun
    · exact (checkInclusionDeadline_ok_iff before).mpr ⟨by omega, deadline before⟩
    · exact checkInclusionDeadline_of_dencun (Nat.le_of_not_lt before)
  -- From Gloas the new attesters weigh the payment of the slot, which has room for them.
  obtain ⟨after, final, sameFlags⟩ : ∃ after, (if gloas : .glamsterdam ≤ fork then
        recordPaymentWeight raised gloas data (data.target.epoch == getCurrentEpoch state)
          (if data.target.epoch == getCurrentEpoch state then state.currentEpochParticipation altair
          else state.previousEpochParticipation altair) updated attesters = .ok after
      else raised = after) ∧
      ∀ current, recentParticipation after altair current =
        recentParticipation raised altair current := by
    by_cases gloas : .glamsterdam ≤ fork
    · have wide := gloasRoots gloas
      obtain ⟨raisedInside, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
      obtain ⟨raisedValidators, raisedPayments, raisedSlot, raisedRoots⟩ :=
        putBalance_setEpochParticipation_fields (state := state)
          (data.target.epoch == getCurrentEpoch state) updated _ raisedInside _
      rw [← raisedEq] at raisedValidators raisedPayments raisedSlot raisedRoots
      have sameSlot : isAttestationSameSlot raised data = isAttestationSameSlot state data :=
        isAttestationSameSlot_congr raisedSlot raisedRoots data
      obtain ⟨same, sameOk⟩ := isAttestationSameSlot_exists (state := state) (data := data) past
        slotRoom (by omega) (by omega)
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
      have fits : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
        have := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
        omega
      obtain ⟨below, side⟩ := attestationPaymentPosition_spec positive fits
        (data.target.epoch == getCurrentEpoch state) data.slot
      obtain ⟨updatedSize, kept⟩ := foldlM_addAttesterFlags_zero folded
      have bound := paymentWeight_add_unflagged_le (state := raised) kept distinct
        (by rw [raisedValidators]; exact inside)
      have unflagged : ∀ participation, unflaggedBalance raised participation =
          unflaggedBalance state participation := by
        intro participation
        unfold unflaggedBalance
        rw [raisedValidators]
      rw [unflagged, unflagged] at bound
      have earlier := paid gloas _ below
      rw [side] at earlier
      have recent : recentParticipation state altair (data.target.epoch == getCurrentEpoch state) =
          (if data.target.epoch == getCurrentEpoch state then
            state.currentEpochParticipation altair
          else state.previousEpochParticipation altair) := rfl
      rw [recent] at earlier
      obtain ⟨after, ok⟩ := recordPaymentWeight_exists (state := raised) (gloas := gloas)
        (by rw [sameSlot]; exact sameOk) below
        (fun attester member => ⟨by rw [sized]; exact inside attester member,
          by rw [updatedSize, sized]; exact inside attester member,
          by rw [raisedValidators]; exact inside attester member⟩)
        (by rw [raisedPayments]; omega)
      refine ⟨after, by rw [dite_eq_left gloas]; exact ok, fun current => ?_⟩
      rw [recordPaymentWeight_eq ok]
      cases current <;> rfl
    · exact ⟨raised, by rw [dite_eq_right gloas], fun _ => rfl⟩
  refine ⟨after, ?_, ?_⟩
  -- The rest of the step reads the state and adds rewards with checked arithmetic.
  · exact processAttestationAltair_eq_ok_iff.mpr
      ⟨⟨recent, slotEpoch, by
          by_cases before : fork < .pq
          · rw [minAttestationInclusionDelay_of_lt_pq before]
            exact early before
          · rw [minAttestationInclusionDelay_of_pq_le (Nat.le_of_not_lt before)]
            exact earlyPq (Nat.le_of_not_lt before), deadlineOk, committees⟩, earned, total,
        attesters, updated, numerator, proposerIndex, raised, earnedOk, valid,
        totalOk, attestersOk, folded, proposerOk, raisedOk, final⟩
  intro named namedOk matching attester member
  rw [attestersOk, Except.ok.injEq] at namedOk
  subst namedOk
  -- The target root is the root of the chain, so the attestation earns the target flag.
  have target := targetEarned (Except.ok.inj (rootOk.symm.trans matching)).symm
  obtain ⟨_, new, -, found, gained⟩ :=
    foldlM_addAttesterFlags_hasFlag distinct folded attester member
  -- Raising the balance of the proposer keeps the flags just written.
  obtain ⟨_, setOk⟩ := increaseBalance_ok raisedOk
  obtain ⟨_, rfl⟩ := setBalance_ok setOk
  refine ⟨new, ?_, ?_⟩
  · rw [sameFlags, recentParticipation_putBalance_setEpochParticipation]
    exact found
  · -- The attester holds every earned flag, and the target flag is the second one.
    have flagged := gained (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    have second : (⟨1, by decide⟩ : Fin PARTICIPATION_FLAG_WEIGHTS.length).val.toUInt64 =
        TIMELY_TARGET_FLAG_INDEX := rfl
    rw [second] at flagged
    simp [flagged, target]

end EthLib.Consensus
