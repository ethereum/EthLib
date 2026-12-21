module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# Proofs: the window of payload timeliness committees succeeds under bounds

From Gloas, the epoch step draws the payload timeliness committees of the epoch after the lookahead.

It is a weighted selection, without a shuffle, over the members of the beacon committees of a slot.

The argument needs, in each slot, one member of those committees at the cap of the draw.

The shuffle of the epoch decides the members, so this is an assumption, not a bound.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The draws of the payload timeliness committees of an epoch end, at the seed of that epoch.

A member at the cap of the draw in each slot makes them end.

In the random oracle model, with at least one candidate, the search ends with high probability.

That is a bound on a probability, not a fact about the hash, so a run assumes the end. -/
def PtcDrawsEnd (config : Config) (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  -- Each slot draws among the members of its beacon committees, with a seed of its own.
  ∀ seed, getSeed state epoch DOMAIN_PTC_ATTESTER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch → ∀ members,
      slotCommitteeMembers config state slot = .ok members →
        ∃ committee, computeBalanceWeightedSelection state members
          (Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩)
          (ptcSize preset fork) false = .ok committee

/-- The assumptions under which the payload timeliness committees of an epoch can be drawn.

The draws of the epoch end: an assumption, not a bound. -/
structure PtcDrawable (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    Prop where
  /-- The draws of the epoch end. -/
  ends : PtcDrawsEnd config state epoch
  /-- The registry holds at most `2^40` validators. -/
  few : state.validators.data.size ≤ 2 ^ 40
  /-- Let `n` be the number of validators and `c` the most committees of a slot.

  Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`. -/
  committeeRoom : (state.validators.data.size + 1) *
    ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- The committee counts of the configuration are valid. -/
  valid : config.CommitteeCountsValid preset
  /-- The shuffle has at most 256 rounds, so each round number fits in one byte.

  The Phase 0 beacon chain specification encodes a round number in one byte, §Helpers, Misc. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- Two states with the same registry and mixes have the same beacon committee members in a slot.

The two forks must be on the same side of PQ. -/
theorem slotCommitteeMembers_eq_of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (pq : .pq ≤ fork' ↔ .pq ≤ fork) (slot : Slot) :
    slotCommitteeMembers config other slot = slotCommitteeMembers config state slot := by
  unfold slotCommitteeMembers attesterShuffle getCommitteeCountPerSlot getActiveValidatorIndices
    getActiveValidatorIndicesChecked getSeed getRandaoMix committeeCountOf
  simp only [validators, mixes, pq]

/-- The draws of the committees of an epoch still end on a state with the same registry and mixes.

The two forks must be on the same side of Electra.

The two forks must be on the same side of PQ too. -/
theorem PtcDrawsEnd.of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} {epoch : Epoch}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (pq : .pq ≤ fork' ↔ .pq ≤ fork)
    (ends : PtcDrawsEnd config state epoch) : PtcDrawsEnd config other epoch := by
  intro seed seedOk slot inEpoch members found
  rw [getSeed_eq_of_eq mixes] at seedOk
  rw [slotCommitteeMembers_eq_of_eq validators mixes pq] at found
  rw [computeBalanceWeightedSelection_eq_of_eq validators electra, ptcSize_eq_of_iff pq]
  exact ends seed seedOk slot inEpoch members found

/-- The committees of an epoch stay drawable on a state with the same registry and mixes.

The two forks must be on the same side of Electra.

The two forks must be on the same side of PQ too. -/
theorem PtcDrawable.of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} {epoch : Epoch}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (pq : .pq ≤ fork' ↔ .pq ≤ fork)
    (drawable : PtcDrawable config state epoch) : PtcDrawable config other epoch := by
  refine ⟨drawable.ends.of_eq validators mixes electra pq, validators ▸ drawable.few, ?_,
    drawable.valid, drawable.rounds⟩
  have most : maxCommitteesPerSlot preset fork' = maxCommitteesPerSlot preset fork := by
    simp only [maxCommitteesPerSlot, pq]
  rw [validators, most]
  exact drawable.committeeRoom

/-- The committees of a slot, one after the other, cut the range of their positions. -/
private theorem size_foldlM_committees
    -- A slot, the committees per slot, the active indices and the shuffled positions.
    {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} (m : Nat)
    -- The count `m` of committees is at most the committees per slot.
    (le : m ≤ perSlot.toNat) {members : Array ValidatorIndex}
    -- The first `m` committees of the slot, one after the other, give `members`.
    (folded : (List.range m).foldlM (fun members index => do
      return members ++ (← beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled))
      #[] = .ok members) :
    -- Their size is the cut point after `m` committees less the cut point at the slot start.
    members.size = active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) -
      active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  induction m generalizing members with
  | zero =>
    rw [List.range_zero, List.foldlM_nil] at folded
    obtain rfl := Except.ok.inj folded
    simp
  | succ m ih =>
    rw [List.range_succ, List.foldlM_append] at folded
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at folded
    obtain ⟨before, beforeOk, committee, ⟨cut, cutOk, joined⟩, same⟩ := folded
    obtain rfl := Except.ok.inj joined
    obtain rfl := Except.ok.inj same
    have lt : m < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_succ_le le) perSlot.toNat_lt
    have mNat : (m.toUInt64).toNat = m := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    have firstSize := ih (Nat.le_of_succ_le le) beforeOk
    have cutSize := size_of_beaconCommitteeOf cutOk
    rw [mNat] at cutSize
    rw [Array.size_append, firstSize, cutSize, ← Nat.add_assoc]
    have mono1 : active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) ≤ active.size *
        ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have mono2 : active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) ≤ active.size *
        ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m + 1) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    omega

/-- The beacon committees of a slot hold no more members than the registry holds validators. -/
theorem size_slotCommitteeMembers_le {state : BeaconState preset fork} {slot : Slot}
    {members : Array ValidatorIndex} (found : slotCommitteeMembers config state slot =
      .ok members) :
    members.size ≤ state.validators.data.size := by
  unfold slotCommitteeMembers at found
  simp only [bind_ok_iff] at found
  obtain ⟨⟨active, shuffled⟩, shuffleOk, folded⟩ := found
  obtain ⟨_, _, _, rfl⟩ := attesterShuffle_ok shuffleOk
  have activeLe := length_getActiveValidatorIndices_le state (computeEpochAtSlot preset slot)
  unfold slotCommitteeMembersOf at folded
  have total := size_foldlM_committees _ (Nat.le_refl _) folded
  simp only [List.size_toArray] at total ⊢
  rw [total, UInt64.toNat_mod]
  refine Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) ?_) activeLe
  rcases Nat.eq_zero_or_pos
    ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) with zero | positive
  · rw [zero, Nat.div_zero]
    exact Nat.zero_le _
  · have perEpoch : 0 < preset.SLOTS_PER_EPOCH.toNat := Nat.pos_of_mul_pos_left positive
    have below := Nat.mod_lt slot.toNat perEpoch
    generalize (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat =
      p at *
    generalize (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = n at *
    generalize UInt64.toNat slot % UInt64.toNat preset.SLOTS_PER_EPOCH = k at *
    generalize UInt64.toNat preset.SLOTS_PER_EPOCH = e at *
    refine Nat.div_le_of_le_mul ?_
    have step : k * p + p ≤ p * e :=
      calc k * p + p = (k + 1) * p := (Nat.succ_mul k p).symm
        _ ≤ e * p := Nat.mul_le_mul_right _ below
        _ = p * e := Nat.mul_comm _ _
    calc n * (k * p + p) ≤ n * (p * e) := Nat.mul_le_mul_left _ step
      _ = p * e * n := Nat.mul_comm _ _

/-- The draws of the payload timeliness committees end when each slot has a member at the cap. -/
theorem PtcDrawsEnd.of_atCap {state : BeaconState preset fork} {epoch : Epoch}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- No effective balance is above the cap of the draw.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork)
    -- Each slot of the epoch has a member of its committees at the cap.
    (full : ∀ slot, computeEpochAtSlot preset slot = epoch → ∀ members,
      slotCommitteeMembers config state slot = .ok members →
      ∃ index ∈ members, ∃ validator, getValidator state index = .ok validator ∧
        validator.effectiveBalance.toNat = drawCap preset fork)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The size of a committee times the number of validators is below `2^64`.
    (room : (ptcSize preset fork).toNat * state.validators.data.size < 2 ^ 64) :
    -- The draws of the epoch end.
    PtcDrawsEnd config state epoch := by
  intro seed _ slot inEpoch members found
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega)
    (computeEpochAtSlot preset slot)
  have membersLe := size_slotCommitteeMembers_le found
  exact computeBalanceWeightedSelection_ok fits
    (fun index member => by
      obtain ⟨_, _, committee, got, mem⟩ := (mem_slotCommitteeMembers found).mp member
      obtain ⟨validator, read, _⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp
        (mem_getActiveValidatorIndices_of_getBeaconCommittee got mem)
      exact ⟨validator, by unfold getValidator; rw [read],
        capped validator (Array.mem_of_getElem? read)⟩)
    (full slot inEpoch members found) (by omega)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ membersLe) room)

/-- The committees of a slot are all cut when each one is. -/
private theorem foldlM_committees_ok {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} (m : Nat)
    (each : ∀ i < m, ∃ committee,
      beaconCommitteeOf preset slot i.toUInt64 perSlot active shuffled = .ok committee) :
    ∃ members, (List.range m).foldlM (fun members index => do
      return members ++ (← beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled))
      #[] = .ok members := by
  induction m with
  | zero => exact ⟨#[], rfl⟩
  | succ m ih =>
    obtain ⟨before, beforeOk⟩ := ih fun i lt => each i (Nat.lt_succ_of_lt lt)
    obtain ⟨committee, cutOk⟩ := each m (Nat.lt_succ_self m)
    refine ⟨before ++ committee, ?_⟩
    rw [List.range_succ, List.foldlM_append, beforeOk]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, cutOk, pure, Except.pure]

/-- The payload timeliness committee of a slot is drawn under bounds on the state.

The draws of the epoch of the slot must end.

The registry holds at most `2^40` validators, and the shuffle has at most 256 rounds.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem computePtc_ok (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {slot : Slot}
    -- The epoch of the slot plus the length of the history of mixes stays below `2^64`.
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- An epoch has at least one slot.
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The draws of the epoch of the slot end.
    (ends : PtcDrawsEnd config state (computeEpochAtSlot preset slot))
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- Let `n` be the number of validators and `c` the most committees of a slot.
    --
    -- Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    -- The committee of the slot is drawn.
    ∃ committee, computePtc config state slot = .ok committee := by
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  obtain ⟨countFits, activeFits⟩ := committeeCount_fits valid (state := state)
    (computeEpochAtSlot preset slot) committeeRoom
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) (epoch := computeEpochAtSlot preset slot)
    DOMAIN_PTC_ATTESTER seedRoom lookahead
  obtain ⟨shuffled, shuffleOk⟩ := attesterShuffle_ok_of_le (state := state)
    (epoch := computeEpochAtSlot preset slot) seedRoom lookahead few rounds
  obtain ⟨members, membersOk⟩ : ∃ members, slotCommitteeMembersOf preset slot
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot))
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray shuffled =
      .ok members := by
    unfold slotCommitteeMembersOf
    refine foldlM_committees_ok _ fun i lt => beaconCommitteeOf_ok_of_lt epochPos countFits (by
      simpa only [List.size_toArray] using activeFits) (Base.Uint64.toUInt64_lt_of_lt lt)
      (inBounds_of_attesterShuffle shuffleOk)
  have found : slotCommitteeMembers config state slot = .ok members := by
    unfold slotCommitteeMembers
    simp only [shuffleOk, bind, Except.bind]
    exact membersOk
  simp only [computePtc, computePtcOf, seedOk, shuffleOk, membersOk, bind, Except.bind]
  exact ends seed seedOk slot rfl members found

/-- Each offset within an epoch names a slot, when the slots of that epoch fit in 64 bits. -/
theorem committeeWindowSlot_ok {epoch : Epoch} (epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (startFits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
      2 ^ 64)
    {offset : Nat} (lt : offset < preset.SLOTS_PER_EPOCH.toNat) :
    ∃ slot, committeeWindowSlot preset epoch offset = .ok slot := by
  have slotsSmall := preset.SLOTS_PER_EPOCH.toNat_lt
  have epochSmall := epoch.toNat_lt
  have zeroDiv : (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat = 0 := by
    rw [Nat.div_eq_of_lt lt]
    rfl
  have addZero := Base.Uint64.addChecked_of_lt (a := epoch)
    (b := (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64) (by rw [zeroDiv]; omega)
  have restNat : (offset % preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat = offset := by
    rw [Nat.mod_eq_of_lt lt, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 2 ^ 64 := rfl
      omega)]
  have sumNat : (epoch + (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64).toNat =
      epoch.toNat := by
    rw [Base.Uint64.toNat_add_of_lt (by rw [zeroDiv]; omega), zeroDiv, Nat.add_zero]
  have productFits : (epoch + (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [sumNat]
    omega
  have productNat := UInt64.toNat_mul (epoch + (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64)
    preset.SLOTS_PER_EPOCH
  rw [Nat.mod_eq_of_lt productFits, sumNat] at productNat
  have sumFits : ((epoch + (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64) *
      preset.SLOTS_PER_EPOCH).toNat +
      (offset % preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat < 2 ^ 64 := by
    rw [productNat, restNat]
    omega
  refine ⟨(epoch + (offset / preset.SLOTS_PER_EPOCH.toNat).toUInt64) * preset.SLOTS_PER_EPOCH +
    (offset % preset.SLOTS_PER_EPOCH.toNat).toUInt64, ?_⟩
  simp only [committeeWindowSlot, liftArith, addZero, computeStartSlotAtEpoch,
    Base.Uint64.mulChecked_of_lt productFits, bind, Except.bind, Except.mapError,
    Base.Uint64.addChecked_of_lt sumFits]

/-- From Gloas, the move of the window of payload timeliness committees succeeds under bounds. -/
theorem processPtcWindow_ok
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {state : BeaconState preset fork}
    -- The epoch after the seed lookahead plus the length of the history of mixes is below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot of the epoch after it is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has at least one slot.
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The epoch after the seed lookahead, which the step draws, meets the assumptions of the draw.
    (drawable : PtcDrawable config state (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    -- The move succeeds with some `after`.
    ∃ after, processPtcWindow config state gloas = .ok after ∧
      -- The step changes only the window.
      after = { state with ptcWindow := fun _ => after.ptcWindow gloas } := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have slotsSmall := preset.SLOTS_PER_EPOCH.toNat_lt
  -- An epoch has at least one slot.
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  have firstFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    omega
  have first := Base.Uint64.toNat_add_of_lt firstFits
  have secondFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
      (1 : UInt64).toNat < 2 ^ 64 := by omega
  have second := Base.Uint64.toNat_add_of_lt secondFits
  have epochNat : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by omega
  have endFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
      preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [epochNat, ← Nat.succ_mul]
    exact slotRoom
  have startFits := endFits.le
  -- The first slot of the new epoch and the end of its slots fit 64 bits.
  have mulFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
  have startNat : ((getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) *
      preset.SLOTS_PER_EPOCH).toNat =
        (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
          preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt mulFits]
  have endOk := Base.Uint64.addChecked_of_lt
    (a := (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) * preset.SLOTS_PER_EPOCH)
    (b := preset.SLOTS_PER_EPOCH) (by rw [startNat]; exact endFits)
  -- Each offset of the new epoch of the window names a slot of the epoch after the lookahead.
  have slotOk : ∀ offset < preset.SLOTS_PER_EPOCH.toNat, ∃ slot,
      committeeWindowSlot preset (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) offset =
        .ok slot := fun _ lt => committeeWindowSlot_ok epochPos startFits lt
  rw [processPtcWindow_eq]
  simp only [liftArith, Base.Uint64.addChecked_of_lt firstFits,
    Base.Uint64.addChecked_of_lt secondFits, epochSlots, computeStartSlotAtEpoch,
    Base.Uint64.mulChecked_of_lt mulFits, endOk, pure, Except.pure, bind,
    Except.bind, Except.mapError]
  obtain ⟨fresh, freshOk⟩ : ∃ fresh, (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM
      (fun offset => (do
        computePtc config state
          (← committeeWindowSlot preset
            (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) offset) :
        Except AccessorError (PayloadTimelinessCommittee preset fork))) = .ok fresh := by
    have each : ∀ offset ∈ (Vector.range preset.SLOTS_PER_EPOCH.toNat).toList, ∃ y,
        (do
          computePtc config state
            (← committeeWindowSlot preset (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
              offset) : Except AccessorError (PayloadTimelinessCommittee preset fork)) = .ok y := by
      intro offset member
      have lt : offset < preset.SLOTS_PER_EPOCH.toNat := by simpa using member
      obtain ⟨slot, slotEq⟩ := slotOk offset lt
      have epochEq := computeEpochAtSlot_committeeWindowSlot lt slotEq
      obtain ⟨committee, ok⟩ := computePtc_ok drawable.valid (state := state) (slot := slot)
        (by rw [epochEq, epochNat]; omega) lookahead perEpoch
        (by rw [epochEq]; exact drawable.ends) drawable.few drawable.committeeRoom
        drawable.rounds
      exact ⟨committee, by simp only [slotEq, bind, Except.bind, ok]⟩
    choose! out outOk using each
    refine ⟨Vector.ofFn fun i => out i.val, vector_mapM_eq_ok_iff.mpr fun i hi => ?_⟩
    simpa using outOk i (by simpa using hi)
  simp only [bind, Except.bind] at freshOk
  rw [freshOk]
  exact ⟨_, rfl, rfl⟩

/-- Each slot of an epoch has a member at the cap when every active validator is at the cap. -/
theorem PtcDrawable.full_of_active_atCap (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {epoch : Epoch}
    -- An epoch has at least one slot.
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The epoch has at least as many active validators as slots.
    (enough : preset.SLOTS_PER_EPOCH.toNat ≤ (getActiveValidatorIndices state epoch).length)
    -- Each validator active at the epoch is at the cap of the draw.
    (atCap : ∀ validator ∈ state.validators.data, isActiveValidator validator epoch = true →
      validator.effectiveBalance.toNat = drawCap preset fork) :
    -- For each slot of the epoch and the members of its committees.
    ∀ slot, computeEpochAtSlot preset slot = epoch → ∀ members,
      slotCommitteeMembers config state slot = .ok members →
      -- Some member names a validator at the cap.
      ∃ index ∈ members, ∃ validator, getValidator state index = .ok validator ∧
        validator.effectiveBalance.toNat = drawCap preset fork := by
  intro slot epochEq members found
  subst epochEq
  have perSlotPos := UInt64.le_iff_toNat_le.mp
    (one_le_getCommitteeCountPerSlot valid state (computeEpochAtSlot preset slot))
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  have one : (1 : UInt64).toNat = 1 := rfl
  have foundCopy := found
  unfold slotCommitteeMembers at foundCopy
  simp only [bind_ok_iff] at foundCopy
  obtain ⟨⟨active, shuffled⟩, shuffleOk, folded⟩ := foundCopy
  have shuffleCopy := shuffleOk
  obtain ⟨_, _, _, rfl⟩ := attesterShuffle_ok shuffleOk
  have checked : getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
      .ok (getActiveValidatorIndices state (computeEpochAtSlot preset slot)) := by
    simp only [attesterShuffle, bind_ok_iff] at shuffleCopy
    obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleCopy
    rw [← getActiveValidatorIndicesChecked_ok indicesOk]
    exact indicesOk
  unfold slotCommitteeMembersOf at folded
  have total := size_foldlM_committees _ (Nat.le_refl _) folded
  simp only [List.size_toArray] at total
  rw [UInt64.toNat_mod] at total
  have positive : 0 < members.size := by
    generalize (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat =
      p at *
    generalize (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = n at *
    generalize UInt64.toNat slot % UInt64.toNat preset.SLOTS_PER_EPOCH = k at *
    generalize UInt64.toNat preset.SLOTS_PER_EPOCH = e at *
    have pPos : 0 < p := by omega
    have first : n * (k * p + p) = p * (n * (k + 1)) := by grind
    have second : n * (k * p) = p * (n * k) := by grind
    rw [first, second, Nat.mul_div_mul_left _ _ pPos, Nat.mul_div_mul_left _ _ pPos] at total
    have split : n * k / e + n / e ≤ n * (k + 1) / e := by
      refine (Nat.le_div_iff_mul_le epochPos).mpr ?_
      have h1 := Nat.div_mul_le_self (n * k) e
      have h2 := Nat.div_mul_le_self n e
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have atLeast : 0 < n / e := Nat.div_pos enough epochPos
    omega
  have memberMem : members[0] ∈ members := Array.getElem_mem positive
  obtain ⟨_, _, committee, got, mem⟩ := (mem_slotCommitteeMembers found).mp memberMem
  obtain ⟨validator, read, active⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp
    (mem_getActiveValidatorIndices_of_getBeaconCommittee got mem)
  exact ⟨members[0], memberMem, validator, by unfold getValidator; rw [read],
    atCap validator (Array.mem_of_getElem? read) active⟩

/-- The bounds on the registry size beside the `2^40` bound follow from it on mainnet and minimal.
-/
theorem ptcRoom_presets {size : Nat} (few : size ≤ 2 ^ 40) :
    (Preset.mainnet.PTC_SIZE.toNat * size < 2 ^ 64 ∧
      size * (Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        Preset.mainnet.SLOTS_PER_EPOCH.toNat < 2 ^ 64) ∧
    (Preset.minimal.PTC_SIZE.toNat * size < 2 ^ 64 ∧
      size * (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64) := by
  have mainPtc : Preset.mainnet.PTC_SIZE.toNat = 512 := rfl
  have mainCommittees : Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat = 64 := rfl
  have mainSlots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := rfl
  have miniPtc : Preset.minimal.PTC_SIZE.toNat = 16 := rfl
  have miniCommittees : Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat = 4 := rfl
  have miniSlots : Preset.minimal.SLOTS_PER_EPOCH.toNat = 8 := rfl
  rw [mainPtc, mainCommittees, mainSlots, miniPtc, miniCommittees, miniSlots]
  omega

/-- The entries of a first window of committees succeed when each slot it draws has its entry.

The entries of the previous epoch are the empty entry, and need nothing.

The window then covers the current epoch and each epoch of the seed lookahead after it. -/
theorem committeeWindowEntries_exists_ok {α : Type} {state : BeaconState preset fork}
    (empty : α) (direct : Slot → Except AccessorError α)
    -- The first slot of the epoch after the last one drawn is at most `2^64`.
    --
    -- So every slot drawn fits in 64 bits.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    (each : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∀ slot,
      computeEpochAtSlot preset slot = getCurrentEpoch state + offset.toUInt64 →
        ∃ entry, direct slot = .ok entry) :
    ∃ entries, (Vector.range ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat)).mapM (fun position => do
          if position < preset.SLOTS_PER_EPOCH.toNat then return empty
          direct (← committeeWindowSlot preset (getCurrentEpoch state)
            (position - preset.SLOTS_PER_EPOCH.toNat)) : Nat → Except AccessorError α) =
      .ok entries := by
  have slotsSmall := preset.SLOTS_PER_EPOCH.toNat_lt
  -- An epoch has at least one slot.
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  have size : UInt64.size = 2 ^ 64 := rfl
  -- Each position after the previous epoch names a slot of the current epoch or of the lookahead.
  have slotOk : ∀ rest < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat,
      ∃ slot, committeeWindowSlot preset (getCurrentEpoch state) rest = .ok slot := by
    intro rest lt
    have seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ epochPos) slotRoom
    have quotLe : rest / preset.SLOTS_PER_EPOCH.toNat ≤ preset.MIN_SEED_LOOKAHEAD.toNat :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul epochPos).mpr lt)
    have quotNat : (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat =
        rest / preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
        have := preset.MIN_SEED_LOOKAHEAD.toNat_lt
        omega)]
    have epochFits : (getCurrentEpoch state).toNat +
        (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat < 2 ^ 64 := by
      rw [quotNat]
      omega
    have sumNat := Base.Uint64.toNat_add_of_lt epochFits
    rw [quotNat] at sumNat
    have below : ((getCurrentEpoch state).toNat + rest / preset.SLOTS_PER_EPOCH.toNat) *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) slotRoom
    have productFits : (getCurrentEpoch state +
        (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64).toNat *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [sumNat]
      omega
    have productNat := UInt64.toNat_mul (getCurrentEpoch state +
      (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64) preset.SLOTS_PER_EPOCH
    rw [Nat.mod_eq_of_lt productFits, sumNat] at productNat
    have restLt := Nat.mod_lt rest epochPos
    have restNat : (rest % preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat =
        rest % preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by omega)]
    have sumFits : ((getCurrentEpoch state + (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64) *
        preset.SLOTS_PER_EPOCH).toNat +
        (rest % preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat < 2 ^ 64 := by
      rw [productNat, restNat]
      omega
    refine ⟨(getCurrentEpoch state + (rest / preset.SLOTS_PER_EPOCH.toNat).toUInt64) *
      preset.SLOTS_PER_EPOCH + (rest % preset.SLOTS_PER_EPOCH.toNat).toUInt64, ?_⟩
    simp only [committeeWindowSlot, liftArith, Base.Uint64.addChecked_of_lt epochFits,
      computeStartSlotAtEpoch, Base.Uint64.mulChecked_of_lt productFits, bind, Except.bind,
      Except.mapError, Base.Uint64.addChecked_of_lt sumFits]
  have each' : ∀ position ∈ (Vector.range ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat)).toList, ∃ y,
      (do
        if position < preset.SLOTS_PER_EPOCH.toNat then return empty
        direct (← committeeWindowSlot preset (getCurrentEpoch state)
          (position - preset.SLOTS_PER_EPOCH.toNat)) : Except AccessorError α) = .ok y := by
    intro position member
    have lt : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
      by simpa using member
    by_cases before : position < preset.SLOTS_PER_EPOCH.toNat
    -- The entries of the previous epoch are the empty entry.
    · exact ⟨_, by simp only [before, ↓reduceIte]; rfl⟩
    have sizes : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := Nat.succ_mul _ _
    have restLt : position - preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by omega
    obtain ⟨slot, slotEq⟩ := slotOk _ restLt
    have epochEq := computeEpochAtSlot_committeeWindowSlot_eq_add epochPos slotEq
    have quotLe : (position - preset.SLOTS_PER_EPOCH.toNat) / preset.SLOTS_PER_EPOCH.toNat ≤
        preset.MIN_SEED_LOOKAHEAD.toNat :=
      Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul epochPos).mpr restLt)
    obtain ⟨entry, ok⟩ := each _ quotLe slot epochEq
    exact ⟨entry, by simp only [before, ↓reduceIte, slotEq, bind, Except.bind, ok]⟩
  have : Inhabited α := ⟨empty⟩
  choose! out outOk using each'
  exact ⟨Vector.ofFn fun i => out i.val, vector_mapM_eq_ok_iff.mpr fun i hi => by
    simpa using outOk i (by simpa using hi)⟩

/-- The first window of payload timeliness committees succeeds; the Gloas upgrade computes it. -/
theorem initializePtcWindow_ok {state : BeaconState preset fork}
    -- The last epoch drawn plus the length of the history of mixes stays below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot after the last epoch drawn is at most `2^64`, so every slot drawn fits.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The current epoch and each epoch of the seed lookahead after it meet the assumptions.
    (drawable : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      PtcDrawable config state (getCurrentEpoch state + offset.toUInt64)) :
    -- The first window succeeds.
    ∃ window, initializePtcWindow config state = .ok window := by
  obtain ⟨entries, ok⟩ := committeeWindowEntries_exists_ok (state := state)
    (Vector.replicate _ 0) (computePtc config state) slotRoom perEpoch
    fun offset le slot epochEq => by
      have size : UInt64.size = 2 ^ 64 := rfl
      have offsetNat : offset.toUInt64.toNat = offset := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
          have := preset.MIN_SEED_LOOKAHEAD.toNat_lt
          omega)]
      have drawn := drawable offset le
      rw [← epochEq] at drawn
      exact computePtc_ok drawn.valid (state := state) (slot := slot)
        (by rw [epochEq, Base.Uint64.toNat_add_of_lt (by rw [offsetNat]; omega), offsetNat]; omega)
        lookahead perEpoch drawn.ends drawn.few drawn.committeeRoom drawn.rounds
  rw [initializePtcWindow_eq, ok]
  exact ⟨_, rfl⟩

end EthLib.Consensus
