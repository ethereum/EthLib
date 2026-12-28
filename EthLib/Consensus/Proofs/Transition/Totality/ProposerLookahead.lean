module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# Proofs: the proposer lookahead of an epoch succeeds under bounds

From Fulu the epoch step draws the proposers of the epoch after the seed lookahead.

From Gloas the proposer of a slot is a weighted selection of one, as the sync committee draws.

Before Gloas the proposer search picks the same validator whenever that selection succeeds.

The proof assumes one candidate at the cap of the draw, active in that epoch: it is always accepted.

From Gloas a slashed validator is no candidate, so that one must not be slashed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The candidates to propose are no more than the active validators. -/
private theorem size_proposerCandidates_le (state : BeaconState preset fork)
    (active : Array ValidatorIndex) : (proposerCandidates state active).size ≤ active.size := by
  unfold proposerCandidates
  split
  · exact Array.size_filter_le
  · exact Nat.le_refl _

/-- The proposer of a slot is drawn when a candidate is at the cap of the draw. -/
theorem computeSlotProposer_ok {state : BeaconState preset fork}
    -- The candidates, and the seed of the slot.
    {indices : Array ValidatorIndex} {seed : Bytes32}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- Each candidate names a validator whose effective balance is at most the cap of the draw.
    (known : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      validator.effectiveBalance.toNat ≤ drawCap preset fork)
    -- Some candidate names a validator whose effective balance is at the cap.
    (full : ∃ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      validator.effectiveBalance.toNat = drawCap preset fork)
    -- There are at most `2^40` candidates, which keeps the shuffle in range.
    (few : indices.size ≤ 2 ^ 40) :
    -- The draw of the proposer succeeds.
    ∃ proposer, computeSlotProposer state indices seed = .ok proposer := by
  unfold computeSlotProposer
  have room : (1 : UInt64).toNat * indices.size < 2 ^ 64 := by
    change 1 * _ < _
    omega
  obtain ⟨selected, drawn⟩ := computeBalanceWeightedSelection_ok (seed := seed) (size := 1)
    (shuffleIndices := true) fits known full few room
  split
  · simp only [drawn, bind, Except.bind]
    exact ⟨_, rfl⟩
  · exact ⟨_, computeProposerIndex_of_computeBalanceWeightedSelection drawn⟩

/-- The draws of the proposers of an epoch end, at the seed of that epoch.

In the random oracle model, with at least one candidate, a search ends with high probability.

Before Gloas a draw ends when a selection of one ends, but no theorem joins that to the bound.

That is a bound on a probability, not a fact about the hash, so a run assumes the end. -/
def ProposersDrawEnd (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  -- Each slot of the epoch draws its proposer among the candidates, with a seed of its own.
  --
  -- A validator at the cap of the draw makes them end.
  ∀ seed, getSeed state epoch DOMAIN_BEACON_PROPOSER = .ok seed →
    ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∃ proposer, computeSlotProposer state
        (proposerCandidates state (getActiveValidatorIndices state epoch).toArray)
        (proposerSlotSeed seed slot) = .ok proposer

/-- The draws of the proposers of an epoch end when an active validator is at the cap. -/
theorem ProposersDrawEnd.of_atCap {state : BeaconState preset fork} {epoch : Epoch}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- No validator active at the epoch has an effective balance above the cap of the draw.
    --
    -- From Gloas the bound skips slashed validators, which the draw drops.
    (capped : ∀ validator ∈ state.validators.data, isActiveValidator validator epoch →
      (.glamsterdam ≤ fork → validator.slashed = false) →
      validator.effectiveBalance.toNat ≤ drawCap preset fork)
    -- A validator active at the epoch is at the cap, and from Gloas it is not slashed.
    (full : ∃ validator ∈ state.validators.data, isActiveValidator validator epoch ∧
      (.glamsterdam ≤ fork → validator.slashed = false) ∧
      validator.effectiveBalance.toNat = drawCap preset fork)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The draws of the proposers of the epoch end.
    ProposersDrawEnd state epoch := by
  intro seed _ slot _
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega) epoch
  have lengthLe := length_getActiveValidatorIndices_le state epoch
  have present : ∀ index ∈ (getActiveValidatorIndices state epoch).toArray,
      index.toNat < state.validators.data.size := by
    intro index member
    obtain ⟨_, read, -⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp
      (List.mem_toArray.mp member)
    exact (Array.getElem?_eq_some_iff.mp read).1
  -- Each candidate names an active validator (unslashed from Gloas), at most at the draw cap.
  have known : ∀ index ∈ proposerCandidates state
      (getActiveValidatorIndices state epoch).toArray, ∃ validator,
      getValidator state index = .ok validator ∧
        validator.effectiveBalance.toNat ≤ drawCap preset fork := by
    intro index member
    obtain ⟨validator, read, active⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp
      (List.mem_toArray.mp (mem_of_mem_proposerCandidates member))
    have unslashed : .glamsterdam ≤ fork → validator.slashed = false := by
      intro gloas
      obtain ⟨other, readOther, slashedFalse⟩ := proposerCandidates_spec gloas present member
      rw [read] at readOther
      cases readOther
      exact slashedFalse
    exact ⟨validator, by unfold getValidator; rw [read],
      capped validator (Array.mem_of_getElem? read) active unslashed⟩
  have full : ∃ index ∈ proposerCandidates state
      (getActiveValidatorIndices state epoch).toArray, ∃ validator,
      getValidator state index = .ok validator ∧
        validator.effectiveBalance.toNat = drawCap preset fork := by
    obtain ⟨validator, member, active, unslashed, atCap⟩ := full
    obtain ⟨position, inside, rfl⟩ := Array.getElem_of_mem member
    have positionNat : (UInt64.ofNat position).toNat = position :=
      UInt64.toNat_ofNat_of_lt' (by
        have : UInt64.size = 2 ^ 64 := rfl
        omega)
    have read : state.validators.data[(UInt64.ofNat position).toNat]? =
        some state.validators.data[position] := by
      rw [positionNat, Array.getElem?_eq_getElem inside]
    have listed : UInt64.ofNat position ∈ (getActiveValidatorIndices state epoch).toArray :=
      List.mem_toArray.mpr
        ((mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mpr ⟨_, read, active⟩)
    refine ⟨UInt64.ofNat position, ?_, _, by unfold getValidator; rw [read], atCap⟩
    unfold proposerCandidates
    -- From Gloas the candidates leave out slashed validators, and this one is not slashed.
    split
    · next gloas =>
      refine Array.mem_filter.mpr ⟨listed, ?_⟩
      rw [read]
      simp [unslashed gloas]
    · exact listed
  have few : (proposerCandidates state (getActiveValidatorIndices state epoch).toArray).size ≤
      2 ^ 40 := by
    refine Nat.le_trans (size_proposerCandidates_le _ _) ?_
    simp only [List.size_toArray]
    omega
  exact computeSlotProposer_ok fits known full few

/-- The proposer search is the same at two forks on the same side of Electra. -/
private theorem proposerSearch_eq_of_electra_iff {fork' : Fork}
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (validators : Array Validator)
    (indices : Array ValidatorIndex) (order : Nat → Nat) (seed : Bytes32) :
    ∀ left, ∀ {i : Nat}, left = 2 ^ 64 - i →
      proposerSearch preset fork' validators indices order seed i =
        proposerSearch preset fork validators indices order seed i := by
  intro left
  induction left using Nat.strongRecOn with
  | _ left ih =>
  intro i leftEq
  conv_lhs => rw [proposerSearch, proposerDrawAccepts_eq_of_electra_iff electra]
  conv_rhs => rw [proposerSearch]
  by_cases next : i + 1 < 2 ^ 64
  · rw [ih _ (leftEq ▸ Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self i)) rfl]
  · simp only [next, ↓reduceDIte]

/-- The proposer of a slot is the same on a state of another fork with the same validators.

The two forks must be on the same side of Electra, and on the same side of Gloas. -/
private theorem computeSlotProposer_eq_of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (validators : other.validators.data = state.validators.data)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork)
    (gloas : .glamsterdam ≤ fork' ↔ .glamsterdam ≤ fork)
    (indices : Array ValidatorIndex) (seed : Bytes32) :
    computeSlotProposer other indices seed = computeSlotProposer state indices seed := by
  unfold computeSlotProposer computeProposerIndex
  simp only [gloas, computeBalanceWeightedSelection_eq_of_eq validators electra, validators,
    proposerSearch_eq_of_electra_iff electra _ _ _ _ _ rfl]

/-- The candidates to propose are the same on a state of another fork with the same validators.

The two forks must be on the same side of Gloas. -/
private theorem proposerCandidates_eq_of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (validators : other.validators.data = state.validators.data)
    (gloas : .glamsterdam ≤ fork' ↔ .glamsterdam ≤ fork) (active : Array ValidatorIndex) :
    proposerCandidates other active = proposerCandidates state active := by
  simp only [proposerCandidates, gloas, validators]

/-- The proposers of an epoch depend only on the validators and RANDAO mixes, across two forks.

The two forks must be on the same side of Electra, and on the same side of Gloas. -/
theorem getBeaconProposerIndices_eq_of_eq_of_fork {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} (epoch : Epoch)
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork)
    (gloas : .glamsterdam ≤ fork' ↔ .glamsterdam ≤ fork) :
    getBeaconProposerIndices other epoch = getBeaconProposerIndices state epoch := by
  simp only [getBeaconProposerIndices, getActiveValidatorIndicesChecked, validators,
    getSeed_eq_of_eq mixes, computeProposerIndices, proposerCandidates_eq_of_eq validators gloas,
    computeSlotProposer_eq_of_eq validators electra gloas]

/-- The draws of the proposers still end on a state with the same validators and mixes.

The two forks must be on the same side of Electra, and on the same side of Gloas. -/
theorem ProposersDrawEnd.of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} {epoch : Epoch}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork)
    (gloas : .glamsterdam ≤ fork' ↔ .glamsterdam ≤ fork)
    (ends : ProposersDrawEnd state epoch) : ProposersDrawEnd other epoch := by
  intro seed seedOk slot inEpoch
  rw [getSeed_eq_of_eq mixes] at seedOk
  rw [getActiveValidatorIndices_eq_of_eq validators, proposerCandidates_eq_of_eq validators gloas,
    computeSlotProposer_eq_of_eq validators electra gloas]
  exact ends seed seedOk slot inEpoch

/-- The assumptions under which the proposers of an epoch can be drawn from a state.

The registry holds at most `2^40` validators.

The draws of the epoch end: an assumption, not a bound. -/
structure ProposersDrawable (state : BeaconState preset fork) (epoch : Epoch) : Prop where
  /-- The registry holds at most `2^40` validators. -/
  few : state.validators.data.size ≤ 2 ^ 40
  /-- The draws of the epoch end. -/
  ends : ProposersDrawEnd state epoch

/-- The proposers of an epoch stay drawable on a state with the same validators and mixes.

The two forks must be on the same side of Electra, and on the same side of Gloas. -/
theorem ProposersDrawable.of_eq {fork' : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} {epoch : Epoch}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork)
    (gloas : .glamsterdam ≤ fork' ↔ .glamsterdam ≤ fork)
    (drawable : ProposersDrawable state epoch) : ProposersDrawable other epoch :=
  ⟨validators ▸ drawable.few, drawable.ends.of_eq validators mixes electra gloas⟩

/-- The proposers of an epoch are drawn under bounds, when the draws of the epoch end.

The epoch plus the length of the history of mixes stays below `2^64`.

The seed lookahead is shorter than that history.

The first slot of the next epoch is at most `2^64`, so every slot of the epoch fits in 64 bits. -/
theorem getBeaconProposerIndices_ok {state : BeaconState preset fork} {epoch : Epoch}
    (seedRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (drawable : ProposersDrawable state epoch) :
    ∃ proposers, getBeaconProposerIndices state epoch = .ok proposers := by
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) (epoch := epoch) DOMAIN_BEACON_PROPOSER
    seedRoom lookahead
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state)
    (by have := drawable.few; omega) epoch
  have startOk : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · rw [zero]; simp
    · rw [Nat.add_mul] at slotRoom
      omega
  obtain ⟨start, startEq⟩ : ∃ start, computeStartSlotAtEpoch preset epoch = .ok start :=
    ⟨_, Uint64.mulChecked_of_lt startOk⟩
  obtain ⟨-, startNat⟩ := computeStartSlotAtEpoch_ok_iff.mp startEq
  have drawn : ∃ proposers, computeProposerIndices state epoch seed
      (proposerCandidates state (getActiveValidatorIndices state epoch).toArray) =
        .ok proposers := by
    unfold computeProposerIndices
    simp only [liftArith, startEq, bind, Except.bind, Except.mapError]
    have : ∃ proposers, (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM
        (fun offset => (do
          let slot ← liftArith (Uint64.addChecked start offset.toUInt64)
          computeSlotProposer state
            (proposerCandidates state (getActiveValidatorIndices state epoch).toArray)
            (proposerSlotSeed seed slot) :
          Except AccessorError ValidatorIndex)) = .ok proposers := by
      have each : ∀ offset ∈ (Vector.range preset.SLOTS_PER_EPOCH.toNat).toList, ∃ y,
          (do
            let slot ← liftArith (Uint64.addChecked start offset.toUInt64)
            computeSlotProposer state
              (proposerCandidates state (getActiveValidatorIndices state epoch).toArray)
              (proposerSlotSeed seed slot) : Except AccessorError ValidatorIndex) = .ok y := by
        intro offset member
        have lt : offset < preset.SLOTS_PER_EPOCH.toNat := by simpa using member
        have small := preset.SLOTS_PER_EPOCH.toNat_lt
        have fitsSlot : start.toNat + offset.toUInt64.toNat < 2 ^ 64 := by
          rw [startNat, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
            have : UInt64.size = 2 ^ 64 := rfl
            omega)]
          rw [Nat.add_mul] at slotRoom
          omega
        -- The slot is in the epoch, since the offset is below the slots of an epoch.
        have inEpoch : computeEpochAtSlot preset (start + offset.toUInt64) = epoch := by
          have offsetNat : offset.toUInt64.toNat = offset := by
            rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
              have : UInt64.size = 2 ^ 64 := rfl
              omega)]
          rw [computeEpochAtSlot, ← UInt64.toNat_inj, UInt64.toNat_div,
            Uint64.toNat_add_of_lt fitsSlot, startNat, offsetNat, Nat.add_comm,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]
        obtain ⟨proposer, ok⟩ := drawable.ends seed seedOk _ inEpoch
        exact ⟨proposer, by
          simp only [liftArith, Uint64.addChecked_of_lt fitsSlot, bind, Except.bind,
            Except.mapError]
          exact ok⟩
      choose! out outOk using each
      refine ⟨Vector.ofFn fun i => out i.val, vector_mapM_eq_ok_iff.mpr fun i hi => ?_⟩
      simpa using outOk i (by simpa using hi)
    exact this
  obtain ⟨proposers, drawn⟩ := drawn
  exact ⟨proposers, by
    simp only [getBeaconProposerIndices, checked, seedOk, drawn, bind, Except.bind]⟩

/-- From Fulu, the move of the proposer lookahead succeeds under bounds on the state. -/
theorem processProposerLookahead_ok
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork) {state : BeaconState preset fork}
    -- The epoch after the seed lookahead plus the length of the history of mixes is below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot of the epoch after the drawn one is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The epoch after the seed lookahead, which the step draws, is drawable.
    (drawable :
      ProposersDrawable state (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    -- The move succeeds with some `after`.
    ∃ after, processProposerLookahead state fulu = .ok after ∧
      -- The step changes only the lookahead.
      after = { state with proposerLookahead := fun _ => after.proposerLookahead fulu } := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have firstFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    omega
  have first := Uint64.toNat_add_of_lt firstFits
  have secondFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
      (1 : UInt64).toNat < 2 ^ 64 := by omega
  have second := Uint64.toNat_add_of_lt secondFits
  have epochNat : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat + 1 =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2 := by omega
  -- That epoch plus the length of the history of mixes stays below `2^64`.
  --
  -- The seed lookahead is shorter than that history.
  --
  -- The first slot of the epoch after it is at most `2^64`, so every slot of it fits in 64 bits.
  obtain ⟨proposers, drawn⟩ := getBeaconProposerIndices_ok (state := state)
    (epoch := getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
    (by omega) lookahead (by rw [epochNat]; exact slotRoom) drawable
  unfold processProposerLookahead
  simp only [liftArith, Uint64.addChecked_of_lt firstFits, Uint64.addChecked_of_lt secondFits,
    bind, Except.bind, Except.mapError, drawn]
  exact ⟨_, rfl, rfl⟩

/-- The first lookahead of proposers succeeds under bounds; the upgrade to Fulu computes it. -/
theorem initializeProposerLookahead_ok {state : BeaconState preset fork}
    -- The last epoch of the seed lookahead plus the length of the history of mixes is below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot of the epoch after the lookahead is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The current epoch and each epoch of the seed lookahead after it are drawable.
    (drawable : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      ProposersDrawable state (getCurrentEpoch state + offset.toUInt64)) :
    -- The first lookahead succeeds.
    ∃ proposers, initializeProposerLookahead state = .ok proposers := by
  have each : ∀ offset ∈ (Vector.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).toList, ∃ y,
      (do
        let epoch ← liftArith (Uint64.addChecked (getCurrentEpoch state) offset.toUInt64)
        getBeaconProposerIndices state epoch :
        Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat)) = .ok y := by
    intro offset member
    have lt : offset < preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by simpa using member
    have offsetNat : offset.toUInt64.toNat = offset := by
      have small := preset.MIN_SEED_LOOKAHEAD.toNat_lt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
        have : UInt64.size = 2 ^ 64 := rfl
        omega)]
    have fitsEpoch : (getCurrentEpoch state).toNat + offset.toUInt64.toNat < 2 ^ 64 := by
      omega
    have epochNat := Uint64.toNat_add_of_lt fitsEpoch
    -- The last epoch drawn plus the length of the history of mixes stays below `2^64`.
    --
    -- The seed lookahead is shorter than that history.
    --
    -- The first slot of the epoch after the last one drawn is at most `2^64`.
    --
    -- So every slot drawn fits in 64 bits.
    obtain ⟨proposers, drawn⟩ := getBeaconProposerIndices_ok (state := state)
      (epoch := getCurrentEpoch state + offset.toUInt64) (by omega) lookahead
      (by
        rw [epochNat, offsetNat]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) slotRoom)
      (drawable offset (by omega))
    exact ⟨proposers, by
      simp only [liftArith, Uint64.addChecked_of_lt fitsEpoch, bind, Except.bind,
        Except.mapError]
      exact drawn⟩
  choose! out outOk using each
  have mapped := vector_mapM_eq_ok_iff (f := fun offset => (do
      let epoch ← liftArith (Uint64.addChecked (getCurrentEpoch state) offset.toUInt64)
      getBeaconProposerIndices state epoch :
      Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat)))
    (xs := Vector.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1))
    (ys := Vector.ofFn fun i => out i.val) |>.mpr fun i hi => by
      simpa using outOk i (by simpa using hi)
  unfold initializeProposerLookahead
  simp only [bind, Except.bind, pure, Except.pure] at mapped ⊢
  rw [mapped]
  exact ⟨_, rfl⟩

end EthLib.Consensus
