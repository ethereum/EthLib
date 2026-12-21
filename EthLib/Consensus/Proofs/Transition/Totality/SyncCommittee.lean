module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Accessors.DrawBounds
public import EthLib.Consensus.Proofs.Shuffle
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Consensus.Proofs.SyncCommittee
public import EthLib.Consensus.Transition.EpochParticipation

/-!
# Proofs: the sync committee update of an epoch succeeds under bounds

From Altair the epoch step draws a new sync committee at the start of each period.

The draw reads the candidates in a fixed order and accepts each with a chance set by its balance.

A candidate at the largest effective balance of the draw is always accepted.

The order visits every candidate once in each pass over them.

So each pass accepts at least one candidate.

The draw then ends within as many passes as members.

So a registry with a candidate at that balance, and a bound on the passes, makes the draw succeed.

The committee then aggregates the keys of its members, which must all be valid.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The draw bounds hold for the mainnet and minimal presets, at every fork. -/
theorem drawFits_presets (fork : Base.Fork) :
    DrawFits Preset.mainnet fork ∧ DrawFits Preset.minimal fork := by
  constructor <;> refine ⟨?_, by decide⟩ <;> split <;> decide

/-- The seed lookahead is shorter than the history of mixes for the mainnet and minimal presets. -/
theorem seedLookahead_lt_presets :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat < Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      Preset.minimal.MIN_SEED_LOOKAHEAD.toNat <
        Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- The sync committee is not empty for the mainnet and minimal presets. -/
theorem syncCommitteeSize_ne_zero_presets :
    Preset.mainnet.SYNC_COMMITTEE_SIZE ≠ 0 ∧ Preset.minimal.SYNC_COMMITTEE_SIZE ≠ 0 := by
  decide

/-- The search succeeds while this draw or a later one reads the capped position in time. -/
private theorem balanceWeightedSearch_ok_of_next
    -- The candidates, their balances, the order of the positions, the seed and the size.
    {indices : Array ValidatorIndex}
    {balances : Array Gwei} {order : Nat → Nat} {seed : Bytes32} {size : Nat}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- Each balance that the order reads is at most the cap of the draw.
    (capped : ∀ j < indices.size, (balances.getD (order j) 0).toNat ≤ drawCap preset fork)
    -- A position `j` below the number of candidates.
    {j : Nat} (jLt : j < indices.size)
    -- The balance that the order reads at `j` is the cap.
    (atCap : (balances.getD (order j) 0).toNat = drawCap preset fork) :
    -- For each selection so far and draw number `i`, with `left` the numbers from `i` to `2^64`.
    ∀ left, ∀ {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
      {random : { random // random = drawHash fork seed i }}, left = 2 ^ 64 - i →
      -- The selection is full, or a draw reads `j` and leaves a pass per member still to draw.
      (selected.size = size ∨ ∃ m, (i + m) % indices.size = j ∧
        i + m + 1 + (size - selected.size - 1) * indices.size < 2 ^ 64) →
      -- The search succeeds.
      ∃ out, balanceWeightedSearch preset fork indices balances order seed size selected bound i
        random = .ok out := by
  intro left
  induction left using Nat.strongRecOn with
  | _ left ih =>
  intro selected bound i random leftEq next
  rw [balanceWeightedSearch]
  by_cases full : selected.size = size
  · rw [dite_eq_left full]
    exact ⟨_, rfl⟩
  rw [dite_eq_right full]
  obtain ⟨m, reaches, room⟩ := next.resolve_left full
  have nonempty : 0 < indices.size := by omega
  obtain ⟨accepted, draw, top⟩ :=
    drawAccepts_ok_of_le fits random.1 i (capped _ (Nat.mod_lt i nonempty))
  have iLt : i + 1 < 2 ^ 64 := by omega
  simp only [bind, Except.bind, draw, iLt, ↓reduceIte]
  refine ih (2 ^ 64 - (i + 1)) (leftEq ▸ Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self i))
    rfl ?_
  rcases m with _ | m
  · -- This draw reads the capped position, so it accepts.
    rw [Nat.add_zero] at reaches
    rw [top (reaches ▸ atCap)]
    simp only [↓reduceIte, Array.size_push]
    by_cases last : selected.size + 1 = size
    · exact .inl last
    refine .inr ⟨indices.size - 1, ?_, ?_⟩
    · rw [show i + 1 + (indices.size - 1) = i + indices.size by omega, Nat.add_mod_right]
      exact reaches
    · have split : size - selected.size - 1 = (size - (selected.size + 1) - 1) + 1 := by omega
      rw [split, Nat.succ_mul] at room
      omega
  · -- A later draw reads the capped position.
    have mono : (size - (selected.size + 1) - 1) * indices.size ≤
        (size - selected.size - 1) * indices.size :=
      Nat.mul_le_mul_right _ (by omega)
    cases accepted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨m, by rw [← reaches]; congr 1; omega, by omega⟩
    · simp only [↓reduceIte, Array.size_push]
      by_cases last : selected.size + 1 = size
      · exact .inl last
      exact .inr ⟨m, by rw [← reaches]; congr 1; omega, by omega⟩

/-- The search succeeds when one position of the order holds a candidate at the cap. -/
theorem balanceWeightedSearch_ok
    -- The candidates, their balances, the order, the seed, the size and the selection so far.
    {indices : Array ValidatorIndex} {balances : Array Gwei}
    {order : Nat → Nat} {seed : Bytes32} {size : Nat} {selected : Array ValidatorIndex}
    -- The selection holds at most `size` members.
    {bound : selected.size ≤ size}
    -- The next draw number is `i`, and `random` is its hash.
    {i : Nat} {random : { random // random = drawHash fork seed i }}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- Each balance that the order reads is at most the cap, so that no draw fails.
    (capped : ∀ j < indices.size, (balances.getD (order j) 0).toNat ≤ drawCap preset fork)
    -- A position `j` below the number of candidates.
    {j : Nat} (jLt : j < indices.size)
    -- The balance that the order reads at `j` is the cap.
    (atCap : (balances.getD (order j) 0).toNat = drawCap preset fork)
    -- The draw numbers left cover one pass for each member still to draw.
    (room : i + (size - selected.size) * indices.size < 2 ^ 64) :
    -- The search succeeds.
    ∃ out, balanceWeightedSearch preset fork indices balances order seed size selected bound i
      random = .ok out := by
  -- A candidate at the largest effective balance of the draw is always accepted.
  --
  -- With such a candidate, the draw fails only if it first runs out of 64-bit draw numbers.
  --
  -- The order visits every candidate once in each pass over them.
  --
  -- So each pass accepts at least one candidate.
  --
  -- The draw ends within as many passes as members.
  refine balanceWeightedSearch_ok_of_next fits capped jLt atCap _ rfl ?_
  by_cases full : selected.size = size
  · exact .inl full
  -- The capped position comes back within one pass, before the last pass ends.
  refine .inr ⟨(j + indices.size - i % indices.size) % indices.size, ?_, ?_⟩
  · have whole := Nat.mod_add_div i indices.size
    have below := Nat.mod_lt i (show 0 < indices.size by omega)
    rw [Nat.add_mod_mod, show i + (j + indices.size - i % indices.size) =
        j + indices.size + indices.size * (i / indices.size) by omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt jLt]
  · have within := Nat.mod_lt (j + indices.size - i % indices.size) (show 0 < indices.size by omega)
    have split : size - selected.size = (size - selected.size - 1) + 1 := by omega
    rw [split, Nat.succ_mul] at room
    omega

/-- A weighted selection succeeds when a candidate is at the cap and the draws suffice. -/
theorem computeBalanceWeightedSelection_ok
    -- A state, the candidates, the seed, the size, and whether the candidates are shuffled.
    {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {seed : Bytes32} {size : UInt64} {shuffleIndices : Bool}
    -- The draw bounds hold; their bound of 256 rounds is asked even without a shuffle.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- Each candidate names a validator whose effective balance is at most the cap.
    (known : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      validator.effectiveBalance.toNat ≤ drawCap preset fork)
    -- Some candidate names a validator whose effective balance is the cap.
    (full : ∃ index ∈ indices, ∃ validator, getValidator state index = .ok validator ∧
      validator.effectiveBalance.toNat = drawCap preset fork)
    -- At most `2^40` candidates keep the shuffle in range; it is asked without a shuffle too.
    (few : indices.size ≤ 2 ^ 40)
    -- The members times the candidates stay below `2^64`, one pass for each member.
    (room : size.toNat * indices.size < 2 ^ 64) :
    -- The selection succeeds.
    ∃ out, computeBalanceWeightedSelection state indices seed size shuffleIndices = .ok out := by
  obtain ⟨index, member, validator, found, atCap⟩ := full
  have nonempty : indices.size ≠ 0 := by
    have := Array.size_pos_of_mem member
    omega
  have small : indices.size < 2 ^ 64 := by omega
  unfold computeBalanceWeightedSelection
  simp only [nonempty, small, ↓reduceIte, bind, Except.bind]
  split
  · next err mapped =>
    refine absurd mapped (array_mapM_ne_error fun x mem => ?_)
    obtain ⟨v, read, _⟩ := known x mem
    exact ⟨_, by rw [read]; rfl⟩
  rename_i balances mapped
  obtain ⟨sizeEq, each⟩ := array_mapM_ok mapped
  -- The balance at each position is the effective balance of the validator there.
  have balanceAt : ∀ k (lt : k < indices.size) v, getValidator state indices[k] = .ok v →
      balances.getD k 0 = v.effectiveBalance := by
    intro k lt v read
    have step := each k lt (sizeEq ▸ lt)
    rw [read] at step
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizeEq ▸ lt), Option.getD_some]
    exact (Except.ok.inj step).symm
  have notLarge : ¬(shuffleIndices = true ∧ size ≠ 0 ∧ preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧
      2 ^ 40 < indices.size) := by omega
  have notMany : ¬(shuffleIndices = true ∧ size ≠ 0 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat) :=
    by have := fits.rounds; omega
  simp only [notLarge, notMany, ↓reduceIte]
  obtain ⟨p, pLt, pEq⟩ := Array.getElem_of_mem member
  -- Any order that permutes the positions reaches the validator at the cap.
  have search : ∀ order : Nat → Nat, (∀ k < indices.size, order k < indices.size) →
      (∃ j < indices.size, order j = p) →
      ∃ out, balanceWeightedSearch preset fork indices balances order seed size.toNat #[]
        (Nat.zero_le _) 0 ⟨drawHash fork seed 0, rfl⟩ = .ok out := by
    intro order inside ⟨j, jLt, reachesP⟩
    refine balanceWeightedSearch_ok fits (fun k kLt => ?_) jLt ?_ (by simpa using room)
    · obtain ⟨v, read, le⟩ := known _ (Array.getElem_mem (inside k kLt))
      rw [balanceAt _ (inside k kLt) v read]
      exact le
    · rw [reachesP, balanceAt p pLt validator (pEq ▸ found)]
      exact atCap
  cases shuffleIndices
  · exact search id (fun _ lt => lt) ⟨p, pLt, rfl⟩
  · exact search _ (fun _ lt => Shuffle.shuffledIndex_lt lt)
      ⟨_, Shuffle.unshuffledIndex_lt pLt, Shuffle.shuffledIndex_unshuffledIndex pLt⟩

/-! ## The draw on a state of another fork -/

/-- A draw reads the same bytes and compares the same products at two forks.

The two forks must be on the same side of Electra. -/
theorem proposerDrawAccepts_eq_of_electra_iff {fork' : Base.Fork}
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) :
    proposerDrawAccepts preset fork' = proposerDrawAccepts preset fork := by
  funext seed i balance
  simp only [proposerDrawAccepts, drawHash, drawsPerHash, drawAccepts, electra]

/-- The search of a balance-weighted selection is the same at two forks. -/
private theorem balanceWeightedSearch_eq_of_electra_iff
    -- A second fork.
    {fork' : Base.Fork}
    -- The two forks are on the same side of Electra.
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork)
    -- The candidates, their balances, the order of the positions, the seed and the size.
    (indices : Array ValidatorIndex)
    (balances : Array Gwei) (order : Nat → Nat) (seed : Bytes32) (size : Nat) :
    -- For each selection so far and draw number `i`, with `left` the numbers from `i` to `2^64`.
    ∀ left, ∀ {selected : Array ValidatorIndex} {bound : selected.size ≤ size} {i : Nat}
      -- The hash of draw `i` at each fork.
      (random' : { random // random = drawHash fork' seed i })
      (random : { random // random = drawHash fork seed i }), left = 2 ^ 64 - i →
      -- The search gives the same result at both forks.
      balanceWeightedSearch preset fork' indices balances order seed size selected bound i
          random' =
        balanceWeightedSearch preset fork indices balances order seed size selected bound i
          random := by
  have hash : drawHash fork' = drawHash fork := by
    funext seed i
    simp only [drawHash, drawsPerHash, electra]
  have accepts : drawAccepts preset fork' = drawAccepts preset fork := by
    funext random i balance
    simp only [drawAccepts, electra]
  intro left
  induction left using Nat.strongRecOn with
  | _ left ih =>
  intro selected bound i random' random leftEq
  rw [balanceWeightedSearch, balanceWeightedSearch]
  by_cases full : selected.size = size
  · rw [dite_eq_left full, dite_eq_left full]
  rw [dite_eq_right full, dite_eq_right full]
  obtain ⟨random', rfl⟩ := random'
  obtain ⟨random, rfl⟩ := random
  dsimp only
  rw [show drawAccepts preset fork' (drawHash fork' seed i) =
    drawAccepts preset fork (drawHash fork seed i) by rw [hash, accepts]]
  cases drawAccepts preset fork (drawHash fork seed i) i
    (balances.getD (order (i % indices.size)) 0) with
  | error e => simp only [bind, Except.bind]
  | ok accepted =>
    simp only [bind, Except.bind]
    by_cases iLt : i + 1 < 2 ^ 64
    · simp only [iLt, ↓reduceIte]
      exact ih _ (leftEq ▸ Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self i)) _ _ rfl
    · simp only [iLt, ↓reduceIte]

/-- A balance-weighted selection is the same on two states that read the same effective balances.

Each read returns the same balance or the same error.

The two forks must be on the same side of Electra. -/
theorem computeBalanceWeightedSelection_eq_of_reads {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (reads : ∀ index : ValidatorIndex,
      (do return (← getValidator other index).effectiveBalance : Except AccessorError Gwei) =
        (do return (← getValidator state index).effectiveBalance : Except AccessorError Gwei))
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (indices : Array ValidatorIndex)
    (seed : Bytes32) (size : UInt64) (shuffleIndices : Bool) :
    computeBalanceWeightedSelection other indices seed size shuffleIndices =
      computeBalanceWeightedSelection state indices seed size shuffleIndices := by
  have search : ∀ (balances : Array Gwei) (order : Nat → Nat),
      balanceWeightedSearch preset fork' indices balances order seed size.toNat #[]
          (Nat.zero_le _) 0 ⟨drawHash fork' seed 0, rfl⟩ =
        balanceWeightedSearch preset fork indices balances order seed size.toNat #[]
          (Nat.zero_le _) 0 ⟨drawHash fork seed 0, rfl⟩ := fun balances order =>
    balanceWeightedSearch_eq_of_electra_iff electra indices balances order seed _ _ _ _ rfl
  unfold computeBalanceWeightedSelection
  rw [funext reads]
  simp only [search]

/-- A balance-weighted selection is the same on two states with the same validators.

The two forks must be on the same side of Electra. -/
theorem computeBalanceWeightedSelection_eq_of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (validators : other.validators.data = state.validators.data)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (indices : Array ValidatorIndex)
    (seed : Bytes32) (size : UInt64) (shuffleIndices : Bool) :
    computeBalanceWeightedSelection other indices seed size shuffleIndices =
      computeBalanceWeightedSelection state indices seed size shuffleIndices :=
  computeBalanceWeightedSelection_eq_of_reads (fun _ => by simp only [getValidator, validators])
    electra indices seed size shuffleIndices

/-- Two states with the same mixes have the same seed for each epoch and domain. -/
theorem getSeed_eq_of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements) (epoch : Epoch)
    (domain : DomainType) :
    getSeed other epoch domain = getSeed state epoch domain := by
  simp only [getSeed, getRandaoMix, mixes]

/-- Two states with the same validators have the same active validators in each epoch. -/
theorem getActiveValidatorIndices_eq_of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (validators : other.validators.data = state.validators.data) (epoch : Epoch) :
    getActiveValidatorIndices other epoch = getActiveValidatorIndices state epoch := by
  simp only [getActiveValidatorIndices, validators]

/-- Two states with the same slot, validators and mixes draw the same next sync committee indices.

The two forks must be on the same side of Electra. -/
theorem getNextSyncCommitteeIndices_eq_of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (slot : other.slot = state.slot) (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) :
    getNextSyncCommitteeIndices other = getNextSyncCommitteeIndices state := by
  have checked : ∀ epoch : Epoch, getActiveValidatorIndicesChecked other epoch =
      getActiveValidatorIndicesChecked state epoch := fun _ => by
    simp only [getActiveValidatorIndicesChecked, validators]
  simp only [getNextSyncCommitteeIndices, getCurrentEpoch, slot, getSeed_eq_of_eq mixes, checked,
    computeBalanceWeightedSelection_eq_of_eq validators electra]

/-- Two states with the same slot, validators and mixes draw the same next sync committee.

The two forks must be on the same side of Electra. -/
theorem getNextSyncCommittee_eq_of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'}
    (slot : other.slot = state.slot) (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) :
    getNextSyncCommittee other = getNextSyncCommittee state := by
  simp only [getNextSyncCommittee, getNextSyncCommitteeIndices_eq_of_eq slot validators mixes
    electra, getValidator, validators]

/-! ## The draw of a sync committee ends -/

/-- The draw of a sync committee for an epoch ends, at the seed of that epoch.

A validator at the cap of the draw makes it end.

In the random oracle model, with at least one candidate, the search ends with high probability.

That is a bound on a probability, not a fact about the hash, so a run assumes the end. -/
def SyncDrawEnds (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ seed, getSeed state epoch DOMAIN_SYNC_COMMITTEE = .ok seed →
    -- The draw is the balance-weighted selection among the validators active in that epoch.
    ∃ indices, computeBalanceWeightedSelection state
      (getActiveValidatorIndices state epoch).toArray seed preset.SYNC_COMMITTEE_SIZE true =
        .ok indices

/-- The draw of a sync committee ends when a validator active in its epoch is at the cap. -/
theorem SyncDrawEnds.of_atCap
    -- A state and an epoch.
    {state : BeaconState preset fork} {epoch : Epoch}
    -- The products of the draw fit in 64 bits, and the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (fits : DrawFits preset fork)
    -- No effective balance is above the cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork)
    -- A validator active in the epoch is at the cap.
    (full : ∃ validator ∈ state.validators.data, isActiveValidator validator epoch ∧
      validator.effectiveBalance.toNat = drawCap preset fork)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The committee size times the number of validators is below `2^64`.
    (room : preset.SYNC_COMMITTEE_SIZE.toNat * state.validators.data.size < 2 ^ 64) :
    -- The draw of the sync committee for the epoch ends.
    SyncDrawEnds state epoch := by
  intro seed _
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega) epoch
  have lengthLe := length_getActiveValidatorIndices_le state epoch
  exact computeBalanceWeightedSelection_ok (state := state)
    (indices := (getActiveValidatorIndices state epoch).toArray)
    (seed := seed) (size := preset.SYNC_COMMITTEE_SIZE) (shuffleIndices := true) fits
    (fun index member => by
      obtain ⟨validator, read, _⟩ :=
        (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (List.mem_toArray.mp member)
      exact ⟨validator, by unfold getValidator; rw [read],
        capped validator (Array.mem_of_getElem? read)⟩)
    (by
      obtain ⟨validator, member, active, atCap⟩ := full
      obtain ⟨position, inside, rfl⟩ := Array.getElem_of_mem member
      have positionNat : (UInt64.ofNat position).toNat = position :=
        UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
      have read : state.validators.data[(UInt64.ofNat position).toNat]? =
          some state.validators.data[position] := by
        rw [positionNat, Array.getElem?_eq_getElem inside]
      exact ⟨UInt64.ofNat position, List.mem_toArray.mpr
        ((mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mpr ⟨_, read, active⟩),
        _, by unfold getValidator; rw [read], atCap⟩)
    (by simp only [List.size_toArray]; omega)
    (by
      simp only [List.size_toArray]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ lengthLe) room)

/-- The draw of a sync committee still ends on a state with the same validators and mixes.

The two forks must be on the same side of Electra. -/
theorem SyncDrawEnds.of_eq {fork' : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset fork'} {epoch : Epoch}
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements)
    (electra : .pectra ≤ fork' ↔ .pectra ≤ fork) (ends : SyncDrawEnds state epoch) :
    SyncDrawEnds other epoch := by
  intro seed seedOk
  rw [getSeed_eq_of_eq mixes] at seedOk
  rw [getActiveValidatorIndices_eq_of_eq validators,
    computeBalanceWeightedSelection_eq_of_eq validators electra]
  exact ends seed seedOk

/-- The indices of the next sync committee are drawn under the bounds of the update.

The draw must end. -/
private theorem getNextSyncCommitteeIndices_ok {state : BeaconState preset fork}
    (epochRoom : (getCurrentEpoch state).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (few : state.validators.data.size ≤ 2 ^ 40)
    (ends : SyncDrawEnds state (getCurrentEpoch state + 1)) :
    ∃ indices, getNextSyncCommitteeIndices state = .ok indices := by
  have oneNat : (1 : UInt64).toNat = 1 := rfl
  have sumFits : (getCurrentEpoch state).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    rw [oneNat]; omega
  have epochNat := Uint64.toNat_add_of_lt sumFits
  rw [oneNat] at epochNat
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) (epoch := getCurrentEpoch state + 1)
    DOMAIN_SYNC_COMMITTEE (by rw [epochNat]; omega) lookahead
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega)
    (getCurrentEpoch state + 1)
  obtain ⟨out, selected⟩ := ends seed seedOk
  refine ⟨out, ?_⟩
  simp only [getNextSyncCommitteeIndices, liftArith, Uint64.addChecked_of_lt sumFits, seedOk,
    checked, selected, bind, Except.bind, Except.mapError]

/-- The aggregate of a nonempty list of valid keys exists. -/
private theorem aggregatePubkeys_ok {pubkeys : Array Cryptography.Bls.BLSPubkey}
    (nonempty : pubkeys.size ≠ 0)
    (valid : ∀ pubkey ∈ pubkeys,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint pubkey.bytes = .ok point) :
    ∃ aggregate, aggregatePubkeys pubkeys = .ok aggregate := by
  obtain ⟨sum, folded⟩ : ∃ sum, pubkeys.zipIdx.foldlM Cryptography.Bls.Signatures.addPubkeyPoint
      Cryptography.Bls.G1.zero = .ok sum := by
    rw [← Array.foldlM_toList]
    refine foldlM_exists_ok_of_invariant (fun _ => True) (fun acc entry member _ => ?_) _ trivial
    have read := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp member)
    obtain ⟨point, checked⟩ := valid entry.1 (Array.mem_of_getElem? read)
    exact ⟨acc.add point, by
      simp [Cryptography.Bls.Signatures.addPubkeyPoint, checked, pure, Except.pure], trivial⟩
  have notEmpty : pubkeys.isEmpty = false := by simpa using nonempty
  refine ⟨Cryptography.Bls.Signatures.pointToPubkey sum, ?_⟩
  simp only [aggregatePubkeys, Cryptography.Bls.Signatures.ethAggregatePubkeys,
    Cryptography.Bls.Signatures.aggregatePubkeyPoint, notEmpty, folded, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- The next sync committee is drawn and aggregated under the bounds of the draw. -/
theorem getNextSyncCommittee_ok
    -- A state.
    {state : BeaconState preset fork}
    -- The epoch after the current one, plus the length of the history of mixes, is below `2^64`.
    (epochRoom : (getCurrentEpoch state).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The committee aggregates the keys of its members, which must all be valid.
    (keys : ∀ validator ∈ state.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The draw for the next epoch ends: an assumption, not a bound.
    (ends : SyncDrawEnds state (getCurrentEpoch state + 1))
    -- The committee is not empty.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0) :
    -- The next sync committee is computed.
    ∃ committee, getNextSyncCommittee state = .ok committee := by
  obtain ⟨indices, drawn⟩ := getNextSyncCommitteeIndices_ok epochRoom lookahead few ends
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega)
    (getCurrentEpoch state + 1)
  -- Each drawn member is active next epoch, so it names a validator of the registry.
  have each : ∀ i : Fin preset.SYNC_COMMITTEE_SIZE.toNat, ∃ validator,
      state.validators.data[indices[i].toNat]? = some validator := by
    intro i
    have active := mem_getNextSyncCommitteeIndices drawn indices[i]
      (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt))
    obtain ⟨validator, read, _⟩ :=
      (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp active
    exact ⟨validator, read⟩
  let chosen := fun i => Classical.choose (each i)
  have chosenRead : ∀ i, state.validators.data[indices[i].toNat]? = some (chosen i) :=
    fun i => Classical.choose_spec (each i)
  let pubkeys : Vector Cryptography.Bls.BLSPubkey preset.SYNC_COMMITTEE_SIZE.toNat :=
    Vector.ofFn fun i => (chosen i).pubkey
  obtain ⟨aggregate, aggregated⟩ := aggregatePubkeys_ok (pubkeys := pubkeys.toArray)
    (by
      have nonzero : preset.SYNC_COMMITTEE_SIZE.toNat ≠ 0 := fun zero =>
        members (UInt64.toNat_inj.mp (by rw [zero]; rfl))
      simpa using nonzero)
    (by
      intro pubkey member
      obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp (by simpa [pubkeys] using member)
      exact keys (chosen i) (Array.mem_of_getElem? (chosenRead i)))
  refine ⟨⟨pubkeys, aggregate⟩, getNextSyncCommittee_eq_ok_iff.mpr
    ⟨indices, drawn, fun i => ⟨chosen i, ?_, by simp [pubkeys]⟩, aggregated⟩⟩
  unfold getValidator
  rw [chosenRead i]

/-- The assumptions under which the sync committee of the next period can be drawn from a state.

Every key of the registry passes key validation, as each deposit checked.

The registry holds at most `2^40` validators.

The draw for the next epoch ends: an assumption, not a bound. -/
structure SyncDrawable (state : BeaconState preset fork) : Prop where
  /-- Every key of the registry passes key validation. -/
  keys : ∀ validator ∈ state.validators.data,
    ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point
  /-- The registry holds at most `2^40` validators. -/
  few : state.validators.data.size ≤ 2 ^ 40
  /-- The draw for the next epoch ends. -/
  ends : SyncDrawEnds state (getCurrentEpoch state + 1)

/-- From Altair, the sync committee update succeeds under bounds on the state. -/
theorem processSyncCommitteeUpdates_ok
    -- The fork is Altair or later, and a state.
    (altair : .altair ≤ fork ∧ fork < .pq) {state : BeaconState preset fork}
    -- The next epoch plus the length of the history of mixes is below `2^64`, even without a draw.
    (epochRoom : (getCurrentEpoch state).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The committee is not empty, since the keys of an empty one have no aggregate.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- When the next epoch starts a period, the only time it draws, the state allows the draw.
    (drawable : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      SyncDrawable state) :
    -- The update succeeds.
    ∃ after, processSyncCommitteeUpdates state altair = .ok after := by
  have sumFits : (getCurrentEpoch state).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    change _ + 1 < _
    omega
  unfold processSyncCommitteeUpdates
  simp only [liftAccessor, liftArith, Uint64.addChecked_of_lt sumFits, bind, Except.bind,
    Except.mapError, pure, Except.pure]
  split
  · next boundary =>
    obtain ⟨keys, few, ends⟩ := drawable boundary
    -- The committee is drawn from a state that differs only in its current committee.
    obtain ⟨committee, drawn⟩ := getNextSyncCommittee_ok
      (state := { state with currentSyncCommittee := fun _ => state.nextSyncCommittee altair })
      epochRoom lookahead keys few (ends.of_eq rfl rfl Iff.rfl) members
    simp only [drawn]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end EthLib.Consensus
