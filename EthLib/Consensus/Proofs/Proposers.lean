module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proposers

/-!
# Proofs: the proposers of an epoch

The proposer of a slot is one of the candidates it is drawn from.

The candidates of an epoch are among its active validators, so each proposer names one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The proposer of a slot is one of its candidates. -/
theorem mem_of_computeSlotProposer {indices : Array ValidatorIndex} {seed : Bytes32}
    {proposer : ValidatorIndex} (computed : computeSlotProposer state indices seed = .ok proposer) :
    proposer ∈ indices := by
  unfold computeSlotProposer at computed
  split at computed
  · obtain ⟨selected, chosen, rest⟩ := bind_ok_iff.mp computed
    cases rest
    exact mem_of_computeBalanceWeightedSelection chosen _ (by simp)
  · exact mem_of_computeProposerIndex computed

/-- Each proposer of an epoch is one of the candidates. -/
theorem mem_of_computeProposerIndices {epoch : Epoch} {seed : Bytes32}
    {indices : Array ValidatorIndex}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (computed : computeProposerIndices state epoch seed indices = .ok proposers) :
    ∀ proposer ∈ proposers.toList, proposer ∈ indices := by
  unfold computeProposerIndices at computed
  obtain ⟨start, -, drawn⟩ := bind_ok_iff.mp computed
  intro proposer member
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  have entry := vector_mapM_ok_getElem drawn (i := i) (by simpa using inside)
  obtain ⟨slot, -, slotProposer⟩ := bind_ok_iff.mp entry
  simpa using mem_of_computeSlotProposer slotProposer

/-- Each candidate to propose belongs to the supplied list. -/
theorem mem_of_mem_proposerCandidates {state : BeaconState preset fork}
    {active : Array ValidatorIndex} {index : ValidatorIndex}
    (member : index ∈ proposerCandidates state active) : index ∈ active := by
  unfold proposerCandidates at member
  split at member
  · exact (Array.mem_filter.mp member).1
  · exact member

/-- From Gloas, a candidate from a list of registry positions names an unslashed validator. -/
theorem proposerCandidates_spec (gloas : .glamsterdam ≤ fork) {active : Array ValidatorIndex}
    (present : ∀ index ∈ active, index.toNat < state.validators.data.size)
    {index : ValidatorIndex} (member : index ∈ proposerCandidates state active) :
    ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      validator.slashed = false := by
  simp only [proposerCandidates, gloas, ↓reduceIte, Array.mem_filter] at member
  obtain ⟨listed, kept⟩ := member
  have found := Array.getElem?_eq_getElem (present index listed)
  rw [found] at kept
  exact ⟨_, found, by simpa using kept⟩

/-- From Electra, the proposer draw of every fork is the draw on two random bytes. -/
theorem proposerDrawAccepts_of_pectra {fork' : Base.Fork} (electra : .pectra ≤ fork)
    (electra' : .pectra ≤ fork') (seed : Bytes32) (i : Nat) (balance : Gwei) :
    proposerDrawAccepts preset fork seed i balance
      = proposerDrawAccepts preset fork' seed i balance := by
  simp only
    [proposerDrawAccepts, drawAccepts, drawHash, drawsPerHash, electra, electra', ↓reduceIte]

/-- A selection of one candidate that succeeds draws the proposer that the proposer search draws. -/
theorem proposerSearch_of_balanceWeightedSearch
    {validators : Array Validator} {indices : Array ValidatorIndex} {balances : Array Gwei}
    -- The candidates are not empty.
    {order : Nat → Nat} {seed : Bytes32} (nonempty : 0 < indices.size)
    -- The order maps each place below the count of candidates to a candidate position.
    (positions : ∀ place < indices.size, order place < indices.size)
    -- Each candidate names a validator, whose effective balance the selection reads.
    (weights : ∀ k (lt : k < indices.size), ∃ validator,
      validators[indices[k].toNat]? = some validator ∧
        balances.getD k 0 = validator.effectiveBalance) :
    -- Take a search for one validator that starts from no validator, at draw `i`.
    ∀ {bound : (#[] : Array ValidatorIndex).size ≤ 1} {i : Nat}
      {random : { random // random = drawHash fork seed i }} {result : Vector ValidatorIndex 1},
      -- The selection returns `result`.
      balanceWeightedSearch preset fork indices balances order seed 1 #[] bound i random =
          .ok result →
        -- The proposer search, in the same order from draw `i`, draws that candidate.
        proposerSearch preset fork validators indices order seed i = .ok result[0] := by
  intro bound i random result found
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing i random with
  | _ left ih =>
    unfold balanceWeightedSearch at found
    -- The carried hash is the hash of the block of the draw, so the draw is the proposer draw.
    have carried : drawAccepts preset fork random.1 i =
        proposerDrawAccepts preset fork seed i := by
      rw [random.2]
      rfl
    split at found
    · simp at *
    simp only [bind, Except.bind] at found
    have inside := positions _ (Nat.mod_lt i nonempty)
    obtain ⟨validator, registered, weight⟩ := weights _ inside
    have candidate : indices.getD (order (i % indices.size)) 0 =
        indices[order (i % indices.size)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem inside, Option.getD_some]
    rw [weight, carried] at found
    rw [proposerSearch, candidate, registered]
    simp only [bind, Except.bind]
    cases draw : proposerDrawAccepts preset fork seed i validator.effectiveBalance with
    | error e => simp [draw] at found
    | ok accepted =>
      simp only [draw] at found ⊢
      split at found
      · rename_i next
        cases accepted
        · simp only [Bool.false_eq_true, ↓reduceIte] at found ⊢
          simp only [next, ↓reduceDIte]
          exact ih (2 ^ 64 - (i + 1)) (by omega) found rfl
        · simp only [↓reduceIte] at found ⊢
          unfold balanceWeightedSearch at found
          simp only [Array.size_push, Array.size_empty, Nat.zero_add, ↓reduceDIte] at found
          cases found
          rfl
      · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at found

/-- A selection of one proposer that succeeds draws the proposer of the draw at the same fork.

So the Gloas proposer of a slot is the one that the Fulu rule draws from the same candidates. -/
theorem computeProposerIndex_of_computeBalanceWeightedSelection
    {indices : Array ValidatorIndex} {seed : Bytes32} {selected : Vector ValidatorIndex 1}
    (computed : computeBalanceWeightedSelection state indices seed 1 true = .ok selected) :
    computeProposerIndex state indices seed = .ok selected[0] := by
  unfold computeBalanceWeightedSelection at computed
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
  by_cases fits : indices.size < 2 ^ 64
  · simp only [empty, fits, ↓reduceIte, bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i balances read
    split at computed
    · cases computed
    rename_i guard
    have small : ¬(preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size) :=
      fun large => guard (by simp [large])
    split at computed
    · cases computed
    rename_i roundsGuard
    have rounds : ¬256 < preset.SHUFFLE_ROUND_COUNT.toNat := fun many =>
      roundsGuard (by simp [many])
    have onList := congrArg (Array.toList <$> ·) read
    rw [Array.toList_mapM] at onList
    change _ = Except.ok balances.toList at onList
    have sizes : balances.size = indices.size := by
      simpa using mapM_ok_length onList
    -- Both read the shuffled position of each draw, from the same pivots.
    unfold computeProposerIndex
    simp only [empty, fits, small, rounds, ↓reduceIte]
    refine proposerSearch_of_balanceWeightedSearch (Nat.pos_of_ne_zero empty)
      (fun place lt => Shuffle.shuffledIndex_lt lt) (fun k lt => ?_) computed
    · have entry := mapM_ok_getElem onList k (by simpa using lt)
      simp only [Array.getElem_toList] at entry
      cases found : getValidator state indices[k] with
      | error e => simp [found] at entry
      | ok validator =>
        simp only [found, Except.ok.injEq] at entry
        refine ⟨validator, ?_, ?_⟩
        · unfold getValidator at found
          split at found <;> simp_all
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
            Option.getD_some]
          simpa using entry.symm
  · simp [empty, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed

/-- From Gloas, each proposer of an epoch is active in it and names an unslashed validator. -/
theorem getBeaconProposerIndices_spec (gloas : .glamsterdam ≤ fork) {epoch : Epoch}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (computed : getBeaconProposerIndices state epoch = .ok proposers) :
    ∀ proposer ∈ proposers.toList, proposer ∈ getActiveValidatorIndices state epoch ∧
      ∃ validator, state.validators.data[proposer.toNat]? = some validator ∧
        validator.slashed = false := by
  obtain ⟨active, checked, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seed, -, drawn⟩ := bind_ok_iff.mp computed
  rw [getActiveValidatorIndicesChecked_ok checked] at drawn
  intro proposer member
  have candidate := mem_of_computeProposerIndices drawn proposer member
  refine ⟨List.mem_toArray.mp (mem_of_mem_proposerCandidates candidate), ?_⟩
  exact proposerCandidates_spec gloas
    (fun _ inside => lt_size_of_mem_getActiveValidatorIndices (List.mem_toArray.mp inside))
    candidate

/-- Each proposer of an epoch names a validator of the registry that is active in that epoch. -/
theorem getBeaconProposerIndices_active {epoch : Epoch}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (computed : getBeaconProposerIndices state epoch = .ok proposers) :
    ∀ proposer ∈ proposers.toList, ∃ validator,
      state.validators.data[proposer.toNat]? = some validator ∧
        isActiveValidator validator epoch = true := by
  obtain ⟨active, checked, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seed, -, drawn⟩ := bind_ok_iff.mp computed
  intro proposer member
  exact (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (List.mem_toArray.mp
    (mem_of_mem_proposerCandidates (mem_of_computeProposerIndices drawn proposer member)))

/-- The initial lookahead lists the draws of this epoch and the next ones of the seed lookahead. -/
theorem initializeProposerLookahead_eq_ok_iff
    {lookahead : Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)} :
    -- The initial lookahead is `lookahead`.
    initializeProposerLookahead state = .ok lookahead ↔
      -- Some draws, one per epoch from the current one to the end of the seed lookahead.
      ∃ epochs : Vector (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat)
          (preset.MIN_SEED_LOOKAHEAD.toNat + 1),
        -- The epoch at each offset from the current one fits in 64 bits.
        (∀ offset (inside : offset < preset.MIN_SEED_LOOKAHEAD.toNat + 1),
          ∃ epoch : Epoch, epoch.toNat = (getCurrentEpoch state).toNat + offset ∧
            -- The draw of that epoch succeeds and gives the draw at the offset.
            getBeaconProposerIndices state epoch = .ok epochs[offset]) ∧
        -- The lookahead is the draws in the order of their epochs.
        epochs.flatten = lookahead := by
  -- Read the vector of draws one epoch at a time.
  simp only [initializeProposerLookahead, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, vector_mapM_eq_ok_iff, Vector.getElem_range, liftArith, mapError_ok_iff]
  refine exists_congr fun epochs => and_congr_left' ?_
  refine forall_congr' fun offset => forall_congr' fun inside => ?_
  -- Each offset fits in 64 bits because the seed lookahead does.
  have small : offset < 2 ^ 64 := by
    have := preset.MIN_SEED_LOOKAHEAD.toNat_lt
    omega
  refine exists_congr fun epoch => and_congr_left' ?_
  -- The epoch itself witnesses that the sum fits in 64 bits.
  rw [Uint64.addChecked_ok_iff, Uint64.toNat_toUInt64 small]
  exact ⟨And.right, fun eq => ⟨eq ▸ epoch.toNat_lt, eq⟩⟩

/-- The initial lookahead holds each epoch's proposers in the order of their draw. -/
theorem initializeProposerLookahead_getElem? {lookahead : Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)}
    -- The initial lookahead is `lookahead`.
    (computed : initializeProposerLookahead state = .ok lookahead) {offset : Nat}
    -- The offset is at most the seed lookahead.
    (covered : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- The epoch `offset` epochs after the current one fits in 64 bits.
    ∃ epoch proposers, epoch.toNat = (getCurrentEpoch state).toNat + offset ∧
      -- The draw of that epoch gives `proposers`.
      getBeaconProposerIndices state epoch = .ok proposers ∧
      -- Entry `position` of the draw sits at `offset * SLOTS_PER_EPOCH + position`.
      ∀ (position : Nat) (inside : position < preset.SLOTS_PER_EPOCH.toNat),
        lookahead[offset * preset.SLOTS_PER_EPOCH.toNat + position]? =
          some proposers[position] := by
  obtain ⟨epochs, each, rfl⟩ := initializeProposerLookahead_eq_ok_iff.mp computed
  obtain ⟨epoch, counted, drawn⟩ := each offset (Nat.lt_succ_of_le covered)
  refine ⟨epoch, _, counted, drawn, fun position inside => ?_⟩
  have room : offset * preset.SLOTS_PER_EPOCH.toNat + position <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat covered
    omega
  -- Division recovers the epoch offset and the remainder gives the position in that epoch.
  rw [Vector.getElem?_eq_getElem room, Vector.getElem_flatten]
  have pos := Nat.zero_lt_of_lt inside
  simp only [Nat.mul_comm offset, Nat.mul_add_div pos, Nat.div_eq_of_lt inside,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]

/-- Each entry of a lookahead drawn from a state is a proposer that the state draws for its epoch.

Entry `k` belongs to the epoch that is `k / SLOTS_PER_EPOCH` epochs after the current one. -/
theorem initializeProposerLookahead_drawn {lookahead : Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)}
    (computed : initializeProposerLookahead state = .ok lookahead) (k : Nat)
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) :
    ∃ epoch proposers, epoch.toNat =
        (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat ∧
      getBeaconProposerIndices state epoch = .ok proposers ∧ lookahead[k] ∈ proposers.toList := by
  obtain ⟨epochs, each, rfl⟩ := initializeProposerLookahead_eq_ok_iff.mp computed
  have div : k / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  obtain ⟨epoch, counted, drawn⟩ := each _ div
  refine ⟨epoch, _, counted, drawn, ?_⟩
  simp [Vector.getElem_flatten]

/-- Moving the lookahead shifts every proposer back by one epoch. -/
theorem processProposerLookahead_spec
    -- The fork is Fulu or later.
    {fulu : .fusaka ≤ fork}
    -- Moving the lookahead takes `state` to `after`.
    {after : BeaconState preset fork} (computed : processProposerLookahead state fulu = .ok after) :
    -- The epoch after the seed lookahead fits in 64 bits.
    ∃ epoch last, epoch.toNat =
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      -- The draw of that epoch gives the proposers `last`.
      getBeaconProposerIndices state epoch = .ok last ∧
      -- Each position holds the old proposer one epoch later, while the old lookahead reaches it.
      ∀ (position : Nat) (inside : position < _),
        (after.proposerLookahead fulu)[position]'inside =
          if kept : position + preset.SLOTS_PER_EPOCH.toNat <
              (state.proposerLookahead fulu).size then
            (state.proposerLookahead fulu)[position + preset.SLOTS_PER_EPOCH.toNat]
          -- The last epoch holds the proposers `last`.
          else last[position + preset.SLOTS_PER_EPOCH.toNat -
            (state.proposerLookahead fulu).size]'(by simp only [Vector.size] at kept ⊢; omega) := by
  unfold processProposerLookahead at computed
  obtain ⟨epoch, counted, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨last, drawn, kept⟩ := bind_ok_iff.mp rest
  simp only [liftArith, mapError_ok_iff, bind_ok_iff, addChecked_ok_iff] at counted
  obtain ⟨middle, ⟨_, first⟩, _, second⟩ := counted
  have one : (1 : UInt64).toNat = 1 := rfl
  refine ⟨epoch, last, by omega, drawn, fun position inside => ?_⟩
  cases kept
  simp

/-- The proposers that a state draws for an epoch depend only on its validators and RANDAO mixes. -/
theorem getBeaconProposerIndices_eq_of_eq {other : BeaconState preset fork} (epoch : Epoch)
    (validators : other.validators.data = state.validators.data)
    (mixes : other.randaoMixes.elements = state.randaoMixes.elements) :
    getBeaconProposerIndices other epoch = getBeaconProposerIndices state epoch := by
  unfold getBeaconProposerIndices getActiveValidatorIndicesChecked getSeed getRandaoMix
    computeProposerIndices computeSlotProposer computeProposerIndex
    computeBalanceWeightedSelection getValidator proposerCandidates
  simp only [validators, mixes]

end EthLib.Consensus
