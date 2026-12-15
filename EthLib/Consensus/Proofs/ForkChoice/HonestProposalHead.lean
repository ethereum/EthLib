module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: a timely honest block heads an honest store

Take an honest proposal at the start of a slot.

A store that takes it on its head, before the attestations are due, boosts it for the slot.

While the votes against it weigh less than the boost, it is the head of that store.

From Gloas the head is a node of the block, when the boost applies and the parent's payload agrees.

The network model is §2 of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).
-/

@[expose] public section

namespace EthLib.Consensus.Store

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset}

/-- The block handler keeps the boost, or gives it to the block when the clock is in its slot. -/
theorem onBlock_proposerBoostRoot_cases {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {after : Store preset} (added : store.onBlock config checks sources signed = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨
      (after.blocks[after.proposerBoostRoot]? = some ⟨fork, signed.message⟩ ∧
        store.getCurrentSlot config = .ok signed.message.slot) := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact .inl rfl
    have held := (onBlock_new root known added).2.1
    simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    unfold addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨_, _, -, -, read, -, voted, vote, recorded, record, boosted, boost, final⟩ := added
    rw [computePulledUpTip_boost final, updateCheckpoints_boost]
    obtain ⟨_, _, rfl⟩ := recordBlockPtcVotes_onlyPtcVotes vote
    -- The record reads the clock of the store, and the boost update reads the record.
    obtain ⟨block, now, elapsed, limit, found, nowOk, -, -, timely⟩ :=
      recordBlockTimeliness_blockTimeliness record
    have kept := recordBlockTimeliness_boost record
    simp only [getElem?_insert_root, ↓reduceIte, Option.some.injEq] at found
    subst found
    unfold updateProposerBoostRoot at boost
    rw [timely] at boost
    simp only [bind_ok_iff, pure_bind] at boost
    obtain ⟨epoch, epochOk, headRoot, headRootOk, blockDependent, blockDependentOk, boost⟩ := boost
    split at boost
    · -- The block takes the boost only when it is timely, so the clock is in its slot.
      rename_i taken
      simp only [pure, Except.pure, Except.ok.injEq] at boost
      subst boost
      refine .inr ⟨held, ?_⟩
      have same : now = signed.message.slot := (of_decide_eq_true taken.1).1
      rw [← same, ← nowOk]
      rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at boost
      subst boost
      exact .inl kept

/-- A nonzero boost names a held block of the current slot, in a store with a forward clock. -/
theorem ForwardReachable.proposerBoostRoot_current
    (forward : ForwardReachable config anchorState anchorBlock store)
    (boosted : store.proposerBoostRoot ≠ Vector.replicate 32 0) :
    ∃ block, store.blocks[store.proposerBoostRoot]? = some block ∧
      store.getCurrentSlot config = .ok block.slot := by
  -- A move that keeps the boost, the blocks and the clock keeps the fact.
  have frame {store after : Store preset}
      (boost : after.proposerBoostRoot = store.proposerBoostRoot)
      (blocks : after.blocks = store.blocks) (clock : SameClock store after)
      (holds : store.proposerBoostRoot ≠ Vector.replicate 32 0 → ∃ block,
        store.blocks[store.proposerBoostRoot]? = some block ∧
          store.getCurrentSlot config = .ok block.slot)
      (boosted : after.proposerBoostRoot ≠ Vector.replicate 32 0) :
      ∃ block, after.blocks[after.proposerBoostRoot]? = some block ∧
        after.getCurrentSlot config = .ok block.slot := by
    rw [boost, blocks, clock.getCurrentSlot]
    exact holds (boost ▸ boosted)
  induction forward with
  | anchor made =>
    -- The anchor store holds no boost.
    obtain ⟨_, _, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    exact absurd rfl boosted
  | @tick prior _ _ _ forward ticked holds =>
    -- A tick reads the slot of the clock first.
    obtain ⟨old, oldOk⟩ : ∃ old, prior.getCurrentSlot config = .ok old := by
      obtain ⟨_, _, -, caughtOk, -⟩ := onTick_ok ticked
      rw [tickToSlot.eq_1, bind_ok_iff] at caughtOk
      obtain ⟨old, oldOk, -⟩ := caughtOk
      exact ⟨old, oldOk⟩
    -- Each tick in one slot keeps the boost and the blocks, and a tick to a new slot drops it.
    obtain ⟨now, nowOk, -, kept⟩ := onTick_slot_induction
      (P := fun t slot => t.proposerBoostRoot ≠ Vector.replicate 32 0 →
        ∃ block, t.blocks[t.proposerBoostRoot]? = some block ∧ block.slot = slot)
      (fun {s t time old new} sOk tOk _ _ holds step => by
        intro boosted
        have blocks := (onTickPerSlot_frame step).2.2.2.1
        have clock := onTickPerSlot_frame step
        unfold onTickPerSlot at step
        simp only [bind_ok_iff] at step
        obtain ⟨previous, previousOk, current, currentOk, step⟩ := step
        rw [sOk, Except.ok.injEq] at previousOk
        subst previousOk
        -- The slot read after the time moves is the slot of the store after the tick.
        have sameSlot : t.getCurrentSlot config = .ok current := by
          rw [← currentOk]
          unfold Store.getCurrentSlot
          rw [clock.1, clock.2.1]
        rw [tOk, Except.ok.injEq] at sameSlot
        subst sameSlot
        obtain ⟨_, -, step⟩ := step
        split at step <;> simp only [pure, Except.pure, Except.ok.injEq] at step <;> subst step
        · -- A tick to a new slot drops the boost.
          rename_i moved
          simp [updateCheckpoints_boost, moved.1] at boosted
        · by_cases moved : old < new
          · simp [moved] at boosted
          · -- A tick in the slot keeps the boost and the blocks.
            simp only [moved, ↓reduceIte] at boosted ⊢
            obtain ⟨block, found, inSlot⟩ := holds boosted
            exact ⟨block, found, inSlot.trans (UInt64.le_antisymm ‹_› (UInt64.not_lt.mp moved))⟩)
      oldOk forward
      (fun boosted => by
        obtain ⟨block, found, current⟩ := holds boosted
        rw [oldOk, Except.ok.injEq] at current
        exact ⟨block, found, current.symm⟩)
      ticked
    obtain ⟨block, found, same⟩ := kept boosted
    exact ⟨block, found, same ▸ nowOk⟩
  | block _ added holds =>
    rcases onBlock_proposerBoostRoot_cases added with kept | ⟨held, current⟩
    · obtain ⟨block, found, current⟩ := holds (kept ▸ boosted)
      exact ⟨block, kept ▸ onBlock_blocks_of_found added found,
        (onBlock_sameClock added).getCurrentSlot ▸ current⟩
    · exact ⟨_, held, (onBlock_sameClock added).getCurrentSlot ▸ current⟩
  | attestation _ attested holds =>
    exact frame (onAttestation_boost attested) (onAttestation_frame attested).2.1
      (onAttestation_sameClock attested) holds boosted
  | attesterSlashing _ slashed holds =>
    exact frame (onAttesterSlashing_boost slashed) (onAttesterSlashing_frame slashed).2.1
      (onAttesterSlashing_sameClock slashed) holds boosted
  | payloadAttestation _ voted holds =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact holds boosted
  | envelope _ accepted holds =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact holds boosted

end EthLib.Consensus.Store

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Under synchrony, an up-to-date honest store holds a proposal that its handler accepts. -/
theorem ProposalAt.contains_of_synchronous {Δ : ℕ} (sync : e.Synchronous Δ)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k : ℕ}
    (late : time + Δ ≤ (e.world k).time)
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    (accepted : ∃ after, ((e.world k).state u).onBlock config checks sources signed = .ok after) :
    ((e.world k).state u).blocks.contains root := by
  -- The block is in the view by then, and an up-to-date store has taken each block it accepts.
  obtain ⟨after, step⟩ := accepted
  exact upToDate.contains_of_onBlock (proposal.mem_view sync honest receiver late) step rooted

/-- At any fork, a timely honest block that a store holds before the deadline is boosted and a leaf.

The assumptions on the store before it holds the block are those of the head theorems.

There the head is the head under the rules of the fork of the slot's epoch.

Later in the slot, parents lie below children, the block is boosted, and no held block is on it. -/
theorem boosted_leaf_of_proposal {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (start : ∀ u ∈ J, e.start u = anchor)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at an event before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none) :
    ((e.world k).state u).ParentsBelow ∧ ((e.world k).state u).proposerBoostRoot = root ∧
      ∀ (child : Root) (block : ForkedBeaconBlock preset),
        ((e.world k).state u).blocks[child]? = some block → block.parentRoot ≠ root := by
  have sameSlot := proposal.inSlot
  subst sameSlot
  have positive : 0 < config.SLOT_DURATION_MS := UInt64.lt_of_le_of_lt UInt64.zero_le inSlot
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  -- Blocks only grow, so the parent root of the anchor is unknown at every earlier event.
  have unknownAt : ∀ m ≤ k, ((e.world m).state u).blocks[anchorBlock.parentRoot]? = none := by
    intro m le
    cases known : ((e.world m).state u).blocks[anchorBlock.parentRoot]? with
    | none => rfl
    | some block =>
      rw [e.blocks_of_le le known] at unknown
      cases unknown
  have lower : ∀ m ≤ k, ((e.world m).state u).ParentsBelow := fun m le =>
    (forward m u receiver).reachable.parentsBelow anchorSlot (unknownAt m le)
  -- The proposer lacks the block when it proposes, so the anchor lacks it too.
  have fresh : (e.start u).blocks[root]? = none := by
    cases known : (e.start u).blocks[root]? with
    | none => rfl
    | some block =>
      have atStart : ((e.world 0).state v).blocks[root]? = some block := by
        simpa [Execution.world_zero, World.initial, start v honest, ← start u receiver]
          using known
      have kept := e.blocks_of_le (Nat.zero_le n) atStart
      have notHeld := proposal.fresh root rooted
      simp [Std.TreeMap.contains_eq_isSome_getElem?, kept] at notHeld
  -- The clock of the receiver has the time of genesis of the proposer.
  obtain ⟨genesisU, -, upper⟩ := e.clock_bounds u k₀
  obtain ⟨genesisV, startLe, -⟩ := e.clock_bounds v n
  rw [start u receiver] at genesisU upper
  rw [start v honest] at genesisV startLe
  have genesis : ((e.world k₀).state u).genesisTimeMs = genesisTimeMs :=
    genesisU.trans (genesisV.symm.trans proposal.genesis)
  have anchorLe : anchor.timeMs.toNat ≤ time := by
    have := UInt64.le_iff_toNat_le.mp startLe
    have := proposal.upToDate.1
    omega
  obtain ⟨startTime, startOk, timeEq⟩ := proposal.atStart
  -- The clock is no earlier than the slot of a held block, so no earlier than the slot start.
  obtain ⟨now, nowOk, blocksLe, -⟩ := (forward k₀ u receiver).slots_le_current positive anchorSlot
  have low : signed.message.slot ≤ now := blocksLe root _ held
  have read : computeSlotAtTimeMs config genesisTimeMs ((e.world k₀).state u).timeMs =
      .ok now := by
    unfold Store.getCurrentSlot at nowOk
    rw [genesis] at nowOk
    exact mapError_ok_iff.mp nowOk
  obtain ⟨startTime', startOk', began⟩ := slotStart_le_of_slotAtTime read low
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The clock is before the deadline, since the anchor clock is at most the slot start.
  have dueNat := UInt64.lt_iff_toNat_lt.mp duePositive
  have insideNat := UInt64.lt_iff_toNat_lt.mp inSlot
  have below : ((e.world k₀).state u).timeMs.toNat < time + due.toNat := by
    have := Nat.max_le.mpr ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt anchorLe
      (Nat.lt_add_of_pos_right dueNat)), Nat.le_of_lt early⟩
    omega
  have elapsedNat : (((e.world k₀).state u).timeMs - startTime).toNat =
      ((e.world k₀).state u).timeMs.toNat - startTime.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr began)
  have current : ((e.world k₀).state u).getCurrentSlot config = .ok signed.message.slot := by
    unfold Store.getCurrentSlot
    rw [genesis]
    refine mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
      (due := ((e.world k₀).state u).timeMs - startTime) (by omega) ?_)
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have into : ((e.world k₀).state u).getTimeIntoSlotMs config =
      .ok (((e.world k₀).state u).timeMs - startTime) := by
    simp [Store.getTimeIntoSlotMs, current, genesis, startOk, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  -- The receiver boosts the block for the rest of the slot.
  have boosted := e.proposerBoostRoot_of_held later (fun m le => lower m (le.trans later))
    nonzero fresh held current into dueOk (UInt64.lt_iff_toNat_lt.mpr (by omega)) headed stays
  -- No held block builds on a block of the current slot, so the boosted block is a leaf.
  have leaf := (forward k u receiver).not_parentRoot_of_current positive anchorSlot
    (lower k (Nat.le_refl k)) (e.blocks_of_le later held) stays
  exact ⟨lower k (Nat.le_refl k), boosted, leaf⟩

/-- Before Gloas, a timely honest block heads an honest store that holds it before the deadline.

The store holds the block before the attestations of the slot are due.

It assumes that until then, in the slot, nothing is boosted.

It assumes that then the head shares the dependent root of the parent of the block.

That head is the head under the rules of the fork of the slot's epoch.

It assumes that later in the slot the votes against the block weigh less than the boost. -/
theorem getHead_eq_of_proposal (before : fork < .glamsterdam) {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (start : ∀ u ∈ J, e.start u = anchor)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at an event before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainst lower state root < score.toNat)
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    head = ⟨root, .pending⟩ := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early held headed later stays unknown
  exact Store.getHead_eq_of_boost (lower := lower) before justifiedState tree viable boosted
    nonzero proposerScore (light _) leaf found

/-- From Gloas, a timely honest block heads an honest store that holds it before the deadline.

Its conclusion is on the root of the head, which is a node of the block.

The assumptions are those before Gloas, with two more on the store at the later event.

The boost applies, and the store extends the payload of the parent as the block builds on it. -/
theorem getHead_root_eq_of_proposal_of_gloas (gloas : .glamsterdam ≤ fork)
    {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (start : ∀ u ∈ J, e.start u = anchor)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (duePositive : 0 < due)
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver holds the block at an event before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- Before it holds the block, in the slot, nothing is boosted.
    --
    -- Then its head and the parent of the block have one dependent root for the epoch.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : ((e.world k).state u).shouldApplyProposerBoost config fork = .ok true)
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    --
    -- That asks something only of a parent from the previous slot.
    (decided : ∀ parent extend,
      ((e.world k).state u).blocks[signed.message.parentRoot]? = some parent →
      ((e.world k).state u).shouldExtendPayload config fork signed.message.parentRoot =
        .ok extend →
      extend = (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full))
    -- The votes against the pending node of the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainstNode fork lower state root < score.toNat)
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    head.root = root := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early held headed later stays unknown
  -- The block is of the slot of the clock, which is the slot of the proposal.
  have current : ((e.world k).state u).getCurrentSlot config = .ok signed.message.slot :=
    proposal.inSlot ▸ stays
  exact Store.getHead_root_eq_of_boost_of_gloas lower gloas justifiedState tree viable boosted
    applies proposerScore (e.blocks_of_le later held) current decided (light _) leaf found

/-- A store with no other block of a slot has no boost in that slot before it holds the block.

It holds no block of the slot at a later event, save at the root of the block. -/
theorem Execution.proposerBoostRoot_eq_zero_of_unique {root : Root} {slot : Slot} {m k : ℕ}
    {u : ValidatorIndex} (le : m ≤ k)
    (forward : Store.ForwardReachable config anchorState anchorBlock ((e.world m).state u))
    (unique : ∀ other block, ((e.world k).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    (absent : ((e.world m).state u).blocks[root]? = none)
    (current : ((e.world m).state u).getCurrentSlot config = .ok slot) :
    ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0 := by
  by_contra boosted
  -- A boost names a held block of the slot, which the store still holds later.
  obtain ⟨block, found, inSlot⟩ := forward.proposerBoostRoot_current boosted
  rw [current, Except.ok.injEq] at inSlot
  have same := unique _ block (e.blocks_of_le le found) inSlot.symm
  -- So the boost is the block itself, which the store does not hold yet.
  rw [same, absent] at found
  cases found

/-- Under synchrony, an up-to-date receiver that accepts a proposal holds it or a block at its root.

Otherwise the receiver holds another block at the root of the block. -/
theorem ProposalAt.held_of_synchronous {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ u ∈ J, e.start u = anchor) {Δ : ℕ} (sync : e.Synchronous Δ)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k₀ : ℕ}
    (arrived : time + Δ ≤ (e.world k₀).time)
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    (accepted : ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after) :
    ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩ ∨
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  -- Under synchrony the receiver holds a block at the root by then.
  have contains := proposal.contains_of_synchronous sync honest receiver rooted arrived upToDate
    accepted
  obtain ⟨other, held⟩ := Option.isSome_iff_exists.mp
    (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans contains)
  -- Every block of the store is at its fork.
  obtain ⟨other, rfl⟩ := (forward k₀ u receiver).reachable.block_of_fork held
  by_cases same : other = signed.message
  · exact .inl (same ▸ held)
  · exact .inr ⟨other, held, same, (forward k₀ u receiver).reachable.root held⟩

/-- Before Gloas, under synchrony, a timely honest block heads an honest store, or roots collide.

It assumes that the receiver is up to date after the delay and before the deadline.

It assumes that the block handler of the receiver then accepts the block.

Before the receiver holds the block, its head is under the rules of the fork of the slot's epoch.

Later in the slot, the votes against the block must weigh less than the boost. -/
theorem getHead_eq_of_synchronous_proposal (before : fork < .glamsterdam)
    {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (start : ∀ u ∈ J, e.start u = anchor)
    {Δ : ℕ} (sync : e.Synchronous Δ)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver is up to date after the delay, before the attestations are due.
    {k₀ : ℕ} (arrived : time + Δ ≤ (e.world k₀).time)
    (early : (e.world k₀).time < time + due.toNat)
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    -- An assumption: the block handler of the receiver then accepts the block.
    --
    -- An up-to-date store accepts a block of its view only when it holds a block at its root.
    (accepted : ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, ((e.world k₀).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption on the head, before the receiver holds the block, in the slot.
    --
    -- The head and the parent have one dependent root for the epoch.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (onDependent : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      ∃ head dependent, ((e.world m).state u).getHead config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
        ((e.world m).state u).getShufflingDependentRoot fork head.root
          (computeEpochAtSlot preset slot) = .ok dependent ∧
        ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
          (computeEpochAtSlot preset slot) = .ok dependent)
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainst lower state root < score.toNat)
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    -- Otherwise the receiver holds another block at the root of the block: a collision.
    head = ⟨root, .pending⟩ ∨
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have duePositive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (by have := sync.1; simp; omega)
  rcases proposal.held_of_synchronous anchored start sync honest receiver rooted arrived upToDate
    accepted with held | collision
  swap
  · exact .inr collision
  -- Before it holds the block, no other block of the slot took the boost.
  refine .inl (getHead_eq_of_proposal before anchored anchorSlot start honest receiver proposal
    rooted nonzero dueOk duePositive inSlot early held (fun m le absent current =>
      ⟨onDependent m le absent current,
        e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique absent current⟩)
    later stays unknown justifiedState tree viable proposerScore light found)

/-- From Gloas, under synchrony, a timely honest block heads an honest store, or roots collide.

The receiver is up to date after the delay and before the deadline, and accepts the block there.

Before the receiver holds the block, its head is under the rules of the fork of the slot's epoch.

The boost applies, and the proposer built on the node of the parent that the store extends.

The conclusion is on the root of the head, which is a node of the block. -/
theorem getHead_root_eq_of_synchronous_proposal_of_gloas (gloas : .glamsterdam ≤ fork)
    {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (start : ∀ u ∈ J, e.start u = anchor)
    {Δ : ℕ} (sync : e.Synchronous Δ)
    {v u : ValidatorIndex} (honest : v ∈ J) (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- The receiver is up to date after the delay, before the attestations are due.
    {k₀ : ℕ} (arrived : time + Δ ≤ (e.world k₀).time)
    (early : (e.world k₀).time < time + due.toNat)
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    -- An assumption: the block handler of the receiver then accepts the block.
    --
    -- An up-to-date store accepts a block of its view only when it holds a block at its root.
    (accepted : ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, ((e.world k₀).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption on the head, before the receiver holds the block, in the slot.
    --
    -- The head and the parent have one dependent root for the epoch.
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (onDependent : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      ∃ head dependent, ((e.world m).state u).getHead config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
        ((e.world m).state u).getShufflingDependentRoot fork head.root
          (computeEpochAtSlot preset slot) = .ok dependent ∧
        ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
          (computeEpochAtSlot preset slot) = .ok dependent)
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : ((e.world k).state u).shouldApplyProposerBoost config fork = .ok true)
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- An assumption on the proposer: it built on the node of the parent that the store extends.
    (decided : ∀ parent extend,
      ((e.world k).state u).blocks[signed.message.parentRoot]? = some parent →
      ((e.world k).state u).shouldExtendPayload config fork signed.message.parentRoot =
        .ok extend →
      extend = (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full))
    -- The votes against the pending node of the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainstNode fork lower state root < score.toNat)
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    -- Otherwise the receiver holds another block at the root of the block: a collision.
    head.root = root ∨
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have duePositive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (by have := sync.1; simp; omega)
  rcases proposal.held_of_synchronous anchored start sync honest receiver rooted arrived upToDate
    accepted with held | collision
  swap
  · exact .inr collision
  -- Before it holds the block, no other block of the slot took the boost.
  refine .inl (getHead_root_eq_of_proposal_of_gloas gloas anchored anchorSlot start honest receiver
    proposal rooted nonzero dueOk duePositive inSlot early held (fun m le absent current =>
      ⟨onDependent m le absent current,
        e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique absent current⟩)
    later stays unknown justifiedState tree viable applies proposerScore decided light found)

end EthLib.Consensus.Models.Network
