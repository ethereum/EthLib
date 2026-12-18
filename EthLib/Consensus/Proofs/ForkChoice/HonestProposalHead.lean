module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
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
  rcases onBlock_cases added with rfl | ⟨blockRoot, -, -, -, ⟨run⟩⟩
  · exact .inl rfl
  have held : after.blocks[blockRoot]? = some ⟨fork, signed.message⟩ := by simp [run.blocks]
  obtain ⟨_, -, -, -, read, -, _, -, _, _, rfl, recorded, record, boosted, boost, final⟩ := run
  rw [computePulledUpTip_boost final, updateCheckpoints_boost]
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

/-- A finalized checkpoint lies on the chain of a parent, in an epoch that starts before a slot.

The chain is read in a store that holds the parent. -/
def FinalizedOnChain (holder : Store preset) (fork : Fork) (parentRoot : Root)
    (finalized : Checkpoint) (slot : Slot) : Prop :=
  ∃ finalizedSlot, computeStartSlotAtEpoch preset finalized.epoch = .ok finalizedSlot ∧
    finalizedSlot < slot ∧
      holder.getCheckpointBlock fork parentRoot finalized.epoch = .ok finalized.root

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
theorem ProposalAt.contains_of_synchronous {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k : ℕ}
    -- After the first `k` events, the time is at least `Δ` past the time of the proposal.
    (late : time + Δ ≤ (e.world k).time)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- The block handler of the receiver there accepts the block.
    (accepted : ∃ after, ((e.world k).state u).onBlock config checks sources signed = .ok after) :
    -- The receiver holds a block at the root.
    ((e.world k).state u).blocks.contains root := by
  -- The block is in the view by then, and an up-to-date store has taken each block it accepts.
  obtain ⟨after, step⟩ := accepted
  exact upToDate.contains_of_onBlock (proposal.mem_view sync honest receiver late) step rooted

/-- At any fork, a timely honest block that a store holds before the deadline is boosted and a leaf.

The assumptions on the store before it holds the block are those of the head theorems.

There the head is the head under the rules of the fork of the slot's epoch.

Later in the slot, parents lie below children, the block is boosted, and no held block is on it. -/
theorem boosted_leaf_of_proposal {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- The attestation deadline is a time `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- That time is positive.
    (duePositive : 0 < due)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The event `k₀` is before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    -- The receiver holds the block there.
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- As in the head theorems, at each event up to `k₀` where the receiver lacks the block:
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[signed.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then its head and the parent of the block have one dependent root for the epoch.
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        -- And nothing is boosted.
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- The event `k` is at or after `k₀`.
    {k : ℕ} (later : k₀ ≤ k)
    -- The current slot of the receiver at `k` is still the slot of the block.
    (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none) :
    -- Later in the slot, parents lie below children, and the store boosts the block.
    ((e.world k).state u).ParentsBelow ∧ ((e.world k).state u).proposerBoostRoot = root ∧
      -- No held block builds on the block.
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
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- The attestation deadline is a time `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- That time is positive.
    (duePositive : 0 < due)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The event `k₀` is before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    -- The receiver holds the block there.
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- At each event up to `k₀` where the receiver does not hold the block yet:
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[signed.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then its head and the parent of the block have one dependent root for the epoch.
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        -- And nothing is boosted.
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- The event `k` is at or after `k₀`.
    {k : ℕ} (later : k₀ ≤ k)
    -- The current slot of the receiver at `k` is still the slot of the block.
    (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    -- The justified checkpoint of the store at `k` has the state `state`.
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    -- The filtered node tree of that store is `nodes`.
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    -- The pending node of the block is in that tree.
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The proposer boost weighs `score`.
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainst lower state root < score.toNat)
    -- The store at `k` has the head `head`.
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    -- That head is the pending node of the block.
    head = ⟨root, .pending⟩ := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early held headed later stays unknown
  exact Store.getHead_eq_of_boost (lower := lower) before justifiedState tree viable boosted
    nonzero proposerScore (light _) leaf found

/-- From Gloas, a timely honest block heads an honest store that holds it before the deadline. -/
theorem getHead_root_eq_of_proposal_of_gloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- The attestation deadline is a time `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- That time is positive.
    (duePositive : 0 < due)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The event `k₀` is before the attestations are due.
    {k₀ : ℕ} (early : (e.world k₀).time < time + due.toNat)
    -- The receiver holds the block there.
    (held : ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩)
    -- At each event up to `k₀` where the receiver does not hold the block yet:
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (headed : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[signed.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then its head and the parent of the block have one dependent root for the epoch.
      (∃ head dependent, ((e.world m).state u).getHead config
            (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
          ((e.world m).state u).getShufflingDependentRoot fork head.root
            (computeEpochAtSlot preset slot) = .ok dependent ∧
          ((e.world m).state u).getShufflingDependentRoot fork signed.message.parentRoot
            (computeEpochAtSlot preset slot) = .ok dependent) ∧
        -- And nothing is boosted.
        ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0)
    -- The event `k` is at or after `k₀`.
    {k : ℕ} (later : k₀ ≤ k)
    -- The current slot of the receiver at `k` is still the slot of the block.
    (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    -- The justified checkpoint of the store at `k` has the state `state`.
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    -- The filtered node tree of that store is `nodes`.
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    -- The pending node of the block is in that tree.
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- Beyond the assumptions before Gloas, the boost applies, which also asks the parent.
    (applies : ((e.world k).state u).shouldApplyProposerBoost config fork = .ok true)
    -- The proposer boost weighs `score`.
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- Also beyond them, the store extends the payload of the parent as the block builds on it.
    (decided : ∀ parent extend,
      ((e.world k).state u).blocks[signed.message.parentRoot]? = some parent →
      ((e.world k).state u).shouldExtendPayload config fork signed.message.parentRoot =
        .ok extend →
      -- That asks something only of a parent from the previous slot.
      extend = (Store.parentPayloadStatus fork ⟨fork, signed.message⟩ parent == .full))
    -- The votes against the pending node of the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainstNode fork lower state root < score.toNat)
    -- The store at `k` has the head `head`.
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    -- The root of the head is the root of the block, so the head is a node of the block.
    head.root = root := by
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early held headed later stays unknown
  -- The block is of the slot of the clock, which is the slot of the proposal.
  have current : ((e.world k).state u).getCurrentSlot config = .ok signed.message.slot :=
    proposal.inSlot ▸ stays
  exact Store.getHead_root_eq_of_boost_of_gloas lower gloas justifiedState tree viable boosted
    applies proposerScore (e.blocks_of_le later held) current decided (light _) leaf found

/-- A store with no other block of a slot has no boost in that slot before it holds the block. -/
theorem Execution.proposerBoostRoot_eq_zero_of_unique {root : Root} {slot : Slot} {m k : ℕ}
    -- The event `m` is no later than the event `k`.
    {u : ValidatorIndex} (le : m ≤ k)
    -- At event `m`, the handlers build the store of `u` from the anchor, never setting time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock ((e.world m).state u))
    -- At event `k`, every block of the slot that the store holds sits at `root`.
    (unique : ∀ other block, ((e.world k).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    -- At event `m`, the store holds no block at `root`.
    (absent : ((e.world m).state u).blocks[root]? = none)
    -- Its current slot there is the slot.
    (current : ((e.world m).state u).getCurrentSlot config = .ok slot) :
    -- The boost of the store there is the zero root.
    ((e.world m).state u).proposerBoostRoot = Vector.replicate 32 0 := by
  by_contra boosted
  -- A boost names a held block of the slot, which the store still holds later.
  obtain ⟨block, found, inSlot⟩ := forward.proposerBoostRoot_current boosted
  rw [current, Except.ok.injEq] at inSlot
  have same := unique _ block (e.blocks_of_le le found) inSlot.symm
  -- So the boost is the block itself, which the store does not hold yet.
  rw [same, absent] at found
  cases found

/-- Under synchrony, an up-to-date store that accepts a proposal holds it or a block at its root. -/
theorem ProposalAt.held_of_synchronous {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor) {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k₀ : ℕ}
    -- After the first `k₀` events, the time is at least `Δ` past the time of the proposal.
    (arrived : time + Δ ≤ (e.world k₀).time)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    -- The block handler of the receiver there accepts the block.
    (accepted : ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after) :
    -- The receiver holds the block at the root.
    ((e.world k₀).state u).blocks[root]? = some ⟨fork, signed.message⟩ ∨
      -- Or the receiver holds another block `other` at the root.
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        -- Its root is `root` too.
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
  -- That block differs from the proposed block.
  by_cases same : other = signed.message
  · exact .inl (same ▸ held)
  · exact .inr ⟨other, held, same, (forward k₀ u receiver).reachable.root held⟩

/-- The proposer's own finalized checkpoint lies on the parent's chain, before the slot.

So the finalized case below is excluded when the receiver keeps that checkpoint. -/
theorem ProposalAt.finalizedOnChain {v : ValidatorIndex} {slot : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed) :
    ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
      ((e.world n).state v).finalizedCheckpoint slot := by
  obtain ⟨after, step⟩ := proposal.accepted
  obtain ⟨root, rooted⟩ : ∃ root, SszType.hashTreeRoot signed.message = .ok root := by
    revert step
    unfold Store.onBlock
    cases SszType.hashTreeRoot signed.message <;> simp [Except.mapError, bind, Except.bind]
  obtain ⟨run⟩ := Store.addBlock_run
    (Store.onBlock_addBlock rooted (by simp [proposal.fresh root rooted]) step)
  obtain ⟨-, ⟨finalizedSlot, ok, lt⟩, onChain⟩ := Store.validateOnBlock_checks run.validOk
  exact ⟨finalizedSlot, ok, proposal.inSlot ▸ lt, onChain⟩

/-- Under synchrony, an up-to-date receiver holds or validates a proposal, save a conflict. -/
theorem ProposalAt.validateOnBlock_ok_of_synchronous {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor) {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k : ℕ}
    -- After the first `k` events, the time is at least `Δ` past the time of the proposal.
    (arrived : time + Δ ≤ (e.world k).time)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- An assumption: the receiver holds its finalized block.
    (finalizedKnown : ∃ finalizedBlock,
      ((e.world k).state u).blocks[((e.world k).state u).finalizedCheckpoint.root]? =
        some finalizedBlock)
    -- An assumption: a block held `Δ` before, which passes its checks, passes the handler.
    (admitted : BlocksAdmitted e 0 Δ (e.world k).time) :
    -- The receiver holds a block at the root already.
    (((e.world k).state u).blocks.contains root ∨
        -- Or the checks of the block pass.
        ∃ state, ((e.world k).state u).validateOnBlock config checks sources signed root =
          .ok state) ∨
      -- Or the receiver's finalized checkpoint is off the parent's chain, read by the proposer.
      ¬ ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
        ((e.world k).state u).finalizedCheckpoint slot ∨
      -- Or two honest stores hold different blocks at one root, by the receiver's time.
      HonestCollision (e := e) (e.world k).time := by
  -- Honest stores up to the receiver's time agree on shared roots, or two of them collide.
  rcases e.blocksAgree_or_collision (e.world k).time with agree | collision
  swap
  · exact .inr (.inr collision)
  -- Without a finalized block below the slot on the parent's chain, the middle case holds.
  by_cases finality : ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
      ((e.world k).state u).finalizedCheckpoint slot
  swap
  · exact .inr (.inl finality)
  left
  obtain ⟨finalizedSlot, startOk, below, final⟩ := finality
  -- A receiver may hold a block at the root already.
  by_cases known : ((e.world k).state u).blocks.contains root
  · exact .inl known
  -- The proposer's handler validates the block, which it does not hold yet.
  obtain ⟨added, addedOk⟩ := proposal.accepted
  obtain ⟨run⟩ := Store.addBlock_run
    (Store.onBlock_addBlock rooted (by simp [proposal.fresh root rooted]) addedOk)
  have valid := run.validOk
  -- The proposer holds the parent.
  obtain ⟨-, parent, -, -, parentFound, -⟩ := proposal.onHead
  have startSender := start v honest
  have startReceiver := start u receiver
  have nTime := proposal.atTime
  have late : max (e.world n).time 0 + Δ ≤ (e.world k).time := by omega
  have nBound : (e.world n).time ≤ (e.world k).time := by omega
  -- Synchrony delivers the parent to the receiver, with its checkpoints.
  rcases e.blocks_of_partiallySynchronous sync admitted anchored honest receiver startSender
      startReceiver late le_rfl upToDate finalizedKnown parentFound final with
    ⟨parentHeld, checkpoints⟩ | collision
  swap
  · exact absurd collision (e.not_honestCollision_of_agree agree)
  -- The receiver finds the same finalized checkpoint on the parent's chain.
  have checkpoint := checkpoints _ _ (UInt64.le_refl _) final
  -- The receiver passes the check of the parent's payload.
  rcases e.validateParentPayload_of_partiallySynchronous sync anchored honest receiver
      startSender startReceiver (i := n) late le_rfl upToDate valid ⟨parent, parentHeld⟩ with
    payload | collision
  swap
  · exact absurd collision (e.not_honestCollision_of_agree agree)
  -- The receiver's clock is no earlier than the proposer's.
  have ci := e.clock_bounds v n
  have ck := e.clock_bounds u k
  rw [startSender] at ci
  rw [startReceiver] at ck
  have tick := upToDate.1
  have tickN := proposal.upToDate.1
  have clockLe : ((e.world n).state v).timeMs ≤ ((e.world k).state u).timeMs :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  -- The receiver validates the block.
  exact .inr ⟨_, e.validateOnBlock_of_validated anchored startSender startReceiver
    (agree v honest u receiver n k nBound le_rfl) clockLe valid ⟨parent, parentHeld⟩ payload
    startOk (proposal.inSlot ▸ below) checkpoint⟩

/-- Under synchrony, an up-to-date honest receiver accepts a proposal, save a conflict. -/
theorem ProposalAt.onBlock_ok_of_synchronous {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor) {Δ : ℕ}
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root) {k : ℕ}
    -- After the first `k` events, the time is at least `Δ` past the time of the proposal.
    (arrived : time + Δ ≤ (e.world k).time)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- An assumption: the receiver holds its finalized block.
    (finalizedKnown : ∃ finalizedBlock,
      ((e.world k).state u).blocks[((e.world k).state u).finalizedCheckpoint.root]? =
        some finalizedBlock)
    -- An assumption: a block held `Δ` before, which passes its checks, passes the handler.
    (admitted : BlocksAdmitted e 0 Δ (e.world k).time)
    -- An assumption: the handler finishes the block once its checks pass.
    (admittedBlock : ∀ state,
      ((e.world k).state u).validateOnBlock config checks sources signed root = .ok state →
      ∃ after, ((e.world k).state u).onBlock config checks sources signed = .ok after) :
    -- The block handler of the receiver accepts the block.
    (∃ after, ((e.world k).state u).onBlock config checks sources signed = .ok after) ∨
      -- Or the receiver's finalized checkpoint is off the parent's chain, read by the proposer.
      ¬ ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
        ((e.world k).state u).finalizedCheckpoint slot ∨
      -- Or two honest stores hold different blocks at one root, by the receiver's time.
      HonestCollision (e := e) (e.world k).time := by
  -- The receiver holds the block, or validates it, unless finality or roots differ.
  rcases proposal.validateOnBlock_ok_of_synchronous anchored start sync honest receiver rooted
      arrived upToDate finalizedKnown admitted with (known | ⟨state, valid⟩) | other
  -- A receiver that holds the block already leaves its store as it was.
  · exact .inl ⟨_, Store.onBlock_known rooted known⟩
  -- A block that passes its checks passes the handler.
  · exact .inl (admittedBlock state valid)
  -- Otherwise finality or roots differ.
  · exact .inr other

/-- A head that is a parent, or meets it at or after the dependent slot, has its dependent root. -/
theorem Execution.dependentRoots_of_common {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The receiver `u` is honest.
    {u : ValidatorIndex} (receiver : u ∈ J)
    -- The event `m` is no later than `k`.
    {m k : ℕ} (le : m ≤ k)
    -- No block that the store at `k` holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {epoch : Epoch} {parentRoot : Root} {headFork : Fork}
    -- The dependent slot of the epoch fits in 64 bits.
    (dependentOk : ∃ dependentSlot, computeShufflingDependentSlot preset epoch = .ok dependentSlot)
    -- The anchor block is at or before the dependent slot, so the walk from a block reaches it.
    (anchorEarly : ∀ dependentSlot, computeShufflingDependentSlot preset epoch = .ok dependentSlot →
      anchorBlock.slot ≤ dependentSlot)
    -- The store at `m` has a head.
    (common : ∃ head, ((e.world m).state u).getHead config headFork = .ok head ∧
      -- The head is the parent, or both descend from one held block `common`.
      (head.root = parentRoot ∨ ∃ dependentSlot common block,
        -- The epoch has the dependent slot `dependentSlot`.
        computeShufflingDependentSlot preset epoch = .ok dependentSlot ∧
        -- The store holds `common`, at or after the dependent slot.
        ((e.world m).state u).blocks[common]? = some block ∧ dependentSlot ≤ block.slot ∧
        -- The head is `common` or descends from it.
        ((e.world m).state u).isAncestor fork { root := head.root, payloadStatus := .pending }
          { root := common, payloadStatus := .pending } = .ok true ∧
        -- The parent is `common` or descends from it.
        ((e.world m).state u).isAncestor fork { root := parentRoot, payloadStatus := .pending }
          { root := common, payloadStatus := .pending } =
          .ok true)) :
    -- That head reads the dependent root `dependent` for the epoch.
    ∃ head dependent, ((e.world m).state u).getHead config headFork = .ok head ∧
      ((e.world m).state u).getShufflingDependentRoot fork head.root epoch = .ok dependent ∧
      -- The parent reads the same dependent root.
      ((e.world m).state u).getShufflingDependentRoot fork parentRoot epoch = .ok dependent := by
  obtain ⟨head, headOk, same | ⟨dependentSlot, common, block, slotOk, found, notBefore,
    headDescends, parentDescends⟩⟩ := common
  all_goals
    have reachable := (e.forwardReachable
      (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored) m u receiver).reachable
    -- Blocks only grow, so the parent root of the anchor is unknown at the event.
    have unknownAt : ((e.world m).state u).blocks[anchorBlock.parentRoot]? = none := by
      cases known : ((e.world m).state u).blocks[anchorBlock.parentRoot]? with
      | none => rfl
      | some block => simp [e.blocks_of_le le known] at unknown
    -- The store still holds the anchor block.
    obtain ⟨run⟩ := getForkchoiceStore_ok anchored
    have anchorHeld := e.blocks_of_le (Nat.zero_le m) (u := u) (by
      simpa [Execution.world_zero, World.initial, start u receiver] using run.blocksOk)
    -- Every orphan sits at or below the anchor block, so the walk from a held block succeeds.
    have read : ∀ {dependentSlot}, computeShufflingDependentSlot preset epoch = .ok dependentSlot →
        ∀ {root block}, ((e.world m).state u).blocks[root]? = some block →
          ∃ dependent, ((e.world m).state u).getShufflingDependentRoot fork root epoch =
            .ok dependent := by
      intro dependentSlot slotOk root block found
      obtain ⟨reached, walk⟩ := Store.getAncestor_ok_of_orphans_le
        (reachable.parentsBelow anchorSlot unknownAt)
        (fun _ _ orphanFound orphan => UInt64.le_trans
          (reachable.orphans_le anchorSlot orphanFound orphan anchorHeld) (anchorEarly _ slotOk))
        (fork := fork) (node := ⟨root, .pending⟩) found
      exact ⟨reached.root, by simp [Store.getShufflingDependentRoot, slotOk, walk,
        Except.mapError, bind, Except.bind, pure, Except.pure]⟩
  -- The head is the parent: the two reads are one.
  · obtain ⟨headBlock, headHeld⟩ := Store.getHead_known headOk
    cases slotOk : computeShufflingDependentSlot preset epoch with
    | error failure =>
      obtain ⟨_, ok⟩ := dependentOk
      simp [ok] at slotOk
    | ok dependentSlot =>
      obtain ⟨dependent, headRead⟩ := read slotOk headHeld
      exact ⟨head, dependent, headOk, headRead, same ▸ headRead⟩
  -- Both descend from the common block, so both reads end at its ancestor.
  · obtain ⟨dependent, commonRead⟩ := read slotOk found
    exact ⟨head, dependent, headOk,
      (Store.getShufflingDependentRoot_eq_of_isAncestor slotOk found notBefore headDescends).trans
        commonRead,
      (Store.getShufflingDependentRoot_eq_of_isAncestor slotOk found notBefore parentDescends).trans
        commonRead⟩

/-- Before Gloas, under synchrony, a timely honest block heads an honest store, save conflicts. -/
theorem getHead_eq_of_synchronous_proposal
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The execution is synchronous with delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- The attestation deadline is a time `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- After the first `k₀` events, the time is at least `Δ` past the time of the proposal.
    {k₀ : ℕ} (arrived : time + Δ ≤ (e.world k₀).time)
    -- It is before the attestations are due.
    (early : (e.world k₀).time < time + due.toNat)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    -- An assumption: the receiver holds its finalized block.
    (finalizedKnown : ∃ finalizedBlock,
      ((e.world k₀).state u).blocks[((e.world k₀).state u).finalizedCheckpoint.root]? =
        some finalizedBlock)
    -- An assumption: a block held `Δ` before, which passes its checks, passes the handler.
    (admitted : BlocksAdmitted e 0 Δ (e.world k₀).time)
    -- The same assumption for the block, which its proposer does not hold yet.
    (admittedBlock : ∀ state,
      ((e.world k₀).state u).validateOnBlock config checks sources signed root = .ok state →
      ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, ((e.world k₀).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption: the anchor block is at or before the dependent slot of the epoch.
    (anchorEarly : ∀ dependentSlot,
      computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok dependentSlot →
        anchorBlock.slot ≤ dependentSlot)
    -- An assumption on the head, at each event up to `k₀` where the receiver lacks the block:
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (onDependent : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[signed.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then it has a head.
      ∃ head, ((e.world m).state u).getHead config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
        -- The head is the parent, or both descend from one held block `common`.
        (head.root = signed.message.parentRoot ∨ ∃ dependentSlot common block,
          -- The epoch of the slot has the dependent slot `dependentSlot`.
          computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) =
            .ok dependentSlot ∧
          -- The receiver holds `common`, at or after the dependent slot.
          ((e.world m).state u).blocks[common]? = some block ∧ dependentSlot ≤ block.slot ∧
          -- The head is `common` or descends from it.
          ((e.world m).state u).isAncestor fork { root := head.root, payloadStatus := .pending }
            { root := common, payloadStatus := .pending } =
            .ok true ∧
          -- The parent is `common` or descends from it.
          ((e.world m).state u).isAncestor fork
            { root := signed.message.parentRoot, payloadStatus := .pending }
            { root := common, payloadStatus := .pending } = .ok true))
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    -- The justified checkpoint of the store at `k` has the state `state`.
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    -- The filtered node tree of that store is `nodes`.
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    -- The pending node of the block is in that tree.
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The proposer boost weighs `score`.
    (proposerScore : ((e.world k).state u).getProposerScore config = .ok score)
    -- The votes against the block weigh less than the boost.
    (light : ∀ lower, ((e.world k).state u).stakeAgainst lower state root < score.toNat)
    {head : ForkChoiceNode} (found : ((e.world k).state u).getHead config fork = .ok head) :
    -- The head is the pending node of the block.
    head = ⟨root, .pending⟩ ∨
      -- Or the receiver's finalized checkpoint is off the parent's chain, read by the proposer.
      ¬ ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
        ((e.world k₀).state u).finalizedCheckpoint slot ∨
      -- Or two honest stores hold different blocks at one root.
      HonestCollision (e := e) (e.world k₀).time ∨
      -- Or the receiver holds another block at the root of the block: a collision.
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have duePositive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (by have := sync.1; simp; omega)
  -- The receiver accepts the block, unless finality or roots differ.
  rcases proposal.onBlock_ok_of_synchronous anchored start sync honest receiver rooted arrived
      upToDate finalizedKnown admitted admittedBlock with accepted | conflict | collision
  -- A receiver that accepts the block holds it, or another block at its root.
  · rcases proposal.held_of_synchronous anchored start sync honest receiver rooted arrived
      upToDate accepted with held | collision
    -- Before it holds the block, no other block of the slot took the boost.
    · exact .inl (getHead_eq_of_proposal before anchored anchorSlot start honest receiver
        proposal rooted nonzero dueOk duePositive inSlot early held
        (fun m le absent parent current =>
          ⟨e.dependentRoots_of_common anchored anchorSlot start receiver (le.trans later) unknown
              (Store.exists_computeShufflingDependentSlot slot) anchorEarly
              (onDependent m le absent parent current),
            e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique absent current⟩)
        later stays unknown justifiedState tree viable proposerScore light found)
    -- Another block at the root is a collision.
    · exact .inr (.inr (.inr collision))
  -- Finality differs.
  · exact .inr (.inl conflict)
  -- Two honest stores collide.
  · exact .inr (.inr (.inl collision))

/-- From Gloas, under synchrony, a timely honest block heads an honest store, or roots collide.

The receiver is up to date after the delay and before the deadline, and accepts the block there.

Before the receiver holds the block, its head is under the rules of the fork of the slot's epoch.

The boost applies, and the proposer built on the node of the parent that the store extends.

The conclusion is on the root of the head, which is a node of the block. -/
theorem getHead_root_eq_of_synchronous_proposal_of_gloas (gloas : .glamsterdam ≤ fork)
    {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The execution is synchronous with delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The proposer `v` is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `u` is honest.
    (receiver : u ∈ J) {slot : Slot} {time n : ℕ}
    -- At event `n`, at the start `time` of the slot, the proposer sends the block as its proposal.
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n signed)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The root is not 32 zero bytes, the value that means no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- The attestation deadline is a time `due` into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline falls inside the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- After the first `k₀` events, the time is at least `Δ` past the time of the proposal.
    {k₀ : ℕ} (arrived : time + Δ ≤ (e.world k₀).time)
    -- It is before the attestations are due.
    (early : (e.world k₀).time < time + due.toNat)
    -- The receiver is up to date there.
    (upToDate : UpToDate config checks sources (e.world k₀).time ((e.world k₀).view u)
      ((e.world k₀).state u))
    -- An assumption: the receiver holds its finalized block.
    (finalizedKnown : ∃ finalizedBlock,
      ((e.world k₀).state u).blocks[((e.world k₀).state u).finalizedCheckpoint.root]? =
        some finalizedBlock)
    -- An assumption: a block held `Δ` before, which passes its checks, passes the handler.
    (admitted : BlocksAdmitted e 0 Δ (e.world k₀).time)
    -- The same assumption for the block, which its proposer does not hold yet.
    (admittedBlock : ∀ state,
      ((e.world k₀).state u).validateOnBlock config checks sources signed root = .ok state →
      ∃ after, ((e.world k₀).state u).onBlock config checks sources signed = .ok after)
    -- An assumption on the adversary: the receiver then holds no other block of the slot.
    (unique : ∀ other block, ((e.world k₀).state u).blocks[other]? = some block →
      block.slot = slot → other = root)
    -- An assumption: the anchor block is at or before the dependent slot of the epoch.
    (anchorEarly : ∀ dependentSlot,
      computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok dependentSlot →
        anchorBlock.slot ≤ dependentSlot)
    -- An assumption on the head, at each event up to `k₀` where the receiver lacks the block:
    --
    -- That head is the one under the rules of the fork of the slot's epoch.
    (onDependent : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[signed.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then it has a head.
      ∃ head, ((e.world m).state u).getHead config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) = .ok head ∧
        -- The head is the parent, or both descend from one held block `common`.
        (head.root = signed.message.parentRoot ∨ ∃ dependentSlot common block,
          -- The epoch of the slot has the dependent slot `dependentSlot`.
          computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) =
            .ok dependentSlot ∧
          -- The receiver holds `common`, at or after the dependent slot.
          ((e.world m).state u).blocks[common]? = some block ∧ dependentSlot ≤ block.slot ∧
          -- The head is `common` or descends from it.
          ((e.world m).state u).isAncestor fork { root := head.root, payloadStatus := .pending }
            { root := common, payloadStatus := .pending } =
            .ok true ∧
          -- The parent is `common` or descends from it.
          ((e.world m).state u).isAncestor fork
            { root := signed.message.parentRoot, payloadStatus := .pending }
            { root := common, payloadStatus := .pending } = .ok true))
    -- A later event of the slot.
    {k : ℕ} (later : k₀ ≤ k) (stays : ((e.world k).state u).getCurrentSlot config = .ok slot)
    -- An assumption on roots: no block that the store holds has the parent root of the anchor.
    (unknown : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    {stateFork : Fork} {state : BeaconState preset stateFork} {nodes : List ForkChoiceNode}
    {score : Gwei}
    -- The justified checkpoint of the store at `k` has the state `state`.
    (justifiedState : ((e.world k).state u).checkpointState
      ((e.world k).state u).justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    -- The filtered node tree of that store is `nodes`.
    (tree : ((e.world k).state u).getFilteredNodeTree config fork = .ok nodes)
    -- The pending node of the block is in that tree.
    (viable : ⟨root, .pending⟩ ∈ nodes)
    -- The boost applies, which from Gloas also asks the parent of the block.
    (applies : ((e.world k).state u).shouldApplyProposerBoost config fork = .ok true)
    -- The proposer boost weighs `score`.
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
    -- The head is a node of the block: its root is the root of the block.
    head.root = root ∨
      -- Or the receiver's finalized checkpoint is off the parent's chain, read by the proposer.
      ¬ ((e.world n).state v).FinalizedOnChain fork signed.message.parentRoot
        ((e.world k₀).state u).finalizedCheckpoint slot ∨
      -- Or two honest stores hold different blocks at one root.
      HonestCollision (e := e) (e.world k₀).time ∨
      -- Or the receiver holds another block at the root of the block: a collision.
      ∃ other, ((e.world k₀).state u).blocks[root]? = some ⟨fork, other⟩ ∧
        other ≠ signed.message ∧ SszType.hashTreeRoot other = .ok root := by
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have duePositive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (by have := sync.1; simp; omega)
  -- The receiver accepts the block, unless finality or roots differ.
  rcases proposal.onBlock_ok_of_synchronous anchored start sync honest receiver rooted arrived
      upToDate finalizedKnown admitted admittedBlock with accepted | conflict | collision
  -- A receiver that accepts the block holds it, or another block at its root.
  · rcases proposal.held_of_synchronous anchored start sync honest receiver rooted arrived
      upToDate accepted with held | collision
    -- Before it holds the block, no other block of the slot took the boost.
    · exact .inl (getHead_root_eq_of_proposal_of_gloas gloas anchored anchorSlot start honest
        receiver proposal rooted nonzero dueOk duePositive inSlot early held
        (fun m le absent parent current =>
          ⟨e.dependentRoots_of_common anchored anchorSlot start receiver (le.trans later) unknown
              (Store.exists_computeShufflingDependentSlot slot) anchorEarly
              (onDependent m le absent parent current),
            e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique absent current⟩)
        later stays unknown justifiedState tree viable applies proposerScore decided light found)
    -- Another block at the root is a collision.
    · exact .inr (.inr (.inr collision))
  -- Finality differs.
  · exact .inr (.inl conflict)
  -- Two honest stores collide.
  · exact .inr (.inr (.inl collision))

end EthLib.Consensus.Models.Network
