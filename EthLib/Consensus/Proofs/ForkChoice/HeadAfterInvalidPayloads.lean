module

public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkChoice.Head
import EthLib.Consensus.Proofs.ForkChoice.Optimistic

/-!
# Proofs: the fork-choice head after invalid payload removals

Take a store that the handlers build, before Gloas.

Any list of invalid payload removals on it, of blocks at its fork that each have a root, succeeds.

The removals keep the justified checkpoint.

Afterward, the head can be computed exactly when the justified block is still held.

No other handler runs after a removal.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {store : Store preset}

/-- The walk for the first invalid block ends when each known parent sits below its child. -/
theorem firstInvalidBlock_exists
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow) (hash : Hash32) (child root : Root) :
    -- The walk from a block, given its child on the chain, returns.
    ∃ first, store.firstInvalidBlock hash child root = .ok first := by
  induction hrank : (store.blocks[root]?.map (·.slot.toNat)).getD 0 using
    Nat.strong_induction_on generalizing child root with
  | _ rank ih =>
  cases found : store.blocks[root]? with
  | none => exact ⟨none, firstInvalidBlock_of_unknown found⟩
  | some block =>
    by_cases named : marksLatestValid hash block.value = true
    · exact ⟨_, firstInvalidBlock_of_named found named⟩
    · cases parentFound : store.blocks[block.parentRoot]? with
      | none =>
        exact ⟨none, firstInvalidBlock_of_orphan found (by simpa using named) parentFound⟩
      | some parent =>
        -- The walk climbs to the parent, at a lower slot.
        have low := lower root block parent found parentFound
        obtain ⟨first, ok⟩ := ih parent.slot.toNat (by
          rw [← hrank, found]
          exact UInt64.lt_iff_toNat_lt.mp low) root block.parentRoot (by rw [parentFound]; rfl)
        exact ⟨first, (firstInvalidBlock_of_parent found (by simpa using named) parentFound
          low).trans ok⟩

/-- The facts that keep the viable nodes and the weights of a store computable.

The orphan parent is a root that the store never holds, and every orphan names it as parent. -/
private structure HeadComputable (config : Config) (fork : Fork) (orphanParent : Root)
    (epoch : Epoch) (boundary : Slot) (store : Store preset) : Prop where
  -- The store is linked, with `orphanParent` as the parent of each orphan.
  linked : store.Linked fork orphanParent
  -- The store does not hold the orphan parent.
  unknown : store.blocks[orphanParent]? = none
  -- Each held block with an unknown parent sits at or below every held block.
  orphansLe : ∀ (root other : Root) (orphan otherBlock : ForkedBeaconBlock preset),
    store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → orphan.slot ≤ otherBlock.slot
  -- Each held block with an unknown parent sits at or below the finalized epoch start.
  orphansLow : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
    store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
    orphan.slot ≤ boundary
  -- Each latest vote names a held block.
  votes : ∀ (validator : ValidatorIndex) (message : ForkedLatestMessage),
    store.latestMessages[validator]? = some message →
    ∃ voted, store.blocks[message.root]? = some voted
  -- The boosted root is zero or a held block.
  boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
    ∃ boosted, store.blocks[store.proposerBoostRoot]? = some boosted
  -- The voting source of each held block reads, and is no later than the current epoch.
  sources : ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch
  -- The store reads its current epoch `epoch`.
  epochOk : store.getCurrentStoreEpoch config = .ok epoch
  -- The current epoch leaves room for two more.
  room : epoch.toNat + 2 < 2 ^ 64
  -- The first slot of the finalized epoch is `boundary`.
  boundaryOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary

/-- A removal of descendants keeps the facts, the justified checkpoint and the checkpoint states. -/
private theorem HeadComputable.removeDescendants {orphanParent : Root} {epoch : Epoch}
    {boundary : Slot} (facts : HeadComputable config fork orphanParent epoch boundary store)
    {first : Root} {after : Store preset}
    -- The removal of `first` and its descendants returns `after`.
    (removed : store.removeDescendants fork first = .ok after) :
    -- The facts hold after the removal.
    HeadComputable config fork orphanParent epoch boundary after ∧
      -- The justified checkpoint and the checkpoint states stay.
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := by
  have linked := facts.linked.removeDescendants removed
  have back : ∀ {r : Root} {b : ForkedBeaconBlock preset}, after.blocks[r]? = some b →
      store.blocks[r]? = some b := fun f => blocks_of_removeDescendants removed f
  have unknown : after.blocks[orphanParent]? = none := by
    cases held : after.blocks[orphanParent]? with
    | none => rfl
    | some b => rw [← facts.unknown, back held]
  -- An orphan after the removal names the orphan parent, so it was an orphan before.
  have orphan : ∀ (r : Root) (b : ForkedBeaconBlock preset), after.blocks[r]? = some b →
      after.blocks[b.parentRoot]? = none → store.blocks[b.parentRoot]? = none := by
    intro r b f none
    rw [linked.orphan r b f none]
    exact facts.unknown
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
  · exact ⟨facts, rfl, rfl⟩
  have keep : ∀ {r : Root} {b : ForkedBeaconBlock preset}, store.blocks[r]? = some b →
      roots.contains r = false → (store.removeBlocks roots).blocks[r]? = some b := by
    intro r b f out
    rw [removeBlocks_blocks, out]
    simpa using f
  refine ⟨{ linked, unknown
            orphansLe := fun r o b ob f none g =>
              facts.orphansLe r o b ob (back f) (orphan r b f none) (back g)
            orphansLow := fun r b f none => facts.orphansLow r b (back f) (orphan r b f none)
            votes := fun v message f => ?_
            boost := ?_
            sources := fun r b f => ?_
            epochOk := facts.epochOk
            room := facts.room
            boundaryOk := facts.boundaryOk }, rfl, rfl⟩
  · -- A vote that stays names a block that stays.
    rw [removeBlocks_latestMessages] at f
    obtain ⟨found, kept⟩ := Option.filter_eq_some_iff.mp f
    obtain ⟨b, held⟩ := facts.votes v message found
    exact ⟨b, keep held (by simpa using kept)⟩
  · -- The boost of a removed block becomes the zero root.
    rw [removeBlocks_proposerBoostRoot]
    cases out : roots.contains store.proposerBoostRoot
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases facts.boost with zero | ⟨b, held⟩
      · exact .inl zero
      · exact .inr ⟨b, keep held out⟩
    · simp
  · -- The voting source of a block that stays reads the same entries.
    obtain ⟨source, ok, le⟩ := facts.sources r b (back f)
    refine ⟨source, ?_, le⟩
    have out : roots.contains r = false := by
      cases out : roots.contains r
      · rfl
      · rw [removeBlocks_blocks, out] at f
        cases f
    rw [← ok]
    unfold getVotingSource
    have blockEq : (store.removeBlocks roots).block r = store.block r := by
      rw [block_ok_iff.mpr f, block_ok_iff.mpr (back f)]
    have epochEq : (store.removeBlocks roots).getCurrentStoreEpoch config =
      store.getCurrentStoreEpoch config := rfl
    have stateEq : (store.removeBlocks roots).forkedBlockState r = store.forkedBlockState r := by
      unfold forkedBlockState
      rw [removeBlocks_blockStates, out]
      rfl
    rw [blockEq, epochEq, stateEq, removeBlocks_unrealizedJustifications, out]
    rfl

/-- Before Gloas, one invalid payload removal succeeds and keeps the facts. -/
private theorem HeadComputable.onInvalidPayload
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    -- The store has the facts.
    (facts : HeadComputable config fork orphanParent epoch boundary store)
    -- The reported block and its optional latest valid hash.
    (block : BeaconBlock preset fork) (latest : Option Hash32) {root : Root}
    -- The reported block has the root `root`.
    (hashed : SszType.hashTreeRoot block = .ok root) :
    -- The removal returns a store with the facts.
    ∃ after, store.onInvalidPayload block latest = .ok after ∧
      HeadComputable config fork orphanParent epoch boundary after ∧
      -- The justified checkpoint and the checkpoint states stay.
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := by
  have remove : ∀ first, ∃ after, store.removeDescendants fork first = .ok after ∧
      HeadComputable config fork orphanParent epoch boundary after ∧
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      after.checkpointStates = store.checkpointStates := fun first => by
    obtain ⟨after, ok⟩ := removeDescendants_ok (fork := fork) facts.linked.parentsBelow
      facts.orphansLe first
    exact ⟨after, ok, facts.removeDescendants ok⟩
  cases latest with
  | none =>
    rw [onInvalidPayload_of_none before hashed]
    exact remove root
  | some hash =>
    cases named : marksLatestValid hash block
    · obtain ⟨first, ok⟩ := firstInvalidBlock_exists facts.linked.parentsBelow hash root
        block.parentRoot
      rw [onInvalidPayload_of_unnamed before hashed named, ok]
      exact remove _
    · rw [onInvalidPayload_of_self before hashed named]
      exact ⟨store, rfl, facts, rfl, rfl⟩

/-- Before Gloas, a list of invalid payload removals succeeds and keeps the facts. -/
private theorem HeadComputable.foldlM_onInvalidPayload
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot} :
    -- Take reports and a store with the facts, where each reported block has a root.
    ∀ (invalid : List (BeaconBlock preset fork × Option Hash32)) {store : Store preset},
      HeadComputable config fork orphanParent epoch boundary store →
      (∀ report ∈ invalid, ∃ root, SszType.hashTreeRoot report.1 = .ok root) →
      -- The removals return, in turn, a store with the facts.
      ∃ after, invalid.foldlM (fun s report => s.onInvalidPayload report.1 report.2) store =
          .ok after ∧ HeadComputable config fork orphanParent epoch boundary after ∧
        -- The justified checkpoint and the checkpoint states stay.
        after.justifiedCheckpoint = store.justifiedCheckpoint ∧
        after.checkpointStates = store.checkpointStates
  | [], store, facts, _ => ⟨store, rfl, facts, rfl, rfl⟩
  | report :: rest, store, facts, hashed => by
    obtain ⟨root, rootOk⟩ := hashed report List.mem_cons_self
    obtain ⟨mid, midOk, midFacts, justified, states⟩ :=
      facts.onInvalidPayload before report.1 report.2 rootOk
    obtain ⟨after, ok, afterFacts, justified', states'⟩ :=
      HeadComputable.foldlM_onInvalidPayload before rest midFacts
        fun r mem => hashed r (List.mem_cons_of_mem _ mem)
    refine ⟨after, ?_, afterFacts, justified'.trans justified, states'.trans states⟩
    rw [List.foldlM_cons, midOk]
    exact ok

/-- Before Gloas, a store with the facts has a head exactly when it holds its justified block. -/
private theorem HeadComputable.getHead_ok_iff
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {orphanParent : Root} {epoch : Epoch} {boundary : Slot}
    -- The store has the facts.
    (facts : HeadComputable config fork orphanParent epoch boundary store)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost fits the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state has active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The head can be computed exactly when the justified block is held.
    store.blocks.contains store.justifiedCheckpoint.root = true ↔
      ∃ head, store.getHead config fork = .ok head := by
  constructor
  · -- A held justified block gives the viable nodes, and then the head.
    intro held
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at held
    obtain ⟨nodes, tree⟩ := getFilteredNodeTree_exists_of_bounds facts.linked.parentsBelow
      facts.epochOk facts.room facts.boundaryOk facts.orphansLow facts.sources
      (Option.isSome_iff_exists.mp held)
    exact getHead_exists_of_held before facts.linked.parentsBelow facts.orphansLe facts.votes
      facts.boost positive fits tree stateOk bounded
  · -- The head walk starts from the viable nodes of the justified block, which is held.
    rintro ⟨head, ok⟩
    unfold getHead at ok
    rw [bind_ok_iff] at ok
    obtain ⟨nodes, tree, -⟩ := ok
    obtain ⟨block, found⟩ := filterNodeTree_known tree
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl

/-- Before Gloas, invalid payload removals leave a head exactly when the justified block stays.

The removals run in turn on a store that the handlers build, with no handler after them.

When each reported block has a root, each removal succeeds and keeps the justified checkpoint. -/
theorem ForwardReachable.getHead_ok_iff_of_foldlM_onInvalidPayload
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The slot of the anchor block is the first slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The epoch of the latest 64-bit time plus two fits in 64 bits.
    (epochRoom : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) + 2 <
      2 ^ 64)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost fits the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state has active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- The invalid payload reports, each a block and an optional latest valid hash.
    (invalid : List (BeaconBlock preset fork × Option Hash32))
    -- Each reported block has a root.
    (hashed : ∀ report ∈ invalid, ∃ root, SszType.hashTreeRoot report.1 = .ok root) :
    -- The removals succeed, one after the other, and keep the justified checkpoint.
    ∃ after, invalid.foldlM (fun s report => s.onInvalidPayload report.1 report.2) store =
        .ok after ∧ after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      -- The head can then be computed exactly when the justified block is still held.
      (after.blocks.contains store.justifiedCheckpoint.root = true ↔
        ∃ head, after.getHead config fork = .ok head) := by
  -- The store that the handlers build has the facts.
  obtain ⟨epoch, boundary, epochOk, room, boundaryOk, orphansLow⟩ :=
    forward.orphans_le_finalizedStart sound slots anchorSlot anchorBoundary epochRoom
  have facts : HeadComputable config fork anchorBlock.parentRoot epoch boundary store :=
    { linked := forward.reachable.linked_of_unknown anchorSlot unknown
      unknown
      orphansLe := fun _ _ _ _ f orphan g => forward.reachable.orphans_le anchorSlot f orphan g
      orphansLow
      votes := forward.votes_held
      boost := forward.reachable.boostHeld.imp_right fun ⟨b, _, held, _⟩ => ⟨b, held⟩
      sources := fun _ _ found => forward.getVotingSource_le sound slots anchorSlot epochOk found
      epochOk
      room
      boundaryOk }
  -- The removals keep the facts, the justified checkpoint and its state.
  obtain ⟨after, ok, afterFacts, justified, states⟩ :=
    facts.foldlM_onInvalidPayload before invalid hashed
  have afterState : after.checkpointState after.justifiedCheckpoint = .ok ⟨fork, state⟩ := by
    rw [justified, ← stateOk]
    unfold checkpointState
    rw [states]
  have heads := afterFacts.getHead_ok_iff before positive fits afterState bounded
  rw [justified] at heads
  exact ⟨after, ok, justified, heads⟩

end Store

end EthLib.Consensus
