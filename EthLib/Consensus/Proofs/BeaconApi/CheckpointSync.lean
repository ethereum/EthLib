module

public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import all EthLib.Consensus.Proofs.ForkChoice.HeadAgreement
import all EthLib.Consensus.Proofs.ForkChoice.StoreAgreement
public import EthLib.Consensus.Proofs.BeaconApi.ValidatorData

/-!
# Proofs: checkpoint sync reaches the same finality, head, and vote data

Before Gloas, a node started from a finalized epoch-boundary checkpoint matches an older node.

Once it holds the blocks and votes on that chain, both share checkpoints, head, and vote data.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {fork : Fork}

/-- A walk to the start of an epoch gives the checkpoint read of its first block. -/
private theorem walk_checkpoint {store : Store preset fork} {node ancestor : ForkChoiceNode}
    {epoch : Epoch} {start : Slot}
    -- `start` is the first slot of `epoch`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The walk from the node to `start` ends at `ancestor`.
    (walk : store.getAncestor node start = .ok ancestor) :
    -- The checkpoint block of `epoch` from the root of the node is the root of `ancestor`.
    store.getCheckpointBlock node.root epoch = .ok ancestor.root := by
  have roots := Store.getAncestor_root (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor ⟨node.root, .pending⟩ start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    unfold Store.getCheckpointBlock
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨start, startOk, other, walked, roots.symm⟩

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- One block gives one state to one parent state, under one setting of the checks. -/
private theorem transition_same {engine engine' : ExecutionEngine preset fork}
    {state left right : BeaconState preset fork}
    {one two : SignedBeaconBlock preset fork}
    -- The two signed blocks carry the same block.
    (message : one.message = two.message)
    -- The transition under the first engine gives `left`.
    (lt : stateTransition config checks engine state one true = .ok left)
    -- The transition under the second engine gives `right`.
    (rt : stateTransition config checks engine' state two true = .ok right) :
    -- The two states are equal.
    left = right := by
  obtain ⟨leftRun, rfl⟩ := stateTransition_steps lt
  obtain ⟨rightRun, rfl⟩ := stateTransition_steps rt
  have lslots := leftRun.advancedOk
  have rslots := rightRun.advancedOk
  have lprocess := leftRun.block.processedOk
  have rprocess := rightRun.block.processedOk
  rw [message] at lslots lprocess
  have advanced := Except.ok.inj (lslots.symm.trans rslots)
  conv at lprocess => lhs; rw [advanced]
  exact agree_processBlock _ _ _ _ lprocess rprocess

/-- A store that starts at a block of another store gives every shared block the same state. -/
private theorem states_same
    -- The handlers build the old store from its anchor.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- They build the new store from the new anchor, with the same signature checks.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The new anchor block is at or before the slot of the new anchor state.
    (slot : firstBlock.slot ≤ firstState.slot)
    -- The old store does not hold the parent of its anchor block.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The new store does not hold the parent of its anchor block.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The new anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The old store holds the new anchor state at `first`.
    (stored : a.blockStates[first]? = some firstState)
    -- The old store holds every block of the new store.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    {root : Root} {x y : BeaconState preset fork}
    -- The old store holds `x` for `root`.
    (left : a.blockStates[root]? = some x)
    -- The new store holds `y` for it.
    (right : b.blockStates[root]? = some y) : x = y := by
  obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
  generalize bound : block.slot.toNat = n
  induction n using Nat.strong_induction_on generalizing root block x y with
  | _ n ih =>
    obtain ⟨y', foundY, atFirst, later⟩ := new.blockStatesFromParents held
    obtain rfl : y' = y := by simpa using foundY.symm.trans right
    by_cases same : block = firstBlock
    · obtain rfl : root = first := by
        have own := new.reachable.root held
        rw [same, hashed] at own
        exact (Except.ok.inj own).symm
      obtain rfl := atFirst same
      simpa using left.symm.trans stored
    obtain ⟨parentNew, _, engine, signed, rfl, message, parentRight, ranNew⟩ := later same
    obtain ⟨parent, parentHeld⟩ := new.reachable.known_of_blockState parentRight
    have notOld : block ≠ anchorBlock := by
      rintro rfl
      have := within _ _ parentHeld
      rw [absentOld] at this
      cases this
    obtain ⟨x', foundX, -, laterOld⟩ := old.blockStatesFromParents (within _ _ held)
    obtain rfl : x' = x := by simpa using foundX.symm.trans left
    obtain ⟨parentOld, _, engine', signed', rfl, message', parentLeft, ranOld⟩ := laterOld notOld
    have lower := new.reachable.parentsBelow slot absentNew _ _ _ held parentHeld
    obtain rfl := ih _ (bound ▸ UInt64.lt_iff_toNat_lt.mp lower) parentLeft parentRight parent
      parentHeld rfl
    exact transition_same (message'.trans message.symm) ranOld ranNew

/-- Two stores with one state of a checkpoint block read one state of the checkpoint. -/
private theorem targets_same {checks : SignatureChecks}
    -- The handlers build the old store from its anchor.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- They build the new store from the new anchor, with the same signature checks.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b) {target : Checkpoint}
    -- Both stores hold the same state, or none, for the checkpoint block.
    (states : a.blockStates[target.root]? = b.blockStates[target.root]?)
    {x y : BeaconState preset fork}
    -- The old store gives `x` as the state of the checkpoint.
    (left : a.checkpointState target = .ok x)
    -- The new store gives `y`.
    (right : b.checkpointState target = .ok y) :
    -- The two states are equal.
    x = y := by
  obtain ⟨base₁, slot₁, stored₁, boundary₁, cases₁⟩ :=
    old.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp left)
  obtain ⟨base₂, slot₂, stored₂, boundary₂, cases₂⟩ :=
    new.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp right)
  rw [states] at stored₁
  cases Option.some.inj (stored₁.symm.trans stored₂)
  cases Except.ok.inj (boundary₁.symm.trans boundary₂)
  rcases cases₁ with ⟨le₁, rfl⟩ | ⟨lt₁, run₁⟩ <;> rcases cases₂ with ⟨le₂, rfl⟩ | ⟨lt₂, run₂⟩
  · rfl
  · exact absurd le₁ (UInt64.not_le.mpr lt₂)
  · exact absurd le₂ (UInt64.not_le.mpr lt₁)
  · obtain ⟨_, rfl, r₁⟩ := run₁; obtain ⟨_, rfl, r₂⟩ := run₂; exact Except.ok.inj (r₁.symm.trans r₂)

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- Every walk to the slot of the anchor block or later succeeds. -/
private theorem walk_ok
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork}
    -- The store holds the block of the node.
    (held : store.blocks[node.root]? = some block) {slot : Slot}
    -- The slot is at or after the anchor block.
    (from_ : anchorBlock.slot ≤ slot) :
    -- The walk from the node to the slot succeeds.
    ∃ visited, store.getAncestor node slot = .ok visited :=
  Store.getAncestor_ok_of_orphans_le (fork := fork)
    (reachable.parentsBelow anchorSlot absent) (slot := slot)
    (fun root block held orphan => by
      by_cases same : block = anchorBlock
      · rw [same]; exact from_
      · obtain ⟨_, known, -⟩ := reachable.parent_of_ne_anchor anchorSlot held same
        rw [orphan] at known; cases known) held

/-- Every block of a store reads the anchor block as its checkpoint at the anchor epoch. -/
private theorem reads_first
    -- The store is reachable from the anchor.
    (new : Store.Reachable config firstState firstBlock b)
    -- The anchor block is at or before the slot of the anchor state.
    (slot : firstBlock.slot ≤ firstState.slot)
    -- The store does not hold the parent of the anchor block.
    (absent : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first) {epoch : Epoch}
    -- The anchor block is at the first slot of `epoch`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok firstBlock.slot) {root : Root}
    {block : BeaconBlock preset fork}
    -- The store holds a block at `root`.
    (held : b.blocks[root]? = some block) :
    -- The checkpoint block of `epoch` from `root` is the anchor block.
    b.getCheckpointBlock root epoch = .ok first := by
  obtain ⟨visited, walk⟩ := walk_ok new slot absent (node := ⟨root, .pending⟩) held
    (UInt64.le_refl _)
  obtain ⟨last, lastHeld, le⟩ := Store.getAncestor_le walk
  have same : last = firstBlock := by
    by_contra different
    obtain ⟨parent, parentHeld, lower⟩ := new.parent_of_ne_anchor slot lastHeld different
    have low := new.anchorSlot_le slot parentHeld
    exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt low (UInt64.lt_of_lt_of_le lower le))
  have own := new.root (same ▸ lastHeld)
  rw [hashed, Except.ok.injEq] at own
  rw [own]
  exact walk_checkpoint (node := ⟨root, .pending⟩) startOk walk

/-- Two stores with one block and state agree on its voting source when neither anchors on it. -/
private theorem source_two {root : Root} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork}
    -- The old store is reachable from its anchor.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The new store is reachable from the new anchor.
    (right : Store.Reachable config firstState firstBlock b)
    -- The root is not that of the old anchor block.
    (leftOff : SszType.hashTreeRoot anchorBlock ≠ .ok root)
    -- The root is not that of the new anchor block.
    (rightOff : SszType.hashTreeRoot firstBlock ≠ .ok root)
    -- The old store holds `block` at the root.
    (leftBlock : a.blocks[root]? = some block)
    -- The new store holds it too.
    (rightBlock : b.blocks[root]? = some block)
    -- The old store holds `state` for the root.
    (leftState : a.blockStates[root]? = some state)
    -- The new store holds `state` for it too.
    (rightState : b.blockStates[root]? = some state)
    -- Both stores are in the same current epoch.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config) :
    -- Both stores read the same voting source epoch for the root.
    (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch) := by
  obtain ⟨first, firstOk⟩ := Option.isSome_iff_exists.mp
    (left.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, leftBlock]))
  obtain ⟨second, secondOk⟩ := Option.isSome_iff_exists.mp
    (right.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, rightBlock]))
  have same : first.epoch = second.epoch := by
    obtain ⟨-, x, p, found₁, run₁, one⟩ :=
      (left.unrealizedJustification_origin firstOk).resolve_left fun h => leftOff h.1
    obtain ⟨-, y, q, found₂, run₂, two⟩ :=
      (right.unrealizedJustification_origin secondOk).resolve_left fun h => rightOff h.1
    obtain rfl := Option.some.inj (found₁.symm.trans leftState)
    obtain rfl := Option.some.inj (found₂.symm.trans rightState)
    rw [run₁, Except.ok.injEq] at run₂
    rw [one, two, run₂]
  simp only [Store.getVotingSource, Store.block_ok_iff.mpr leftBlock,
    Store.block_ok_iff.mpr rightBlock, clock, firstOk, secondOk, leftState,
    rightState, bind, Except.bind]
  cases b.getCurrentStoreEpoch config with
  | error fault => rfl
  | ok epoch =>
    dsimp only
    split
    · simp [pure, Except.pure, Except.map, same]
    · rfl

/-- Two stores give a node one score, when each vote counts for the node in both or in neither. -/
private theorem score_two (before : fork < .glamsterdam) {node : ForkChoiceNode}
    {state : BeaconState preset fork}
    -- Each vote of the old store answers whether it descends from the node.
    (left : ∀ (index : ValidatorIndex) (message : LatestMessage fork),
      a.latestMessages[index]? = some message →
      ∃ descends, a.isAncestor ⟨message.root, .pending⟩ node = .ok descends)
    -- Each vote of the new store answers whether it descends from the node.
    (right : ∀ (index : ValidatorIndex) (message : LatestMessage fork),
      b.latestMessages[index]? = some message →
      ∃ descends, b.isAncestor ⟨message.root, .pending⟩ node = .ok descends)
    -- Each validator's vote counts for the node in both stores or in neither.
    (same : ∀ index, a.voteCountsFor node index = b.voteCountsFor node index) :
    -- Both stores give the node the same score from the state.
    a.getAttestationScore node state = b.getAttestationScore node state := by
  have one := a.getAttestationScore_eq_of_checked (node := node) (state := state)
    (fun entry _ message held _ => by
      rw [Store.getSupportedNode_of_lt before]
      exact left entry.1 message held)
  have two := b.getAttestationScore_eq_of_checked (node := node) (state := state)
    (fun entry _ message held _ => by
      rw [Store.getSupportedNode_of_lt before]
      exact right entry.1 message held)
  simp only [same] at one
  exact one.trans two.symm

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b s t : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A checkpoint that a state justifies or finalizes, by itself or at the end of its epoch. -/
private def Names (state : BeaconState preset fork) (c : Checkpoint) : Prop :=
  c = state.currentJustifiedCheckpoint ∨ c = state.finalizedCheckpoint ∨
    ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
      (c = pulled.currentJustifiedCheckpoint ∨ c = pulled.finalizedCheckpoint)

/-- The block of a state reads each later checkpoint that the state names. -/
private theorem names_read
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock s)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (slot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state does not hash to the zero root.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The historical root window spans at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {root : Root} {state : BeaconState preset fork} {c : Checkpoint}
    -- The store holds `state` for `root`.
    (stored : s.blockStates[root]? = some state)
    -- The state names the checkpoint `c`.
    (names : Names state c)
    -- The checkpoint is after the anchor epoch.
    (later : getCurrentEpoch anchorState < c.epoch) :
    -- The checkpoint block of that epoch from `root` is the checkpoint root.
    s.getCheckpointBlock root c.epoch = .ok c.root := by
  refine ((reachable.getCheckpointBlock_of_blockState sound slot preset.slotsPerEpoch_toNat_pos
    window stored ?_ later).resolve_right notZero).1
  rcases names with same | same | ⟨pulled, run, same | same⟩
  · exact .inl (by simp [same])
  · exact .inl (by simp [same])
  · exact .inr ⟨pulled, run, by simp [same]⟩
  · exact .inr ⟨pulled, run, by simp [same]⟩

/-- The justified checkpoint of a store is that of its anchor, or a held state names it. -/
private theorem justified_from
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock s) :
    -- The justified checkpoint is the anchor checkpoint.
    (SszType.hashTreeRoot anchorBlock = .ok s.justifiedCheckpoint.root ∧
      s.justifiedCheckpoint.epoch = getCurrentEpoch anchorState) ∨
    -- Or a state that the store holds names it.
    ∃ (root : Root) (state : BeaconState preset fork),
      s.blockStates[root]? = some state ∧
      Names state s.justifiedCheckpoint := by
  rcases reachable.justified_origins _ (.inl rfl) with
    ⟨root, hashed, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
  · exact .inl (by rw [same]; exact ⟨hashed, rfl⟩)
  · exact .inr ⟨root, state, stored, .inl same⟩
  · exact .inr ⟨root, state, stored, .inr (.inr ⟨pulled, run, .inl same⟩)⟩

/-- The finalized checkpoint of a store is that of its anchor, or a held state names it. -/
private theorem finalized_from
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock s) :
    -- The finalized checkpoint is the anchor checkpoint.
    (SszType.hashTreeRoot anchorBlock = .ok s.finalizedCheckpoint.root ∧
      s.finalizedCheckpoint.epoch = getCurrentEpoch anchorState) ∨
    -- Or a state that the store holds names it.
    ∃ (root : Root) (state : BeaconState preset fork),
      s.blockStates[root]? = some state ∧
      Names state s.finalizedCheckpoint := by
  rcases reachable.finalized_origins _ (.inl rfl) with
    ⟨root, hashed, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
  · exact .inl (by rw [same]; exact ⟨hashed, rfl⟩)
  · exact .inr ⟨root, state, stored, .inr (.inl same)⟩
  · exact .inr ⟨root, state, stored, .inr (.inr ⟨pulled, run, .inr same⟩)⟩

/-- The justified epoch of a store is at most that of a store that holds the block behind it. -/
private theorem justified_carried
    -- The first store is built from its anchor by forward handlers.
    (from_ : Store.ForwardReachable config anchorState anchorBlock s)
    -- The second store is built from its anchor by forward handlers.
    (dest : Store.ForwardReachable config firstState firstBlock t)
    -- The second anchor state keeps the invariant of the state transition.
    (sound : Invariant firstState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Both stores are at the same current slot.
    (clock : s.getCurrentSlot config = t.getCurrentSlot config)
    -- The justified epoch of the second store is at least the epoch of the first anchor state.
    (base : getCurrentEpoch anchorState ≤ t.justifiedCheckpoint.epoch)
    -- The second store holds each block and state of the first that names its justified checkpoint.
    (carry : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), s.blocks[root]? = some block →
      s.blockStates[root]? = some state → Names state s.justifiedCheckpoint →
        t.blocks[root]? = some block ∧ t.blockStates[root]? = some state) :
    -- The justified epoch of the first store is at most that of the second.
    s.justifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch := by
  obtain ⟨current, currentOk⟩ := from_.exists_getCurrentSlot slots
  rcases from_.justified_origins_epoch preset.slotsPerEpoch_toNat_pos slots currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same]; exact base
  · obtain ⟨block, known⟩ := from_.reachable.known_of_blockState stored
    have held := (carry root block state known stored (.inl same)).2
    rw [same]
    exact dest.reachable.justified_le_of_blockState sound held
  · obtain ⟨blockHeld, stateHeld⟩ :=
      carry root _ state known stored (.inr (.inr ⟨pulled, run, .inl same⟩))
    rw [same]
    exact dest.justified_le_of_pulledUp sound preset.slotsPerEpoch_toNat_pos slots
      (clock ▸ currentOk) blockHeld stateHeld run earlier

/-- The finalized epoch of a store is at most that of a store that holds the block behind it. -/
private theorem finalized_carried
    -- The first store is built from its anchor by forward handlers.
    (from_ : Store.ForwardReachable config anchorState anchorBlock s)
    -- The second store is built from its anchor by forward handlers.
    (dest : Store.ForwardReachable config firstState firstBlock t)
    -- The second anchor state keeps the invariant of the state transition.
    (sound : Invariant firstState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Both stores are at the same current slot.
    (clock : s.getCurrentSlot config = t.getCurrentSlot config)
    -- The finalized epoch of the second store is at least the epoch of the first anchor state.
    (base : getCurrentEpoch anchorState ≤ t.finalizedCheckpoint.epoch)
    -- The second store holds each block and state of the first that names its finalized checkpoint.
    (carry : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), s.blocks[root]? = some block →
      s.blockStates[root]? = some state → Names state s.finalizedCheckpoint →
        t.blocks[root]? = some block ∧ t.blockStates[root]? = some state) :
    -- The finalized epoch of the first store is at most that of the second.
    s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch := by
  obtain ⟨current, currentOk⟩ := from_.exists_getCurrentSlot slots
  rcases from_.finalized_origins_epoch currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same]; exact base
  · obtain ⟨block, known⟩ := from_.reachable.known_of_blockState stored
    have held := (carry root block state known stored (.inr (.inl same))).2
    rw [same]
    exact (dest.reachable.ordered_finalized sound).2 held
  · obtain ⟨blockHeld, stateHeld⟩ :=
      carry root _ state known stored (.inr (.inr ⟨pulled, run, .inr same⟩))
    rw [same]
    exact dest.finalized_le_of_pulledUp sound (clock ▸ currentOk) blockHeld stateHeld run earlier

/-- Two checkpoints with one epoch are one, when each is the trusted one or named by a state. -/
private theorem one_checkpoint {trusted c d : Checkpoint}
    -- The two checkpoints share an epoch.
    (epochs : c.epoch = d.epoch)
    -- That epoch is at or after the trusted one.
    (low : trusted.epoch ≤ c.epoch)
    -- At the trusted epoch, both have the trusted root.
    (atFirst : c.epoch = trusted.epoch → c.root = trusted.root ∧ d.root = trusted.root)
    -- After it, they are equal.
    (above : trusted.epoch < c.epoch → c = d) :
    -- The two checkpoints are equal.
    c = d := by
  by_cases same : c.epoch = trusted.epoch
  · obtain ⟨one, two⟩ := atFirst same
    cases c; cases d
    simp_all
  · refine above (UInt64.lt_iff_toNat_lt.mpr ?_)
    have := UInt64.le_iff_toNat_le.mp low
    have : c.epoch.toNat ≠ trusted.epoch.toNat := fun h => same (UInt64.toNat_inj.mp h)
    omega

/-- A node started at a trusted checkpoint matches the older node's checkpoints. -/
private theorem checkpoints
    -- The handlers build the old store from its anchor.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- They build the new store from the new anchor, with the same signature checks.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The old anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The old anchor block is at or before the slot of the old anchor state.
    (oldSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The new anchor block is at or before the slot of the new anchor state.
    (newSlot : firstBlock.slot ≤ firstState.slot)
    -- The old anchor state does not hash to the zero root.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The historical root window spans at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The old store does not hold the parent of its anchor block.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The new store does not hold the parent of its anchor block.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The new anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The old store holds the new anchor state at `first`.
    (stored : a.blockStates[first]? = some firstState)
    -- The new anchor block is at the first slot of the epoch of the new anchor state.
    (startOk : computeStartSlotAtEpoch preset (getCurrentEpoch firstState) = .ok firstBlock.slot)
    -- The old anchor epoch is before that epoch.
    (older : getCurrentEpoch anchorState < getCurrentEpoch firstState)
    -- The finalized epoch of the old store is at least that epoch.
    (final : getCurrentEpoch firstState ≤ a.finalizedCheckpoint.epoch)
    -- The finalized block of the old store descends from the new anchor block.
    (finalRead : a.getCheckpointBlock a.finalizedCheckpoint.root (getCurrentEpoch firstState) =
      .ok first)
    -- The justified block of the old store descends from the new anchor block.
    (justRead : a.getCheckpointBlock a.justifiedCheckpoint.root (getCurrentEpoch firstState) =
      .ok first)
    -- The old store holds every block of the new store.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    -- The new store holds each block of the old store that descends from the new anchor block.
    (got : ∀ (root : Root) (block : BeaconBlock preset fork), a.blocks[root]? = some block →
      a.getCheckpointBlock root (getCurrentEpoch firstState) = .ok first →
        b.blocks[root]? = some block)
    -- Both stores are at the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- No two distinct checkpoints that held states of the old store name share an epoch after it.
    (single : ∀ (r r' : Root) (x y : BeaconState preset fork) (c d : Checkpoint),
      a.blockStates[r]? = some x → a.blockStates[r']? = some y →
      Names x c → Names y d → getCurrentEpoch firstState < c.epoch →
      c.epoch = d.epoch → c = d) :
    -- Both stores hold the same justified and the same finalized checkpoint.
    a.justifiedCheckpoint = b.justifiedCheckpoint ∧
      a.finalizedCheckpoint = b.finalizedCheckpoint := by
  have soundNew : Invariant firstState := (old.reachable.ordered sound).2 stored
  have orderA := old.reachable.finalized_le_justified sound
  have orderB := new.reachable.finalized_le_justified soundNew
  have lowB := new.reachable.anchor_le_finalized
  -- A state of the new node is the state of the old node.
  have back : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), b.blocks[root]? = some block →
      b.blockStates[root]? = some state →
        a.blocks[root]? = some block ∧ a.blockStates[root]? = some state := by
    intro root block state held right
    have known := within _ _ held
    obtain ⟨x, left, -⟩ := old.reachable.blockStatesFromParents known
    obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within left right
    exact ⟨known, left⟩
  -- A state of the old node behind a checkpoint on the trusted chain is at the new node.
  have carry : ∀ (c : Checkpoint), getCurrentEpoch firstState ≤ c.epoch →
      a.getCheckpointBlock c.root (getCurrentEpoch firstState) = .ok first →
      ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), a.blocks[root]? = some block →
        a.blockStates[root]? = some state → Names state c →
          b.blocks[root]? = some block ∧ b.blockStates[root]? = some state := by
    intro c le read root block state held left names
    have through := names_read old.reachable sound oldSlot notZero window left names
      (UInt64.lt_of_lt_of_le older le)
    have arrived := got root block held (by
      rw [Store.getCheckpointBlock_trans through le]; exact read)
    obtain ⟨y, right, -⟩ := new.reachable.blockStatesFromParents arrived
    obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within left right
    exact ⟨arrived, right⟩
  have lowA := UInt64.le_trans final orderA
  have olderLe := UInt64.le_of_lt older
  have justEpochs := UInt64.le_antisymm
    (justified_carried old.forwardReachable new.forwardReachable soundNew slots clock
      (UInt64.le_trans olderLe (UInt64.le_trans lowB orderB)) (carry _ lowA justRead))
    (justified_carried new.forwardReachable old.forwardReachable sound slots clock.symm
      lowA (fun root block state held right _ => back root block state held right))
  have finalEpochs := UInt64.le_antisymm
    (finalized_carried old.forwardReachable new.forwardReachable soundNew slots clock
      (UInt64.le_trans olderLe lowB) (carry _ final finalRead))
    (finalized_carried new.forwardReachable old.forwardReachable sound slots clock.symm
      final (fun root block state held right _ => back root block state held right))
  -- The checkpoint of the old node is named by one of its states.
  have ofOld : ∀ c : Checkpoint, getCurrentEpoch firstState ≤ c.epoch →
      ((SszType.hashTreeRoot anchorBlock = .ok c.root ∧ c.epoch = getCurrentEpoch anchorState) ∨
        ∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names state c) →
      ∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names state c := by
    rintro c le (⟨-, same⟩ | found)
    · exact absurd (same ▸ UInt64.lt_of_lt_of_le older le) (UInt64.lt_irrefl _)
    · exact found
  have join : ∀ c d : Checkpoint, c.epoch = d.epoch → getCurrentEpoch firstState ≤ c.epoch →
      a.getCheckpointBlock c.root (getCurrentEpoch firstState) = .ok first →
      (∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names state c) →
      ((SszType.hashTreeRoot firstBlock = .ok d.root ∧ d.epoch = getCurrentEpoch firstState) ∨
        ∃ (root : Root) (state : BeaconState preset fork),
      b.blockStates[root]? = some state ∧ Names state d) →
      c = d := by
    rintro c d epochs low read ⟨root, state, left, names⟩ other
    refine one_checkpoint (trusted := ⟨getCurrentEpoch firstState, first⟩) epochs low ?_ ?_
    · intro same
      dsimp only at same ⊢
      have through := names_read old.reachable sound oldSlot notZero window left names
        (UInt64.lt_of_lt_of_le older low)
      have own := Store.getCheckpointBlock_trans through (UInt64.le_refl _)
      rw [through, same, read, Except.ok.injEq] at own
      refine ⟨own, ?_⟩
      rcases other with ⟨anchored, -⟩ | ⟨root', state', right, names'⟩
      · exact Except.ok.inj (anchored.symm.trans hashed)
      · obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
        have moved := (back _ _ _ held right).2
        have reads := names_read old.reachable sound oldSlot notZero window moved names'
          (UInt64.lt_of_lt_of_le older (epochs ▸ low))
        have trusted := Store.getCheckpointBlock_of_blocks (within _ _)
          (reads_first new.reachable newSlot absentNew hashed startOk held)
        rw [← epochs, same, trusted, Except.ok.injEq] at reads
        exact reads.symm
    · intro above
      rcases other with ⟨-, same⟩ | ⟨root', state', right, names'⟩
      · rw [epochs, same] at above
        exact absurd above (UInt64.lt_irrefl _)
      · obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
        exact single _ _ _ _ _ _ left (back _ _ _ held right).2 names names' above epochs
  exact ⟨join _ _ justEpochs lowA justRead
      (ofOld _ lowA (justified_from old.reachable))
      (justified_from new.reachable),
    join _ _ finalEpochs final finalRead
      (ofOld _ final (finalized_from old.reachable))
      (finalized_from new.reachable)⟩

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A node with no child is its own head. -/
private theorem head_alone (before : fork < .glamsterdam) {root : Root} {head : ForkChoiceNode}
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    -- The store holds no child of `root`.
    (alone : ∀ (next : Root) (block : BeaconBlock preset fork),
      a.blocks[next]? = some block → block.parentRoot ≠ root)
    -- The filtered tree from the pending node of `root` is `nodes`.
    (tree : a.filterNodeTree config ⟨root, .pending⟩ = .ok nodes)
    -- The walk from that node over `nodes` gives `head`.
    (walk : a.getHeadFrom config tally nodes ⟨root, .pending⟩ = .ok head) :
    -- The head is that node.
    head = ⟨root, .pending⟩ := by
  rw [Store.filterNodeTree, bind_ok_iff] at tree
  obtain ⟨children, read, tree⟩ := tree
  have empty : children = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun child mem => ?_
    obtain ⟨-, block, held, parent⟩ := (Store.mem_getNodeChildren before read).mp mem
    exact alone _ _ held parent
  simp only [empty, List.isEmpty_nil, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at tree
  obtain ⟨viable, -, rfl⟩ := tree
  rcases Store.getHeadFrom_mem walk with same | mem
  · exact same
  · cases viable <;> simp_all

/-- A store started at a block of another, with its blocks and votes from there, picks the same head. -/
private theorem heads_two (before : fork < .glamsterdam)
    -- The handlers build the old store from its anchor.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- They build the new store from the new anchor, with the same signature checks.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The old anchor block is at or before the slot of the old anchor state.
    (oldSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The new anchor block is at or before the slot of the new anchor state.
    (newSlot : firstBlock.slot ≤ firstState.slot)
    -- The old store does not hold the parent of its anchor block.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The new store does not hold the parent of its anchor block.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The new anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The old store holds the new anchor block at `first`.
    (known : a.blocks[first]? = some firstBlock)
    -- The old store holds the new anchor state at `first`.
    (stored : a.blockStates[first]? = some firstState)
    {epoch : Epoch}
    -- The new anchor block is at the first slot of `epoch`.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok firstBlock.slot)
    -- The finalized epoch of the old store is at least `epoch`.
    (final : epoch ≤ a.finalizedCheckpoint.epoch)
    -- The finalized block of the old store descends from the new anchor block.
    (finalRead : a.getCheckpointBlock a.finalizedCheckpoint.root epoch = .ok first)
    -- The old store holds every block of the new store.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    -- The new store holds each block of the old store that descends from the new anchor block.
    (got : ∀ (root : Root) (block : BeaconBlock preset fork), a.blocks[root]? = some block →
      a.getCheckpointBlock root epoch = .ok first → b.blocks[root]? = some block)
    -- Both stores are at the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both stores hold the same justified checkpoint.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- Both stores hold the same finalized checkpoint.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- Both stores boost the same block root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- The justified block lies on the chain of the finalized block.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root a.finalizedCheckpoint.epoch =
      .ok a.finalizedCheckpoint.root)
    -- The justified block is at or after the first slot of the finalized epoch.
    (room : ∀ block start, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok start → start ≤ block.slot)
    -- Both stores record the same equivocating validators.
    (slashed : ∀ i : ValidatorIndex,
      a.equivocatingIndices.contains i = b.equivocatingIndices.contains i)
    -- Each validator that has not equivocated has the same latest vote in both stores.
    (votes : ∀ i : ValidatorIndex, a.equivocatingIndices.contains i = false →
      a.latestMessages[i]? = b.latestMessages[i]? ∨ b.latestMessages[i]? = none ∧
        ∀ message, a.latestMessages[i]? = some message →
          a.getCheckpointBlock message.root epoch ≠ .ok first)
    {headA headB : ForkChoiceNode}
    -- The old store selects `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The new store selects `headB`.
    (chosenB : b.getHead config = .ok headB) : headA = headB := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have heldA := fun (i : ValidatorIndex) (message : LatestMessage fork)
    (found : a.latestMessages[i]? = some message) => old.reachable.votes_held found
  have heldB := fun (i : ValidatorIndex) (message : LatestMessage fork)
    (found : b.latestMessages[i]? = some message) => new.reachable.votes_held found
  have epochs : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config := by
    simp only [Store.getCurrentStoreEpoch, clock]
  have firstLe : anchorBlock.slot ≤ firstBlock.slot := old.reachable.anchorSlot_le oldSlot known
  obtain ⟨start, base, finalOk, walk, -⟩ :=
    Store.getCheckpointBlock_walk_root chain
  have aboveFirst : firstBlock.slot ≤ start := by
    have one := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp finalOk).2
    rw [UInt64.le_iff_toNat_le, one, two]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp final)
  -- A block of the old store on the finalized chain is in the new store.
  have arrive : ∀ {root : Root} {block : BeaconBlock preset fork},
      a.blocks[root]? = some block → a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root → b.blocks[root]? = some block := by
    intro root block held read
    exact got root block held (by
      rw [Store.getCheckpointBlock_trans read final]; exact finalRead)
  have readBack : ∀ {root : Root} {block : BeaconBlock preset fork},
      b.blocks[root]? = some block → a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root →
      b.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root := by
    intro root block held read
    obtain ⟨visited, walked⟩ := walk_ok new.reachable newSlot absentNew
      (node := ⟨root, .pending⟩) held aboveFirst
    have mine := walk_checkpoint (node := ⟨root, .pending⟩) finalOk walked
    rw [Store.getCheckpointBlock_of_blocks (within _ _) mine, Except.ok.injEq] at read
    rw [mine, read]
  have rootOff : ∀ {next : Root} {block parent : BeaconBlock preset fork},
      b.blocks[next]? = some block → b.blocks[block.parentRoot]? = some parent →
        next ≠ first := by
    rintro next block parent held parentHeld rfl
    obtain rfl := Option.some.inj ((within _ _ held).symm.trans known)
    exact absurd (absentNew.symm.trans parentHeld) (by simp)
  -- The shared tree leaves out the new anchor block when it has no child, as its viability differs.
  have shared : Shared config fork (fun root => Tree fork a b start root ∧ (root ≠ first ∨
      ∃ (next : Root) (block : BeaconBlock preset fork),
        a.blocks[next]? = some block ∧ block.parentRoot = root)) a b := by
    have upA : ∀ root, Tree fork a b start root →
        ∀ (next : Root) (block : BeaconBlock preset fork),
        block.parentRoot = root → a.blocks[next]? = some block →
        b.blocks[next]? = some block ∧ Tree fork a b start next := by
      rintro root ⟨parent, heldLeft, -, above, readLeft, -⟩ next block rfl held
      obtain ⟨past, read⟩ :=
        read_child old.reachable oldSlot absentOld finalOk held heldLeft above readLeft
      have moved := arrive held read
      exact ⟨moved, block, held, moved, UInt64.le_of_lt past, read, readBack moved read⟩
    refine ⟨?_, ?_, ?_, ?_, fun gloas => absurd gloas later⟩
    · rintro root ⟨⟨block, one, two, -⟩, -⟩
      exact ⟨block, one, two⟩
    · exact fun root inside next block parent =>
        ⟨fun held => (upA root inside.1 next block parent held).1, within next block⟩
    · rintro root ⟨inside, -⟩ next block rfl held
      obtain ⟨moved, kept⟩ := upA _ inside next block rfl held
      obtain ⟨parent, -, parentHeld, -⟩ := inside
      exact ⟨kept, .inl (rootOff moved parentHeld)⟩
    · rintro node ⟨⟨block, one, two, -, readLeft, readRight⟩, off⟩ leaf
      replace off : node.root ≠ first := off.resolve_right fun ⟨next, child, held, parent⟩ => by
        have mem := (Store.mem_getNodeChildren (child := ⟨next, .pending⟩) before leaf).mpr
          ⟨rfl, child, held, parent⟩
        cases mem
      obtain ⟨x, stateLeft, -⟩ := old.reachable.blockStatesFromParents one
      obtain ⟨y, stateRight, -⟩ := new.reachable.blockStatesFromParents two
      obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within
        stateLeft stateRight
      have offFirst : SszType.hashTreeRoot firstBlock ≠ .ok node.root := fun same =>
        off (Except.ok.inj (same.symm.trans hashed))
      refine viable_same (source_two old.reachable new.reachable ?_ offFirst one two stateLeft
        stateRight epochs) epochs justified finalized (readLeft.trans readRight.symm)
      intro same
      have notFirst : block ≠ firstBlock := fun eq => offFirst (new.reachable.root (eq ▸ two))
      obtain ⟨parent, parentHeld, -⟩ := new.reachable.parent_of_ne_anchor newSlot two notFirst
      obtain ⟨anchorRoot, anchored, anchorFound⟩ := old.reachable.anchor_known
      obtain rfl := Except.ok.inj (anchored.symm.trans same)
      obtain eq := Option.some.inj (one.symm.trans anchorFound)
      rw [eq] at parentHeld
      exact absurd (absentOld.symm.trans (within _ _ parentHeld)) (by simp)
  obtain ⟨justifiedBlock, justifiedHeld, -⟩ := Store.getAncestor_ok_cases walk
  have inside : Tree fork a b start a.justifiedCheckpoint.root := by
    have moved := arrive justifiedHeld chain
    exact ⟨justifiedBlock, justifiedHeld, moved, room _ _ justifiedHeld finalOk, chain,
      readBack moved chain⟩
  have copyA := chosenA
  have copyB := chosenB
  simp only [Store.getHead, Store.getFilteredNodeTree, later, false_and, ↓reduceIte,
    bind_ok_iff] at copyA copyB
  obtain ⟨nodes, treeA, walkA⟩ := copyA
  obtain ⟨nodes', treeB, walkB⟩ := copyB
  rw [← justified] at treeB walkB
  -- A justified block with no child is the head of both nodes.
  by_cases child : ∃ (next : Root) (block : BeaconBlock preset fork),
      a.blocks[next]? = some block ∧
      block.parentRoot = a.justifiedCheckpoint.root
  swap
  · push Not at child
    rw [head_alone before child treeA walkA,
      head_alone before (fun next block held => child next block (within _ _ held)) treeB walkB]
  have trees := filter_eq shared ⟨a.justifiedCheckpoint.root, .pending⟩ ⟨inside, .inr child⟩
  obtain rfl := Except.ok.inj (treeA.symm.trans (trees.trans treeB))
  by_cases lone : ∀ x ∈ nodes, x = ⟨a.justifiedCheckpoint.root, .pending⟩
  · have endA : headA = ⟨a.justifiedCheckpoint.root, .pending⟩ :=
      (Store.getHeadFrom_mem walkA).elim id (lone _)
    have endB : headB = ⟨a.justifiedCheckpoint.root, .pending⟩ :=
      (Store.getHeadFrom_mem walkB).elim id (lone _)
    rw [endA, endB]
  push Not at lone
  obtain ⟨other, member, differs⟩ := lone
  obtain ⟨baseA, baseAOk⟩ := Store.checkpointState_justified_of_getHead treeA chosenA member
    differs (fun gloas => absurd gloas later)
  obtain ⟨baseB, baseBOk⟩ := Store.checkpointState_justified_of_getHead
    (store := b) (by rw [Store.getFilteredNodeTree, ← justified]; exact treeB) chosenB member
    (by rw [← justified]; exact differs) (fun gloas => absurd gloas later)
  rw [← justified] at baseBOk
  have baseStates : a.blockStates[a.justifiedCheckpoint.root]? =
      b.blockStates[a.justifiedCheckpoint.root]? := by
    have moved := arrive justifiedHeld chain
    obtain ⟨x, stateLeft, -⟩ := old.reachable.blockStatesFromParents justifiedHeld
    obtain ⟨y, stateRight, -⟩ := new.reachable.blockStatesFromParents moved
    rw [stateLeft, stateRight, states_same old new newSlot absentOld absentNew hashed stored within
      stateLeft stateRight]
  obtain rfl := targets_same old new baseStates baseAOk baseBOk
  have tallyA : a.justifiedTally = .ok (a.tallyVotes baseA) := by
    simp only [Store.justifiedTally, baseAOk, bind, Except.bind, pure, Except.pure]
  have tallyB : b.justifiedTally = .ok (b.tallyVotes baseA) := by
    simp only [Store.justifiedTally, ← justified, baseBOk, bind, Except.bind, pure, Except.pure]
  refine walk_eq shared nodes ?_ ⟨a.justifiedCheckpoint.root, .pending⟩ ⟨inside, .inr child⟩ walkA
    walkB
  rintro ⟨root, status⟩ member ⟨⟨block, one, two, above, readLeft, -⟩, -⟩ x y weighA weighB
  -- Before Gloas each node of the filtered tree is pending.
  obtain rfl : status = .pending := by
    rcases (Store.filterNodeTree_parent before rfl treeA _ member).2 with same | ⟨pending, -⟩
    · cases same; rfl
    · exact pending
  suffices weight : a.getWeight config (.ok (a.tallyVotes baseA)) ⟨root, .pending⟩ =
      b.getWeight config (.ok (b.tallyVotes baseA)) ⟨root, .pending⟩ by
    rw [tallyA] at weighA
    rw [tallyB] at weighB
    simp only [Store.weighNode, Store.tiebreaker, later, ↓reduceDIte, weight] at weighA weighB
    exact Except.ok.inj (weighA.symm.trans weighB)
  have slotLe : firstBlock.slot ≤ block.slot := UInt64.le_trans aboveFirst above
  have trusted : a.getCheckpointBlock root epoch = .ok first := by
    rw [Store.getCheckpointBlock_trans readLeft final]; exact finalRead
  -- A block of the new node answers alike in both stores.
  have answer : ∀ {voted : Root} {x : BeaconBlock preset fork}, b.blocks[voted]? = some x →
      ∃ descends, a.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends ∧
        b.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends := by
    intro voted x held
    obtain ⟨visited, walked⟩ := walk_ok new.reachable newSlot absentNew
      (node := ⟨voted, .pending⟩) held slotLe
    refine ⟨visited == ⟨root, .pending⟩, ?_, ?_⟩
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr one,
        Store.getAncestor_of_blocks (within _ _) walked, later, ↓reduceIte, bind, Except.bind, pure,
        Except.pure]
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr two, walked, later,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have answerOld : ∀ {voted : Root} {x : BeaconBlock preset fork}, a.blocks[voted]? = some x →
      ∃ descends, a.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends ∧
        (descends = true → a.getCheckpointBlock voted epoch = .ok first) := by
    intro voted x held
    obtain ⟨visited, walked⟩ := walk_ok old.reachable oldSlot absentOld
      (node := ⟨voted, .pending⟩) held (UInt64.le_trans firstLe slotLe)
    refine ⟨visited == ⟨root, .pending⟩, ?_, fun same => ?_⟩
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr one, walked, later,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
    · obtain rfl := beq_iff_eq.mp same
      obtain ⟨start', last, startOk', walk', rfl⟩ :=
        Store.getCheckpointBlock_walk_root trusted
      obtain rfl := Except.ok.inj (startOk.symm.trans startOk')
      exact walk_checkpoint (node := ⟨voted, .pending⟩) startOk
        ((Store.getAncestor_trans slotLe walked).trans walk')
  have decision : a.isPreviousSlotPayloadDecision config ⟨root, .pending⟩ =
      b.isPreviousSlotPayloadDecision config ⟨root, .pending⟩ := by
    simp only [Store.isPreviousSlotPayloadDecision, Store.block_ok_iff.mpr one,
      Store.block_ok_iff.mpr two, clock]
  refine weight_same (fun g => absurd g later) decision (score_two before ?_ ?_ ?_) boost ?_ ?_
  · intro index message held
    obtain ⟨x, found⟩ := heldA _ _ held
    obtain ⟨descends, ok, -⟩ := answerOld found
    exact ⟨descends, ok⟩
  · intro index message held
    obtain ⟨x, found⟩ := heldB _ _ held
    obtain ⟨descends, -, ok⟩ := answer found
    exact ⟨descends, ok⟩
  · intro index
    simp only [Store.voteCountsFor, ← slashed]
    cases counted : a.equivocatingIndices.contains index with
    | true => cases a.latestMessages[index]? <;> cases b.latestMessages[index]? <;> simp
    | false =>
      rcases votes index counted with same | ⟨none, stale⟩
      · rw [← same]
        cases held : a.latestMessages[index]? with
        | none => rfl
        | some message =>
          obtain ⟨x, found⟩ := heldB _ _ (same.symm.trans held)
          obtain ⟨descends, left, right⟩ := answer found
          simp only [Store.getSupportedNode_of_lt before, bind, Except.bind, left, right]
      · rw [none]
        cases held : a.latestMessages[index]? with
        | none => rfl
        | some message =>
          obtain ⟨x, found⟩ := heldA _ _ held
          obtain ⟨descends, left, reads⟩ := answerOld found
          cases descends with
          | false => simp [Store.getSupportedNode_of_lt before, bind, Except.bind, left]
          | true => exact absurd (reads rfl) (stale message held)
  · intro boosted
    obtain ⟨y, -, heldBoost, -⟩ :=
      new.reachable.proposerBoostRoot_held.resolve_left (boost ▸ boosted)
    obtain ⟨descends, left, right⟩ := answer heldBoost
    rw [boost, left, right]
  · simp only [Store.getProposerScore, ← justified, baseAOk, baseBOk]

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- Two nodes with one head, one head block and one head state give one vote to sign. -/
private theorem answer_same {head : ForkChoiceNode} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork}
    -- The old store selects `head`.
    (headA : a.getHead config = .ok head)
    -- The new store selects it too.
    (headB : b.getHead config = .ok head)
    -- The old store holds `block` at the head root.
    (blockA : a.blocks[head.root]? = some block)
    -- The new store holds it too.
    (blockB : b.blocks[head.root]? = some block)
    -- The old store holds `state` for the head root.
    (stateA : a.blockStates[head.root]? = some state)
    -- The new store holds `state` for it too.
    (stateB : b.blockStates[head.root]? = some state)
    -- Both stores are at the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    {here there : OptimisticStore preset fork} {slot : Slot} {index : CommitteeIndex}
    {one two : AttestationData}
    -- The old store answers the request with `one`.
    (left : BeaconApi.produceAttestationData config a here slot index = .ok one)
    -- The new store answers the same request with `two`.
    (right : BeaconApi.produceAttestationData config b there slot index = .ok two) :
    -- The two answers are the same data.
    one = two := by
  unfold BeaconApi.produceAttestationData at left right
  simp only [headA, headB, blockA, blockB, stateA, stateB, clock, Except.mapError, bind,
    Except.bind] at left right
  cases first : BeaconApi.checkNodeVerified config here head with
  | error fault => simp [first] at left
  | ok _ =>
    cases second : BeaconApi.checkNodeVerified config there head with
    | error fault => simp [second] at right
    | ok _ =>
      simp only [first] at left
      simp only [second] at right
      exact Except.ok.inj (left.symm.trans right)

/-- A node started from a recent finalized checkpoint matches an older node.

Once it holds the blocks and votes on that chain, checkpoints, head, and vote data agree. -/
theorem checkpointSync_same_head_and_finality
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The old node is reached from its anchor state and block.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- The new node is reached from the checkpoint-sync state and block.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The old anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState)
    -- The old anchor state has a nonzero hash tree root.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- Each anchor block is at or before the slot of its anchor state.
    (oldSlot : anchorBlock.slot ≤ anchorState.slot) (newSlot : firstBlock.slot ≤ firstState.slot)
    -- The old node does not hold the parent of its anchor block.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The historical root window spans at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {start : Epoch}
    -- The new anchor state is in epoch `start`.
    (atStart : getCurrentEpoch firstState = start)
    {first : Root}
    -- The new anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The old node holds the new anchor block at `first`.
    (known : a.blocks[first]? = some firstBlock)
    -- The old node holds the new anchor state at `first`.
    (stored : a.blockStates[first]? = some firstState)
    -- The new anchor block is at the first slot of epoch `start`.
    (startOk : computeStartSlotAtEpoch preset start = .ok firstBlock.slot)
    -- The old anchor epoch is strictly earlier than `start`.
    (older : getCurrentEpoch anchorState < start)
    {justified finalized : Checkpoint}
    -- The old node has justified checkpoint `justified`.
    (atJustified : a.justifiedCheckpoint = justified)
    -- The old node has finalized checkpoint `finalized`.
    (atFinalized : a.finalizedCheckpoint = finalized)
    -- The finalized epoch is at least `start`.
    (final : start ≤ finalized.epoch)
    -- The finalized block descends from the new anchor block: its checkpoint at `start` is `first`.
    (finalRead : a.getCheckpointBlock finalized.root start = .ok first)
    -- The justified block's checkpoint at the finalized epoch is the finalized root.
    (chain : a.getCheckpointBlock justified.root finalized.epoch = .ok finalized.root)
    -- The justified block is not earlier than the start slot of the finalized epoch.
    (room : ∀ block slot, a.blocks[justified.root]? = some block →
      computeStartSlotAtEpoch preset finalized.epoch = .ok slot → slot ≤ block.slot)
    {named : Checkpoint → Prop}
    -- `named` holds every justified and finalized checkpoint of old-node states and pull-ups.
    (naming : ∀ (root : Root) (held state : BeaconState preset fork),
      a.blockStates[root]? = some held →
      state = held ∨ processJustificationAndFinalization held = .ok state →
        named state.currentJustifiedCheckpoint ∧ named state.finalizedCheckpoint)
    -- No two distinct named checkpoints share an epoch after `start`.
    (single : ∀ c d, named c → named d → start < c.epoch → c.epoch = d.epoch → c = d)
    -- The new node holds exactly the old node's blocks whose checkpoint at `start` is `first`.
    (synced : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block ↔
        a.blocks[root]? = some block ∧ a.getCheckpointBlock root start = .ok first)
    -- Both nodes are at the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both nodes have the same proposer boost root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- Both nodes record the same equivocating validators.
    (slashed : ∀ i : ValidatorIndex,
      a.equivocatingIndices.contains i = b.equivocatingIndices.contains i)
    -- Each validator that has not equivocated has the same latest vote in both nodes.
    (votes : ∀ i : ValidatorIndex, a.equivocatingIndices.contains i = false →
      a.latestMessages[i]? = b.latestMessages[i]? ∨
        -- Or the new node has none, and the old node's vote is off the chain of `first`.
        b.latestMessages[i]? = none ∧ ∀ message, a.latestMessages[i]? = some message →
          a.getCheckpointBlock message.root start ≠ .ok first)
    {headA headB : ForkChoiceNode}
    -- The old node selects `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The new node selects `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Then they agree on what is justified, on what is final and on the head.
    b.justifiedCheckpoint = justified ∧ b.finalizedCheckpoint = finalized ∧ headA = headB ∧
      -- A validator that asks both nodes for its vote gets one and the same data to sign.
      ∀ (here there : OptimisticStore preset fork) slot index one two,
        BeaconApi.produceAttestationData config a here slot index = .ok one →
        BeaconApi.produceAttestationData config b there slot index = .ok two → one = two := by
  subst atStart atJustified atFinalized
  have within := fun root block held => ((synced root block).mp held).1
  have got := fun root block held read => (synced root block).mpr ⟨held, read⟩
  -- The parent of the new anchor block is before `start`, so the new node does not hold it.
  have absentNew : b.blocks[firstBlock.parentRoot]? = none := by
    cases held : b.blocks[firstBlock.parentRoot]? with
    | none => rfl
    | some parent =>
      obtain ⟨heldA, read⟩ := (synced _ _).mp held
      have lower := old.reachable.parentsBelow oldSlot absentOld _ _ _ known heldA
      obtain ⟨_, ancestor, startOk', walk, rfl⟩ := Store.getCheckpointBlock_walk_root read
      obtain rfl := Except.ok.inj (startOk.symm.trans startOk')
      rw [Store.getAncestor_of_le heldA (UInt64.le_of_lt lower), Except.ok.injEq] at walk
      subst walk
      obtain rfl := Option.some.inj (heldA.symm.trans known)
      exact absurd lower (UInt64.lt_irrefl _)
  have justRead : a.getCheckpointBlock a.justifiedCheckpoint.root
      (getCurrentEpoch firstState) = .ok first := by
    rw [Store.getCheckpointBlock_trans chain final]; exact finalRead
  have mem : ∀ (root : Root) (held : BeaconState preset fork) (c : Checkpoint),
      a.blockStates[root]? = some held → Names held c → named c := by
    intro root held c found names
    rcases names with rfl | rfl | ⟨pulled, run, rfl | rfl⟩
    · exact (naming _ _ _ found (.inl rfl)).1
    · exact (naming _ _ _ found (.inl rfl)).2
    · exact (naming _ _ _ found (.inr run)).1
    · exact (naming _ _ _ found (.inr run)).2
  obtain ⟨justified, finalized⟩ := checkpoints old new sound oldSlot newSlot notZero slots window
    absentOld absentNew hashed stored startOk older final finalRead justRead within got clock
    (fun _ _ _ _ c d hx hy cx dy => single c d (mem _ _ _ hx cx) (mem _ _ _ hy dy))
  have oneHead : headA = headB := heads_two before old new oldSlot newSlot absentOld absentNew
    hashed known stored startOk final finalRead within got clock justified finalized boost chain
    room slashed votes chosenA chosenB
  refine ⟨justified.symm, finalized.symm, oneHead,
    fun here there slot index one two left right => ?_⟩
  subst oneHead
  obtain ⟨block, heldB⟩ := Store.getHead_known chosenB
  have heldA := within _ _ heldB
  obtain ⟨x, stateA, -⟩ := old.reachable.blockStatesFromParents heldA
  obtain ⟨y, stateB, -⟩ := new.reachable.blockStatesFromParents heldB
  obtain rfl := states_same old new newSlot absentOld absentNew hashed stored
    within stateA stateB
  exact answer_same chosenA chosenB heldA heldB stateA stateB clock left right

end


end EthLib.Consensus.BeaconApi
