module

public import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync

/-!
# Proofs: the two stores of optimistic sync through imports and invalidations

A node keeps a store of the fork choice and an optimistic store.

This module steps both stores through handlers, imports, validations and invalidations.

The steps come in any order.

Along the steps the two stores keep the premises of the relation between their removals.

Both removals of an invalid payload then succeed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace OptimisticStore

variable (config : Config) (anchorState : BeaconState preset fork)
  (anchorBlock : BeaconBlock preset fork) in
/-- An optimistic store and a fork choice store of one node, from an anchor, at every fork.

Each step below changes one store or both, and the steps come in any order. -/
inductive Interleaved : OptimisticStore preset fork → Store preset → Prop where
  /-- A reachable store, with an optimistic store of the same blocks whose roots it knows.

  The store must not know the parent root of the anchor. -/
  | start {optimistic : OptimisticStore preset fork} {store : Store preset} :
    Store.ReachableAt config anchorState anchorBlock store →
      store.blocks[anchorBlock.parentRoot]? = none →
      (∀ root : Root,
        store.blocks[root]? = (optimistic.blocks[root]?).map (Forked.mk fork)) →
      (∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root) →
      Interleaved optimistic store
  /-- Any fork choice store with the same blocks and states, such as the store after a tick. -/
  | frame {optimistic : OptimisticStore preset fork} {store after : Store preset} :
    Interleaved optimistic store → after.blocks = store.blocks →
      after.blockStates = store.blockStates → Interleaved optimistic after
  /-- A new block that both stores take at its root.

  The guide gives no rule that inserts a block by root, so this step is a choice of EthLib.

  The root is not optimistic yet; a later step may mark it, a modelling choice.

  Its root must differ from the parent root of the anchor. -/
  | importBlock {optimistic : OptimisticStore preset fork} {store after : Store preset}
      {checks : SignatureChecks} {sources : BlockSources preset fork}
      {signed : SignedBeaconBlock preset fork} {root : Root} :
    Interleaved optimistic store → SszType.hashTreeRoot signed.message = .ok root →
      store.blocks[root]? = none → store.onBlock config checks sources signed = .ok after →
      root ≠ anchorBlock.parentRoot →
      Interleaved { optimistic with blocks := optimistic.blocks.insert root signed.message } after
  /-- A block that the fork choice store knows, marked as imported optimistically.

  Its root joins the optimistic roots.

  From Bellatrix to Fulu the guide marks such a block by its root.

  From Gloas the guide tracks its payload hash, and the payload comes in an envelope.

  The fork choice side of the envelope is a step with the same blocks and states. -/
  | importPayload {optimistic : OptimisticStore preset fork} {store : Store preset}
      {root : Root} :
    Interleaved optimistic store → store.blocks.contains root →
      Interleaved { optimistic with optimisticRoots := root :: optimistic.optimisticRoots } store
  /-- Any new head of the optimistic store, such as the head after a run of the fork choice. -/
  | head {optimistic : OptimisticStore preset fork} {store : Store preset}
      {head : ForkChoiceNode} :
    Interleaved optimistic store → Interleaved { optimistic with head := head } store
  /-- A payload that the execution layer finds valid. -/
  | validated {optimistic kept : OptimisticStore preset fork} {store : Store preset}
      {root : Root} :
    Interleaved optimistic store → optimistic.onValidPayload root = .ok kept →
      Interleaved kept store
  /-- From Gloas, an invalid payload that both stores remove from one first invalid block. -/
  | invalidated {optimistic kept : OptimisticStore preset fork} {store after : Store preset}
      {first : Root} (gloas : .glamsterdam ≤ fork) :
    Interleaved optimistic store → optimistic.onInvalidatedPayload first = .ok kept →
      store.removeFullDescendants fork first = .ok after → Interleaved kept after
  /-- Before Gloas, an invalid payload that both stores remove from one first invalid block. -/
  | invalidatedBefore {optimistic kept : OptimisticStore preset fork}
      {store after : Store preset} {first : Root} (before : fork < .glamsterdam) :
    Interleaved optimistic store → optimistic.onInvalidatedPayload first = .ok kept →
      store.removeDescendants fork first = .ok after → Interleaved kept after

/-- The facts that the steps keep, with the parent root of the anchor as the orphan parent. -/
private structure InterleavedHolds (optimistic : OptimisticStore preset fork)
    (store : Store preset) (orphanParent : Root) : Prop where
  closed : optimistic.AncestorClosed store
  linked : store.Linked fork orphanParent
  unknown : store.blocks[orphanParent]? = none
  hashes : store.StatesKeepBidHashes fork
  bids : store.LinkedBids fork
  tracked : ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root
  orphansLe : ∀ (root other : Root) (block otherBlock : ForkedBeaconBlock preset),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot
  only : ∀ {root : Root} {forked : ForkedBeaconState preset},
    store.blockStates[root]? = some forked → forked.fork = fork

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- A new block in both stores keeps the facts. -/
private theorem InterleavedHolds.importBlock
    -- The two stores, the store after, the orphan parent, the inputs of the block and its root.
    {optimistic : OptimisticStore preset fork}
    {store after : Store preset} {orphanParent : Root} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    -- The two stores keep the facts, with the given orphan parent.
    (holds : InterleavedHolds optimistic store orphanParent)
    -- The new block has the root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The store does not know that root.
    (fresh : store.blocks[root]? = none)
    -- The block handler takes the signed block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The root differs from the orphan parent.
    (notOrphanParent : root ≠ orphanParent) :
    -- The optimistic store with the new block at its root and the store after keep the facts.
    InterleavedHolds { optimistic with blocks := optimistic.blocks.insert root signed.message }
      after orphanParent := by
  obtain ⟨closed, linked, unknownBefore, hashes, bids, tracked, orphansLe, only⟩ := holds
  have new : ¬ store.blocks.contains root := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
  obtain ⟨blocks, pre, state, parentState, transition, states⟩ :=
    Store.onBlock_insert rooted new added
  -- Every state of the store is of the fork, so the transition crosses no upgrade.
  obtain ⟨preFork, pre⟩ := pre
  obtain rfl : fork = preFork := (only parentState).symm
  obtain ⟨earlier, atSlot⟩ :=
    stateTransition_slot (stateTransition_of_stateTransitionAcross transition)
  -- The store still does not know the orphan parent, which differs from the new root.
  have unknown : after.blocks[orphanParent]? = none := by
    rw [blocks, getElem?_insert_root]
    simp [notOrphanParent, unknownBefore]
  -- The parent of the new block has a state, so both stores know it, with the same block.
  obtain ⟨parent, parentKnown, -⟩ := linked.stateAfter _ _ parentState
  obtain ⟨parent, rfl, parentOptimistic⟩ := closed.found parentKnown
  have parentNe : signed.message.parentRoot ≠ root := fun same => by
    rw [same, fresh] at parentKnown
    cases parentKnown
  have imported :
      ({ optimistic with blocks := optimistic.blocks.insert root signed.message } :
        OptimisticStore preset fork).blocks =
      optimistic.blocks.insert root signed.message := rfl
  have linkedAfter := linked.insert (block := ⟨fork, signed.message⟩) fresh notOrphanParent
    parentState earlier atSlot blocks states
  refine ⟨⟨fun r b found => ?_, fun r b p found parentFound => ?_⟩, linkedAfter, unknown,
    hashes.onBlock added, bids.onBlock hashes only linked.orphan unknown added, fun r member => ?_,
    fun r o b ob found orphan otherFound => ?_, fun found => ?_⟩
  · -- Each block of the fork choice is in the optimistic store, the new one at its root.
    rw [blocks, getElem?_insert_root] at found
    rw [imported, getElem?_insert_root]
    split at found
    · rename_i same
      subst same
      simp only [↓reduceIte, Option.map_some]
      exact found
    · rename_i other
      simp only [other, ↓reduceIte]
      exact closed.kept r b found
  · -- Each known parent of a block of the fork choice is a block of the fork choice.
    rw [blocks, getElem?_insert_root] at found ⊢
    rw [imported, getElem?_insert_root] at parentFound
    split at found
    · -- The parent of the new block was known before, as the block that both stores hold.
      rename_i same
      simp only [Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and] at found
      subst found
      simp only [Ne.symm parentNe, ↓reduceIte] at parentFound ⊢
      rw [parentOptimistic, Option.some.injEq] at parentFound
      rw [parentKnown, parentFound]
    · by_cases hits : root = b.parentRoot
      · simp only [hits, ↓reduceIte, Option.some.injEq] at parentFound ⊢
        rw [parentFound]
      · simp only [hits, ↓reduceIte] at parentFound ⊢
        exact closed.parents r b p found parentFound
  · -- The optimistic roots stay, and the fork choice store still knows each of them.
    rw [blocks, Std.TreeMap.contains_insert]
    exact Bool.or_eq_true_iff.mpr (.inr (tracked r member))
  · -- An orphan of the new store was an orphan before, since the new block has a known parent.
    have parentAfter : after.blocks[signed.message.parentRoot]? = some ⟨fork, parent⟩ := by
      rw [blocks, getElem?_insert_root]
      simp only [Ne.symm parentNe, ↓reduceIte, parentKnown]
    have before : store.blocks[r]? = some b := by
      rw [blocks, getElem?_insert_root] at found
      split at found
      · rename_i same
        simp only [Option.some.injEq] at found
        subst found
        simp only [ForkedBeaconBlock.parentRoot_mk, parentAfter, reduceCtorEq] at orphan
      · exact found
    have orphanBefore : store.blocks[b.parentRoot]? = none := by
      cases known : store.blocks[b.parentRoot]? with
      | none => rfl
      | some q =>
        rw [blocks, getElem?_insert_root] at orphan
        split at orphan
        · cases orphan
        · rw [known] at orphan
          cases orphan
    rw [blocks, getElem?_insert_root] at otherFound
    split at otherFound
    · -- The new block sits above its parent, which sits at or above the orphan.
      simp only [Option.some.injEq] at otherFound
      subst otherFound
      have newFound : after.blocks[root]? = some ⟨fork, signed.message⟩ := by
        rw [blocks, getElem?_insert_root]
        simp only [↓reduceIte]
      exact UInt64.le_trans (orphansLe r _ b _ before orphanBefore parentKnown)
        (UInt64.le_of_lt (linkedAfter.parentsBelow root _ _ newFound parentAfter))
    · exact orphansLe r o b ob before orphanBefore otherFound
  · -- The new state is of the fork, as every state before.
    rw [states, getElem?_insert_root] at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      rfl
    · exact only found

/-- A store with only blocks of another keeps its unknown orphan parent and its orphan order. -/
private theorem InterleavedHolds.orphans_of_blocks
    -- The store, the store after and the orphan parent.
    {store after : Store preset}
    {orphanParent : Root}
    -- The store does not know the orphan parent.
    (unknown : store.blocks[orphanParent]? = none)
    -- Each known block with an unknown parent has a slot at most that of every known block.
    (orphansLe : ∀ (root other : Root) (block otherBlock : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot)
    -- Each block of the store after is a block of the store, at the same root.
    (kept : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      after.blocks[root]? = some block → store.blocks[root]? = some block)
    -- The store after is linked with that orphan parent.
    (linked : after.Linked fork orphanParent) :
    -- The store after does not know the orphan parent.
    after.blocks[orphanParent]? = none ∧
      -- There, each block with an unknown parent has a slot at most that of every known block.
      ∀ (root other : Root) (block otherBlock : ForkedBeaconBlock preset),
        after.blocks[root]? = some block → after.blocks[block.parentRoot]? = none →
        after.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot := by
  refine ⟨?_, fun r o b ob found orphan otherFound => ?_⟩
  · -- The store after keeps only blocks of the store before.
    cases found : after.blocks[orphanParent]? with
    | none => rfl
    | some block =>
      rw [kept _ _ found] at unknown
      cases unknown
  · -- An orphan after the removal names the orphan parent, so it was an orphan before.
    have named := linked.orphan r b found orphan
    exact orphansLe r o b ob (kept _ _ found) (named ▸ unknown) (kept _ _ otherFound)

/-- A removal of roots keeps only states of the store. -/
private theorem blockStates_of_removeBlocks {store : Store preset} {roots : List Root}
    {root : Root} {forked : ForkedBeaconState preset}
    (found : (store.removeBlocks roots).blockStates[root]? = some forked) :
    store.blockStates[root]? = some forked := by
  rw [Store.removeBlocks_blockStates] at found
  split at found
  · cases found
  · exact found

/-- The steps keep the facts, with the parent root of the anchor as the orphan parent. -/
private theorem Interleaved.holds
    -- The optimistic store and the store of the fork choice.
    {optimistic : OptimisticStore preset fork}
    {store : Store preset}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- The anchor block sits at or below the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- From Gloas, two hashes of the anchor state come from the bid of the anchor block.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      -- The latest block hash of the state is the block hash or the parent block hash of the bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid of the state has the block hash or the parent block hash of the bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    -- The two stores keep the facts, with the parent root of the anchor as the orphan parent.
    InterleavedHolds optimistic store anchorBlock.parentRoot := by
  induction interleaved with
  | start reachable unknown same tracked =>
    exact ⟨.of_eq same, reachable.linked_of_unknown anchorSlot unknown, unknown,
      reachable.statesKeepBidHashes anchorHashes, reachable.linkedBids anchorHashes unknown,
      tracked, fun _ _ _ _ found orphan otherFound =>
        reachable.orphans_le anchorSlot found orphan otherFound, reachable.fork_of_blockState⟩
  | frame _ blocks states holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    exact ⟨⟨fun r b found => closed.kept r b (blocks ▸ found),
        fun r b p found parentFound => blocks ▸ closed.parents r b p (blocks ▸ found) parentFound⟩,
      linked.of_maps blocks states, blocks ▸ unknown, hashes.of_maps blocks states,
      bids.of_blocks blocks,
      fun r member => blocks ▸ tracked r member, blocks ▸ orphansLe,
      fun found => only (states ▸ found)⟩
  | importBlock _ rooted fresh added notAnchorParent holds =>
    exact holds.importBlock rooted fresh added notAnchorParent
  | importPayload _ known holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    refine ⟨⟨closed.kept, closed.parents⟩, linked, unknown, hashes, bids, fun r member => ?_,
      orphansLe, only⟩
    -- The new optimistic root is a block of the fork choice store, by the premise of the step.
    rcases List.mem_cons.mp member with rfl | earlier
    · exact known
    · exact tracked r earlier
  | head _ holds =>
    -- The facts read only the blocks and the optimistic roots, which a new head keeps.
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    exact ⟨⟨closed.kept, closed.parents⟩, linked, unknown, hashes, bids, tracked, orphansLe,
      only⟩
  | validated _ validated holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    obtain ⟨ancestors, -, stays, -, blocks⟩ := OptimisticStore.onValidPayload_spec _ validated
    exact ⟨⟨fun r b found => blocks ▸ closed.kept r b found,
        fun r b p found parentFound => closed.parents r b p found (blocks ▸ parentFound)⟩,
      linked, unknown, hashes, bids, fun r member => tracked r ((stays r).mp member).1,
      orphansLe, only⟩
  | @invalidated _ _ _ after _ gloas _ invalidated removed holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    obtain ⟨closedAfter, bidsAfter, -, trackedAfter⟩ :=
      closed.onInvalidatedPayload_removeFullDescendants gloas bids linked.parentsBelow tracked
        invalidated removed
    have linkedAfter := linked.removeFullDescendants gloas removed
    obtain ⟨unknownAfter, orphansLeAfter⟩ := InterleavedHolds.orphans_of_blocks unknown orphansLe
      (fun _ _ found => Store.blocks_of_removeFullDescendants gloas removed found) linkedAfter
    -- The removal keeps only states of the store.
    have onlyAfter : ∀ {root : Root} {forked : ForkedBeaconState preset},
        after.blockStates[root]? = some forked → forked.fork = fork := fun found => by
      rcases Store.removeFullDescendants_eq gloas removed with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
      · exact only found
      · exact only (blockStates_of_removeBlocks found)
    exact ⟨closedAfter, linkedAfter, unknownAfter, hashes.removeFullDescendants gloas removed,
      bidsAfter, trackedAfter, orphansLeAfter, onlyAfter⟩
  | @invalidatedBefore _ _ _ after _ before _ invalidated removed holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe, only⟩ := holds
    obtain ⟨closedAfter, -, trackedAfter⟩ :=
      closed.onInvalidatedPayload_removeDescendants before linked.parentsBelow tracked
        invalidated removed
    have linkedAfter := linked.removeDescendants removed
    obtain ⟨unknownAfter, orphansLeAfter⟩ := InterleavedHolds.orphans_of_blocks unknown orphansLe
      (fun _ _ found => Store.blocks_of_removeDescendants removed found) linkedAfter
    -- The removal keeps only states of the store.
    have onlyAfter : ∀ {root : Root} {forked : ForkedBeaconState preset},
        after.blockStates[root]? = some forked → forked.fork = fork := fun found => by
      rcases Store.removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
      · exact only found
      · exact only (blockStates_of_removeBlocks found)
    exact ⟨closedAfter, linkedAfter, unknownAfter, hashes.removeDescendants removed,
      bids.removeDescendants removed, trackedAfter, orphansLeAfter, onlyAfter⟩

/-- The stores of a node keep the premises of the relation between their removals, at every fork. -/
theorem Interleaved.premises {optimistic : OptimisticStore preset fork}
    {store : Store preset}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume the anchor block is at or before its state's slot, as for the post-state of a block.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- From Gloas, assume the anchor state names hashes of the anchor bid, as its post-state does.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      -- The latest block hash of the state is the block hash or the parent block hash of the bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid of the state has the block hash or the parent block hash of the bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    optimistic.AncestorClosed store ∧ store.LinkedBids fork ∧ store.ParentsBelow ∧
      -- The fork choice store knows each optimistic root.
      ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root :=
  have holds := interleaved.holds anchorSlot anchorHashes
  ⟨holds.closed, holds.bids, holds.linked.parentsBelow, holds.tracked⟩

/-- From Gloas, after any steps, the two removals of an invalid payload stay related. -/
theorem Interleaved.onInvalidatedPayload_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic kept : OptimisticStore preset fork} {store after : Store preset}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state names hashes of the bid of the anchor block.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      -- The latest block hash of the state is the block hash or the parent block hash of the bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid of the state has the block hash or the parent block hash of the bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash))
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {first : Root} (invalidated : optimistic.onInvalidatedPayload first = .ok kept)
    -- The removal of the payload of `first` from the fork choice store succeeds with `after`.
    (removed : store.removeFullDescendants fork first = .ok after) {root : Root}
    -- The root `root` is an optimistic root.
    (member : root ∈ optimistic.optimisticRoots) :
    -- The root stays exactly when it is not the first invalid block and its block stays.
    root ∈ kept.optimisticRoots ↔ root ≠ first ∧ after.blocks.contains root :=
  have premises := interleaved.premises anchorSlot anchorHashes
  OptimisticStore.onInvalidatedPayload_removeFullDescendants gloas premises.1 premises.2.1
    invalidated removed member (premises.2.2.2 root member)

/-- From Gloas, after any steps, both removals for an invalid payload succeed. -/
theorem Interleaved.removals_ok
    {optimistic : OptimisticStore preset fork} {store : Store preset}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state names hashes of the bid of the anchor block.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      -- The latest block hash of the state is the block hash or the parent block hash of the bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid of the state has the block hash or the parent block hash of the bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash))
    -- The root given as the first invalid block may be any root, known or not.
    (first : Root) :
    -- The invalidation from that root succeeds, as the invalid payload step needs.
    ∃ kept after, optimistic.onInvalidatedPayload first = .ok kept ∧
      -- The removal of the payload of that root from the fork choice store succeeds too.
      store.removeFullDescendants fork first = .ok after :=
  have holds := interleaved.holds anchorSlot anchorHashes
  have ⟨kept, optimisticOk⟩ :=
    holds.closed.onInvalidatedPayload_ok holds.linked.parentsBelow holds.tracked first
  have ⟨after, forkChoiceOk⟩ :=
    Store.removeFullDescendants_ok holds.linked.parentsBelow holds.orphansLe first
  ⟨kept, after, optimisticOk, forkChoiceOk⟩

/-- Before Gloas, after any steps, the two removals of an invalid payload stay related. -/
theorem Interleaved.onInvalidatedPayload_removeDescendants
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {optimistic kept : OptimisticStore preset fork} {store after : Store preset}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {first : Root} (invalidated : optimistic.onInvalidatedPayload first = .ok kept)
    -- The removal of `first` and its descendants from the fork choice store succeeds with `after`.
    (removed : store.removeDescendants fork first = .ok after) {root : Root}
    -- The root `root` is an optimistic root.
    (member : root ∈ optimistic.optimisticRoots) :
    -- The root stays exactly when its block stays.
    root ∈ kept.optimisticRoots ↔ after.blocks.contains root :=
  have holds := interleaved.holds anchorSlot fun gloas => absurd gloas (not_switch_of_lt before)
  OptimisticStore.onInvalidatedPayload_removeDescendants_of_closed before holds.closed
    invalidated removed member (holds.tracked root member)

/-- Before Gloas, after any steps, both removals for an invalid payload succeed.

The root given as the first invalid block may be any root, known or not.

So a caller can derive the two success equations that the invalid payload step takes. -/
theorem Interleaved.removals_ok_of_lt_glamsterdam (before : fork < .glamsterdam)
    {optimistic : OptimisticStore preset fork} {store : Store preset}
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (first : Root) :
    ∃ kept after, optimistic.onInvalidatedPayload first = .ok kept ∧
      store.removeDescendants fork first = .ok after :=
  have holds := interleaved.holds anchorSlot fun gloas => absurd gloas (not_switch_of_lt before)
  have ⟨kept, optimisticOk⟩ :=
    holds.closed.onInvalidatedPayload_ok holds.linked.parentsBelow holds.tracked first
  have ⟨after, forkChoiceOk⟩ :=
    Store.removeDescendants_ok holds.linked.parentsBelow holds.orphansLe first
  ⟨kept, after, optimisticOk, forkChoiceOk⟩

end OptimisticStore

end EthLib.Consensus
