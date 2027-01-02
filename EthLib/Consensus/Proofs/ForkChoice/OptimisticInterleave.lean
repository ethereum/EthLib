module

public import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync
import EthLib.Consensus.Proofs.ForkChoice.BlockStates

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
inductive Interleaved : OptimisticStore preset fork → Store preset fork → Prop where
  /-- A reachable store, with an optimistic store of the same blocks whose roots it knows.

  The store must not know the parent root of the anchor. -/
  | start {optimistic : OptimisticStore preset fork} {store : Store preset fork} :
    store.Reachable config anchorState anchorBlock →
      store.blocks[anchorBlock.parentRoot]? = none → optimistic.blocks = store.blocks →
      (∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root) →
      Interleaved optimistic store
  /-- Any fork choice store with the same blocks and states, such as the store after a tick. -/
  | frame {optimistic : OptimisticStore preset fork} {store after : Store preset fork} :
    Interleaved optimistic store → after.blocks = store.blocks →
      after.blockStates = store.blockStates → Interleaved optimistic after
  /-- A new block that both stores take at its root.

  The guide gives no rule that inserts a block by root, so this step is a choice of EthLib.

  The root is not optimistic yet; a later step may mark it, a modelling choice.

  Its root must differ from the parent root of the anchor. -/
  | importBlock {optimistic : OptimisticStore preset fork} {store after : Store preset fork}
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
  | importPayload {optimistic : OptimisticStore preset fork} {store : Store preset fork}
      {root : Root} :
    Interleaved optimistic store → store.blocks.contains root →
      Interleaved { optimistic with optimisticRoots := root :: optimistic.optimisticRoots } store
  /-- Any new head of the optimistic store, such as the head after a run of the fork choice. -/
  | head {optimistic : OptimisticStore preset fork} {store : Store preset fork}
      {head : ForkChoiceNode} :
    Interleaved optimistic store → Interleaved { optimistic with head := head } store
  /-- A payload that the execution layer finds valid. -/
  | validated {optimistic kept : OptimisticStore preset fork} {store : Store preset fork}
      {config : Config} {root : Root} :
    Interleaved optimistic store → optimistic.onValidPayload config root = .ok kept →
      Interleaved kept store
  /-- From Gloas, an invalid payload that both stores remove from one first invalid block. -/
  | invalidated {optimistic kept : OptimisticStore preset fork} {store after : Store preset fork}
      {first : Root} (gloas : .glamsterdam ≤ fork) :
    Interleaved optimistic store → optimistic.onInvalidatedPayload first = .ok kept →
      store.removeFullDescendants gloas first = .ok after → Interleaved kept after
  /-- Before Gloas, an invalid payload that both stores remove from one first invalid block. -/
  | invalidatedBefore {optimistic kept : OptimisticStore preset fork}
      {store after : Store preset fork} {first : Root} (before : fork < .glamsterdam) :
    Interleaved optimistic store → optimistic.onInvalidatedPayload first = .ok kept →
      store.removeDescendants first = .ok after → Interleaved kept after

/-- The facts that the steps keep, with the parent root of the anchor as the orphan parent. -/
private structure InterleavedHolds (optimistic : OptimisticStore preset fork)
    (store : Store preset fork) (orphanParent : Root) : Prop where
  closed : optimistic.AncestorClosed store
  linked : store.Linked orphanParent
  unknown : store.blocks[orphanParent]? = none
  hashes : store.StatesKeepBidHashes
  bids : store.LinkedBids
  tracked : ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root
  orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- A new block in both stores keeps the facts. -/
private theorem InterleavedHolds.importBlock
    -- The two stores, the store after, the orphan parent, the inputs of the block and its root.
    {optimistic : OptimisticStore preset fork}
    {store after : Store preset fork} {orphanParent : Root} {checks : SignatureChecks}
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
  obtain ⟨closed, linked, unknownBefore, hashes, bids, tracked, orphansLe⟩ := holds
  have new : ¬ store.blocks.contains root := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
  obtain ⟨blocks, pre, state, parentState, transition, states⟩ :=
    Store.onBlock_insert rooted new added
  obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
  -- The store still does not know the orphan parent, which differs from the new root.
  have unknown : after.blocks[orphanParent]? = none := by
    rw [blocks, getElem?_insert_root]
    simp [notOrphanParent, unknownBefore]
  -- The parent of the new block has a state, so both stores know it, with the same block.
  obtain ⟨parent, parentKnown, -⟩ := linked.stateAfter _ _ parentState
  have parentNe : signed.message.parentRoot ≠ root := fun same => by
    rw [same, fresh] at parentKnown
    cases parentKnown
  have imported :
      ({ optimistic with blocks := optimistic.blocks.insert root signed.message } :
        OptimisticStore preset fork).blocks =
      optimistic.blocks.insert root signed.message := rfl
  have linkedAfter := linked.insert fresh notOrphanParent parentState earlier atSlot blocks states
  refine ⟨⟨fun r b found => ?_, fun r b p found parentFound => ?_⟩, linkedAfter, unknown,
    hashes.onBlock added, bids.onBlock hashes linked.orphan unknown added, fun r member => ?_,
    fun r o b ob found orphan otherFound => ?_⟩
  · -- Each block of the fork choice is in the optimistic store, the new one at its root.
    rw [blocks, getElem?_insert_root] at found
    rw [imported, getElem?_insert_root]
    split at found
    · rename_i same
      simp [same, found]
    · rename_i other
      simp only [other, ↓reduceIte]
      exact closed.kept r b found
  · -- Each known parent of a block of the fork choice is a block of the fork choice.
    rw [blocks, getElem?_insert_root] at found ⊢
    rw [imported, getElem?_insert_root] at parentFound
    split at found
    · -- The parent of the new block was known before, as the block that both stores hold.
      rename_i same
      simp only [Option.some.injEq] at found
      subst found
      simp only [Ne.symm parentNe, ↓reduceIte] at parentFound ⊢
      rw [closed.kept _ _ parentKnown, Option.some.injEq] at parentFound
      rw [parentKnown, parentFound]
    · by_cases hits : root = b.parentRoot
      · simp only [hits, ↓reduceIte] at parentFound ⊢
        exact parentFound
      · simp only [hits, ↓reduceIte] at parentFound ⊢
        exact closed.parents r b p found parentFound
  · -- The optimistic roots stay, and the fork choice store still knows each of them.
    rw [blocks, Std.TreeMap.contains_insert]
    exact Bool.or_eq_true_iff.mpr (.inr (tracked r member))
  · -- An orphan of the new store was an orphan before, since the new block has a known parent.
    have parentAfter : after.blocks[signed.message.parentRoot]? = some parent := by
      rw [blocks, getElem?_insert_root]
      simp only [Ne.symm parentNe, ↓reduceIte, parentKnown]
    have before : store.blocks[r]? = some b := by
      rw [blocks, getElem?_insert_root] at found
      split at found
      · rename_i same
        simp only [Option.some.injEq] at found
        subst found
        rw [parentAfter] at orphan
        cases orphan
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
      have newFound : after.blocks[root]? = some signed.message := by
        rw [blocks, getElem?_insert_root]
        simp only [↓reduceIte]
      exact UInt64.le_trans (orphansLe r _ b parent before orphanBefore parentKnown)
        (UInt64.le_of_lt (linkedAfter.parentsBelow root _ parent newFound parentAfter))
    · exact orphansLe r o b ob before orphanBefore otherFound

/-- A store with only blocks of another keeps its unknown orphan parent and its orphan order. -/
private theorem InterleavedHolds.orphans_of_blocks
    -- The store, the store after and the orphan parent.
    {store after : Store preset fork} {orphanParent : Root}
    -- The store does not know the orphan parent.
    (unknown : store.blocks[orphanParent]? = none)
    -- Each known block with an unknown parent has a slot at most that of every known block.
    (orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot)
    -- Each block of the store after is a block of the store, at the same root.
    (kept : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → store.blocks[root]? = some block)
    -- The store after is linked with that orphan parent.
    (linked : after.Linked orphanParent) :
    -- The store after does not know the orphan parent.
    after.blocks[orphanParent]? = none ∧
      -- There, each block with an unknown parent has a slot at most that of every known block.
      ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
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

/-- The steps keep the facts, with the parent root of the anchor as the orphan parent. -/
private theorem Interleaved.holds
    -- The optimistic store and the store of the fork choice.
    {optimistic : OptimisticStore preset fork}
    {store : Store preset fork}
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
        reachable.orphans_le anchorSlot found orphan otherFound⟩
  | frame _ blocks states holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    exact ⟨⟨fun r b found => closed.kept r b (blocks ▸ found),
        fun r b p found parentFound => blocks ▸ closed.parents r b p (blocks ▸ found) parentFound⟩,
      linked.of_maps blocks states, blocks ▸ unknown, hashes.of_maps blocks states,
      bids.of_blocks blocks,
      fun r member => blocks ▸ tracked r member, blocks ▸ orphansLe⟩
  | importBlock _ rooted fresh added notAnchorParent holds =>
    exact holds.importBlock rooted fresh added notAnchorParent
  | importPayload _ known holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    refine ⟨⟨closed.kept, closed.parents⟩, linked, unknown, hashes, bids, fun r member => ?_,
      orphansLe⟩
    -- The new optimistic root is a block of the fork choice store, by the premise of the step.
    rcases List.mem_cons.mp member with rfl | earlier
    · exact known
    · exact tracked r earlier
  | head _ holds =>
    -- The facts read only the blocks and the optimistic roots, which a new head keeps.
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    exact ⟨⟨closed.kept, closed.parents⟩, linked, unknown, hashes, bids, tracked, orphansLe⟩
  | validated _ validated holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    obtain ⟨ancestors, -, stays, -, blocks⟩ := OptimisticStore.onValidPayload_spec _ validated
    exact ⟨⟨fun r b found => blocks ▸ closed.kept r b found,
        fun r b p found parentFound => closed.parents r b p found (blocks ▸ parentFound)⟩,
      linked, unknown, hashes, bids, fun r member => tracked r ((stays r).mp member).1,
      orphansLe⟩
  | @invalidated _ _ _ after _ gloas _ invalidated removed holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    obtain ⟨closedAfter, bidsAfter, -, trackedAfter⟩ :=
      closed.onInvalidatedPayload_removeFullDescendants gloas bids linked.parentsBelow tracked
        invalidated removed
    have linkedAfter := linked.removeFullDescendants removed
    obtain ⟨unknownAfter, orphansLeAfter⟩ := InterleavedHolds.orphans_of_blocks unknown orphansLe
      (fun _ _ found => Store.blocks_of_removeFullDescendants removed found) linkedAfter
    exact ⟨closedAfter, linkedAfter, unknownAfter, hashes.removeFullDescendants removed,
      bidsAfter, trackedAfter, orphansLeAfter⟩
  | @invalidatedBefore _ _ _ after _ before _ invalidated removed holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked, orphansLe⟩ := holds
    obtain ⟨closedAfter, -, trackedAfter⟩ :=
      closed.onInvalidatedPayload_removeDescendants before linked.parentsBelow tracked
        invalidated removed
    have linkedAfter := linked.removeDescendants removed
    obtain ⟨unknownAfter, orphansLeAfter⟩ := InterleavedHolds.orphans_of_blocks unknown orphansLe
      (fun _ _ found => Store.blocks_of_removeDescendants removed found) linkedAfter
    exact ⟨closedAfter, linkedAfter, unknownAfter, hashes.removeDescendants removed,
      bids.removeDescendants removed, trackedAfter, orphansLeAfter⟩

/-- The stores of a node keep the premises of the relation between their removals, at every fork. -/
theorem Interleaved.premises {optimistic : OptimisticStore preset fork}
    {store : Store preset fork}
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
    -- After any steps, the fork choice store is ancestor closed in the optimistic store.
    optimistic.AncestorClosed store ∧
      -- From Gloas, each known block with a known parent builds on a hash of the parent's bid.
      store.LinkedBids ∧
      -- Each known parent of the fork choice store sits below its child.
      store.ParentsBelow ∧
      -- The fork choice store knows each optimistic root.
      ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root :=
  have holds := interleaved.holds anchorSlot anchorHashes
  ⟨holds.closed, holds.bids, holds.linked.parentsBelow, holds.tracked⟩

/-- From Gloas, after any steps, the two removals of an invalid payload stay related. -/
theorem Interleaved.onInvalidatedPayload_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic kept : OptimisticStore preset fork} {store after : Store preset fork}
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
    (removed : store.removeFullDescendants gloas first = .ok after) {root : Root}
    -- The root `root` is an optimistic root.
    (member : root ∈ optimistic.optimisticRoots) :
    -- The root stays exactly when it is not the first invalid block and its block stays.
    root ∈ kept.optimisticRoots ↔ root ≠ first ∧ after.blocks.contains root :=
  have premises := interleaved.premises anchorSlot anchorHashes
  OptimisticStore.onInvalidatedPayload_removeFullDescendants gloas premises.1 premises.2.1
    invalidated removed member (premises.2.2.2 root member)

/-- From Gloas, after any steps, both removals for an invalid payload succeed. -/
theorem Interleaved.removals_ok
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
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
      store.removeFullDescendants gloas first = .ok after :=
  have holds := interleaved.holds anchorSlot anchorHashes
  have ⟨kept, optimisticOk⟩ :=
    holds.closed.onInvalidatedPayload_ok holds.linked.parentsBelow holds.tracked first
  have ⟨after, forkChoiceOk⟩ :=
    Store.removeFullDescendants_ok gloas holds.linked.parentsBelow holds.orphansLe first
  ⟨kept, after, optimisticOk, forkChoiceOk⟩

/-- After any steps, each block of the fork choice store sits at its own root. -/
theorem Interleaved.root {optimistic : OptimisticStore preset fork} {store : Store preset fork}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- The fork choice store holds the block at the root.
    {root : Root} {block : BeaconBlock preset fork} (known : store.blocks[root]? = some block) :
    -- The hash tree root of the block is that root.
    SszType.hashTreeRoot block = .ok root := by
  induction interleaved generalizing root block with
  | start reachable _ _ _ => exact reachable.root known
  | frame _ blocks _ ih => exact ih (blocks ▸ known)
  | importBlock _ _ _ added _ ih =>
    rcases Store.onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, -⟩
    · exact ih (same ▸ known)
    rw [blocks, getElem?_insert_root] at known
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at known
      rw [← known, ← same, hashed]
    · simp only [same, ↓reduceIte] at known
      exact ih known
  | importPayload _ _ ih => exact ih known
  | head _ ih => exact ih known
  | validated _ _ ih => exact ih known
  | invalidated _ _ _ removed ih => exact ih (Store.blocks_of_removeFullDescendants removed known)
  | invalidatedBefore _ _ _ removed ih => exact ih (Store.blocks_of_removeDescendants removed known)

/-- The walk returns a held root when it starts with a held candidate. -/
private theorem held_of_firstInvalidPayload {store : Store preset fork}
    -- A walk on a Gloas block and a candidate root.
    {gloas : .glamsterdam ≤ fork} {hash : Hash32} {candidate first : Root}
    {child : BeaconBlock preset fork}
    -- The store holds the candidate.
    (held : store.blocks.contains candidate)
    -- The walk found a first invalid root.
    (walk : store.firstInvalidPayload gloas hash candidate child = .ok (some first)) :
    -- The result still names a block in the store.
    store.blocks.contains first := by
  induction candidate, child using Store.firstInvalidPayload.induct (store := store)
      (gloas := gloas) (latestValidHash := hash) with
  | case1 candidate child named =>
    rw [Store.firstInvalidPayload_of_named named, Except.ok.injEq, Option.some.injEq] at walk
    exact walk ▸ held
  | case2 candidate child unnamed missing =>
    rw [Store.firstInvalidPayload_of_orphan unnamed missing] at walk
    cases walk
  | case3 candidate child unnamed parent found lower full ih =>
    rw [Store.firstInvalidPayload_of_full unnamed found lower full] at walk
    exact ih (by simp [Std.TreeMap.contains_eq_isSome_getElem?, found]) walk
  | case4 candidate child unnamed parent found lower empty ih =>
    rw [Store.firstInvalidPayload_of_empty unnamed found lower empty] at walk
    exact ih held walk
  | case5 candidate child unnamed parent found notLower =>
    rw [Store.firstInvalidPayload_of_not_lower unnamed found notLower] at walk
    cases walk

/-- From Gloas, both stores remove at each root of a list, and the stores stay interleaved. -/
private theorem Interleaved.foldlM_removals
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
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
    -- Any list of roots.
    (firsts : List Root) :
    -- Both runs of removals succeed.
    ∃ kept after, firsts.foldlM onInvalidatedPayload optimistic = .ok kept ∧
      firsts.foldlM (fun acc r => acc.removeFullDescendants gloas r) store = .ok after ∧
      -- An optimistic root stays exactly when its block stays and it is not in the list.
      (∀ r, r ∈ kept.optimisticRoots ↔
        r ∈ optimistic.optimisticRoots ∧ r ∉ firsts ∧ after.blocks.contains r) ∧
      -- The two resulting stores can take further steps together.
      Interleaved config anchorState anchorBlock kept after := by
  obtain ⟨closed, linked, below, tracked⟩ := interleaved.premises anchorSlot anchorHashes
  -- Each pair of successful removals gives the interleaving needed for the next pair.
  have runs : ∀ (roots : List Root) {o : OptimisticStore preset fork} {s : Store preset fork},
      Interleaved config anchorState anchorBlock o s →
      ∃ kept after, roots.foldlM onInvalidatedPayload o = .ok kept ∧
        roots.foldlM (fun acc r => acc.removeFullDescendants gloas r) s = .ok after ∧
        Interleaved config anchorState anchorBlock kept after := by
    intro roots
    induction roots with
    | nil => exact fun run => ⟨_, _, rfl, rfl, run⟩
    | cons r rest ih =>
      intro o s run
      obtain ⟨next, middle, clear, drop⟩ := run.removals_ok gloas anchorSlot anchorHashes r
      obtain ⟨kept, after, clears, drops, done⟩ := ih (.invalidated gloas run clear drop)
      refine ⟨kept, after, ?_, ?_, done⟩
      · rw [List.foldlM_cons, clear]
        exact clears
      · rw [List.foldlM_cons, drop]
        exact drops
  obtain ⟨kept, after, clears, drops, done⟩ := runs firsts interleaved
  obtain ⟨otherKept, also, -, -, -, stays⟩ :=
    closed.foldlM_onInvalidatedPayload_removeFullDescendants gloas below linked tracked drops
  rw [clears, Except.ok.injEq] at also
  subst otherKept
  exact ⟨kept, after, clears, drops, stays, done⟩

/-- From Gloas, both stores remove every occurrence of the first invalid payload. -/
theorem Interleaved.removals_of_invalid_reply
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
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
    {hash : Hash32} {root : Root} {block : BeaconBlock preset fork}
    -- The reply concerns the payload of a block that the fork choice store holds at the root.
    (known : store.blocks[root]? = some block)
    -- The latest valid hash does not name the payload of that block itself.
    (other : (block.body.signedExecutionPayloadBid gloas).message.blockHash ≠ hash) :
    -- The payload chain of the block starts at the block.
    ∃ older, optimistic.payloadChain root = .ok (root :: older) ∧
      -- The first invalid root is the first of that chain whose bid builds on the hash, if any.
      let first := ((root :: older).find? fun r => (optimistic.blocks[r]?).any fun b =>
          (b.body.signedExecutionPayloadBid gloas).message.parentBlockHash == hash).getD root
      -- The fork choice store holds the block at that first root.
      ∃ invalid, store.blocks[first]? = some invalid ∧
        -- The selection holds every root whose bid names that payload, on any branch.
        let firsts := payloadRoots gloas store.blocks
          (invalid.body.signedExecutionPayloadBid gloas).message.blockHash
        -- The verdict selects exactly those roots before either removal.
        store.invalidPayloadRoots gloas root block (some hash) = .ok firsts ∧
        -- The optimistic update succeeds.
        ∃ kept after, optimistic.onInvalidReply gloas store block (some hash) = .ok kept ∧
          -- The same verdict gives the fork choice store after removal.
          store.onInvalidPayload block (some hash) = .ok after ∧
          -- The fork choice store removes each matching full node with its descendants.
          firsts.foldlM (fun acc r => acc.removeFullDescendants gloas r) store = .ok after ∧
          -- An optimistic root stays exactly when its block stays and its bid does not match.
          (∀ r, r ∈ kept.optimisticRoots ↔
            r ∈ optimistic.optimisticRoots ∧ r ∉ firsts ∧ after.blocks.contains r) ∧
          -- The two resulting stores can take further steps together.
          Interleaved config anchorState anchorBlock kept after := by
  obtain ⟨closed, linked, below, -⟩ := interleaved.premises anchorSlot anchorHashes
  obtain ⟨older, chain, walk⟩ :=
    closed.firstInvalidPayload_eq_find?_payloadChain gloas linked below known hash
  refine ⟨older, chain, ?_⟩
  intro first
  have held : store.blocks.contains root := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, known]
  have found : store.blocks.contains first := by
    unfold first
    cases choice : (root :: older).find? (fun r => (optimistic.blocks[r]?).any fun b =>
        (b.body.signedExecutionPayloadBid gloas).message.parentBlockHash == hash) with
    | none => exact held
    | some r =>
      rw [choice] at walk
      exact held_of_firstInvalidPayload held walk
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at found
  obtain ⟨invalid, found⟩ := Option.isSome_iff_exists.mp found
  refine ⟨invalid, found, ?_⟩
  intro firsts
  have selectRoots : store.invalidPayloadRoots gloas root block (some hash) = .ok firsts := by
    simp only [Store.invalidPayloadRoots, other, ↓reduceIte, walk, bind, Except.bind,
      pure, Except.pure]
    change Except.ok (store.rootsOfPayload gloas first block) = _
    simp only [Store.rootsOfPayload, found, firsts]
  obtain ⟨kept, after, clears, drops, stays, done⟩ :=
    interleaved.foldlM_removals gloas anchorSlot anchorHashes firsts
  refine ⟨selectRoots, kept, after, ?_, ?_, drops, stays, done⟩
  · simp [onInvalidReply, interleaved.root known, Except.mapError, bind, Except.bind, selectRoots,
      clears]
  · simp [Store.onInvalidPayload, gloas, interleaved.root known, Except.mapError, bind, Except.bind,
      selectRoots, drops]

/-- From Gloas, a later verdict without a hash removes every occurrence of the reported payload.

Both stores take the removals, and they stay interleaved. -/
theorem Interleaved.removals_of_null_invalid_reply
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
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
    -- The reply concerns the payload of a block, held or not.
    {root : Root} {block : BeaconBlock preset fork}
    -- The block hashes to this root.
    (rooted : SszType.hashTreeRoot block = .ok root) :
    -- The selection holds every held root whose bid names the reported payload.
    let firsts := payloadRoots gloas store.blocks
      (block.body.signedExecutionPayloadBid gloas).message.blockHash
    -- The verdict selects exactly those roots before either removal.
    store.invalidPayloadRoots gloas root block none = .ok firsts ∧
      -- The optimistic update succeeds.
      ∃ kept after, optimistic.onInvalidReply gloas store block none = .ok kept ∧
        -- The same verdict gives the fork choice store after removal.
        store.onInvalidPayload block none = .ok after ∧
        -- The fork choice store removes each matching full node with its descendants.
        firsts.foldlM (fun acc r => acc.removeFullDescendants gloas r) store = .ok after ∧
        -- An optimistic root stays exactly when its block stays and its bid does not match.
        (∀ r, r ∈ kept.optimisticRoots ↔
          r ∈ optimistic.optimisticRoots ∧ r ∉ firsts ∧ after.blocks.contains r) ∧
        -- The two resulting stores can take further steps together.
        Interleaved config anchorState anchorBlock kept after := by
  intro firsts
  have selectRoots : store.invalidPayloadRoots gloas root block none = .ok firsts := rfl
  obtain ⟨kept, after, clears, drops, stays, done⟩ :=
    interleaved.foldlM_removals gloas anchorSlot anchorHashes firsts
  refine ⟨selectRoots, kept, after, ?_, ?_, drops, stays, done⟩
  · simp [onInvalidReply, rooted, Except.mapError, bind, Except.bind, selectRoots, clears]
  · simp [Store.onInvalidPayload, gloas, rooted, Except.mapError, bind, Except.bind, selectRoots,
      drops]

/-- Before Gloas, after any steps, the two removals of an invalid payload stay related. -/
theorem Interleaved.onInvalidatedPayload_removeDescendants
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {optimistic kept : OptimisticStore preset fork} {store after : Store preset fork}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {first : Root} (invalidated : optimistic.onInvalidatedPayload first = .ok kept)
    -- The removal of `first` and its descendants from the fork choice store succeeds with `after`.
    (removed : store.removeDescendants first = .ok after) {root : Root}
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
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (first : Root) :
    ∃ kept after, optimistic.onInvalidatedPayload first = .ok kept ∧
      store.removeDescendants first = .ok after :=
  have holds := interleaved.holds anchorSlot fun gloas => absurd gloas (not_switch_of_lt before)
  have ⟨kept, optimisticOk⟩ :=
    holds.closed.onInvalidatedPayload_ok holds.linked.parentsBelow holds.tracked first
  have ⟨after, forkChoiceOk⟩ :=
    Store.removeDescendants_ok holds.linked.parentsBelow holds.orphansLe first
  ⟨kept, after, optimisticOk, forkChoiceOk⟩

/-- From Capella to Fulu, the payload facts that the steps keep. -/
private structure PayloadsLinked (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (store : Store preset fork) : Prop where
  /-- The state of each held block holds the hash of the payload of that block. -/
  hash : ∀ (root : Root) (block : BeaconBlock preset fork) (state : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some state →
    (state.latestExecutionPayloadHeader range).blockHash =
      (block.body.executionPayload range).blockHash
  /-- The payload of each held block extends the payload of its held parent. -/
  link : ∀ (root : Root) (block parent : BeaconBlock preset fork),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
    (block.body.executionPayload range).parentHash =
      (parent.body.executionPayload range).blockHash

/-- The facts pass to a store that holds fewer blocks and states. -/
private theorem PayloadsLinked.mono {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {store after : Store preset fork} (linked : PayloadsLinked range store)
    (blocks : ∀ (root : Root) block, after.blocks[root]? = some block →
      store.blocks[root]? = some block)
    (states : ∀ (root : Root) state, after.blockStates[root]? = some state →
      store.blockStates[root]? = some state) :
    PayloadsLinked range after :=
  ⟨fun r b s f g => linked.hash r b s (blocks r b f) (states r s g),
    fun r b p f g => linked.link r b p (blocks r b f) (blocks _ p g)⟩

/-- From Capella to Fulu, the steps keep the payload facts. -/
private theorem Interleaved.payloadsLinked
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state holds the hash of the payload of the anchor block.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash) :
    -- The store keeps the payload facts.
    PayloadsLinked range store := by
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt range.2
  induction interleaved with
  | @start _ store reachable unknown _ _ =>
    have hash : ∀ (r : Root) b s, store.blocks[r]? = some b → store.blockStates[r]? = some s →
        (s.latestExecutionPayloadHeader range).blockHash =
          (b.body.executionPayload range).blockHash := by
      intro r b s f g
      by_cases same : b = anchorBlock
      · obtain ⟨post, postOk, isAnchor, -⟩ := reachable.blockStatesFromParents f
        rw [g, Option.some.injEq] at postOk
        rw [postOk, isAnchor same, same]
        exact genuine
      · exact (reachable.blockState_payloadHashes capella f g same).1
    refine ⟨hash, fun r b p f g => ?_⟩
    -- A block with a held parent is not the anchor, whose parent is unknown.
    have other : b ≠ anchorBlock := by
      rintro rfl
      rw [unknown] at g
      cases g
    obtain ⟨s, stored, -⟩ := reachable.blockStatesFromParents f
    obtain ⟨-, parentState, parentStored, onParent⟩ :=
      reachable.blockState_payloadHashes capella f stored other
    rw [onParent]
    exact hash _ p parentState g parentStored
  | frame _ blocks states ih =>
    exact ih.mono (fun _ _ f => blocks ▸ f) (fun _ _ f => states ▸ f)
  | @importBlock _ store after _ _ signed root prev hashed fresh added notOrphan ih =>
    have new : ¬ store.blocks.contains root := by
      simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    obtain ⟨blocks, pre, state, parentState, transition, states⟩ :=
      Store.onBlock_insert hashed new added
    have hashes := stateTransition_payloadHashes capella (range := range) transition
    have linked := (prev.holds anchorSlot fun gloas => absurd gloas noGloas).linked
    -- The parent of the new block is held before it, so it is not the new block.
    obtain ⟨parent, parentFound, -⟩ := linked.stateAfter _ _ parentState
    have parentNe : signed.message.parentRoot ≠ root := fun same => by
      rw [same, fresh] at parentFound
      cases parentFound
    refine ⟨fun r b s f g => ?_, fun r b p f g => ?_⟩
    · rw [blocks, getElem?_insert_root] at f
      rw [states, getElem?_insert_root] at g
      by_cases same : root = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at f g
        rw [← f, ← g]
        exact hashes.1
      · simp only [same, ↓reduceIte] at f g
        exact ih.hash r b s f g
    · rw [blocks, getElem?_insert_root] at f g
      by_cases same : root = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at f
        subst f
        simp only [Ne.symm parentNe, ↓reduceIte] at g
        rw [hashes.2]
        exact ih.hash _ p pre g parentState
      · simp only [same, ↓reduceIte] at f
        -- An old block whose parent is the new root was an orphan, at the parent of the anchor.
        have notNew : root ≠ b.parentRoot := fun isNew => by
          have orphan := linked.orphan r b f (by rw [← isNew]; exact fresh)
          exact notOrphan (isNew.trans orphan)
        simp only [notNew, ↓reduceIte] at g
        exact ih.link r b p f g
  | importPayload _ _ ih => exact ih
  | head _ ih => exact ih
  | validated _ _ ih => exact ih
  | invalidated gloas => exact absurd gloas noGloas
  | invalidatedBefore _ _ _ removed ih =>
    refine ih.mono (fun _ _ f => Store.blocks_of_removeDescendants removed f) fun r s f => ?_
    rcases Store.removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
    · exact f
    · rw [Store.removeBlocks_blockStates] at f
      split at f
      · cases f
      · exact f

/-- From Capella to Fulu, after any steps, each held payload extends that of its held parent. -/
theorem Interleaved.payload_parentHash
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {optimistic : OptimisticStore preset fork} {store : Store preset fork}
    -- The two stores come from the anchor through the steps, in any order.
    (interleaved : Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state holds the hash of the payload of the anchor block.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    {root : Root} {block parent : BeaconBlock preset fork}
    -- The fork choice store holds the block at the root,
    (found : store.blocks[root]? = some block)
    -- and the parent of that block.
    (parentFound : store.blocks[block.parentRoot]? = some parent) :
    -- The payload of the block builds on the payload of the parent.
    (block.body.executionPayload range).parentHash =
      (parent.body.executionPayload range).blockHash :=
  (interleaved.payloadsLinked capella anchorSlot genuine).link root block parent found parentFound

end OptimisticStore

end EthLib.Consensus
