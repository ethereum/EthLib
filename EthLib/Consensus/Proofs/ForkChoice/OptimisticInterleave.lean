module

public import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync

/-!
# Proofs: the two stores of optimistic sync through imports and invalidations

From Gloas, a node keeps a store of the fork choice and an optimistic store.

This module steps both stores through handlers, imports, validations and invalidations.

The steps come in any order.

Along the steps the two stores keep the premises of the relation between their removals.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace OptimisticStore

/-- The optimistic store after it takes a block at a root.

The optimistic sync guide gives no rule that inserts a block by root, so this is a model of EthLib.

The node takes the block that its fork choice takes, at the same root.

From Gloas the block is checked in full, so its root does not join the optimistic roots. -/
def importBlock (store : OptimisticStore preset fork) (root : Root)
    (block : BeaconBlock preset fork) : OptimisticStore preset fork :=
  { store with blocks := store.blocks.insert root block }

/-- The optimistic store after the payload of the block at a root is imported optimistically.

The root of the block joins the optimistic roots, a model of EthLib.

The optimistic sync guide tracks the hash of the payload instead. -/
def importPayload (store : OptimisticStore preset fork) (root : Root) :
    OptimisticStore preset fork :=
  { store with optimisticRoots := root :: store.optimisticRoots }

variable (config : Config) (anchorState : BeaconState preset fork)
  (anchorBlock : BeaconBlock preset fork) (gloas : .glamsterdam ≤ fork) in
/-- From Gloas, an optimistic store and a fork choice store of one node, from an anchor.

The fork choice store starts reachable from the anchor, with the blocks of the optimistic store.

A later step gives the fork choice store any store with the same blocks and states.

Or it imports a new block into both stores, imports a payload optimistically, or judges one. -/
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

  Its root must differ from the parent root of the anchor. -/
  | importBlock {optimistic : OptimisticStore preset fork} {store after : Store preset fork}
      {checks : SignatureChecks} {sources : BlockSources preset fork}
      {signed : SignedBeaconBlock preset fork} {root : Root} :
    Interleaved optimistic store → SszType.hashTreeRoot signed.message = .ok root →
      store.blocks[root]? = none → store.onBlock config checks sources signed = .ok after →
      root ≠ anchorBlock.parentRoot →
      Interleaved (optimistic.importBlock root signed.message) after
  /-- The payload of a block that the fork choice store knows, imported optimistically.

  The fork choice side of the envelope is a step with the same blocks and states. -/
  | importPayload {optimistic : OptimisticStore preset fork} {store : Store preset fork}
      {root : Root} :
    Interleaved optimistic store → store.blocks.contains root →
      Interleaved (optimistic.importPayload root) store
  /-- A payload that the execution layer finds valid. -/
  | validated {optimistic kept : OptimisticStore preset fork} {store : Store preset fork}
      {root : Root} :
    Interleaved optimistic store → optimistic.onValidPayload root = .ok kept →
      Interleaved kept store
  /-- An invalid payload that both stores remove from one first invalid block. -/
  | invalidated {optimistic kept : OptimisticStore preset fork} {store after : Store preset fork}
      {first : Root} :
    Interleaved optimistic store → optimistic.onInvalidatedPayload first = .ok kept →
      store.removeFullDescendants gloas first = .ok after → Interleaved kept after

/-- The facts that the steps keep, with the parent root of the anchor as the orphan parent. -/
private structure InterleavedHolds (optimistic : OptimisticStore preset fork)
    (store : Store preset fork) (orphanParent : Root) : Prop where
  closed : optimistic.AncestorClosed store
  linked : store.Linked orphanParent
  unknown : store.blocks[orphanParent]? = none
  hashes : store.StatesKeepBidHashes
  bids : store.LinkedBids
  tracked : ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {gloas : .glamsterdam ≤ fork}

/-- A new block in both stores keeps the facts. -/
private theorem InterleavedHolds.importBlock {optimistic : OptimisticStore preset fork}
    {store after : Store preset fork} {orphanParent : Root} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    (holds : InterleavedHolds optimistic store orphanParent)
    (rooted : SszType.hashTreeRoot signed.message = .ok root) (fresh : store.blocks[root]? = none)
    (added : store.onBlock config checks sources signed = .ok after)
    (notOrphanParent : root ≠ orphanParent) :
    InterleavedHolds (optimistic.importBlock root signed.message) after orphanParent := by
  obtain ⟨closed, linked, unknownBefore, hashes, bids, tracked⟩ := holds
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
  have imported : (optimistic.importBlock root signed.message).blocks =
      optimistic.blocks.insert root signed.message := rfl
  refine ⟨⟨fun r b found => ?_, fun r b p found parentFound => ?_⟩,
    linked.insert fresh notOrphanParent parentState earlier atSlot blocks states, unknown,
    hashes.onBlock added, bids.onBlock hashes linked.orphan unknown added, fun r member => ?_⟩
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

/-- The steps keep the facts, with the parent root of the anchor as the orphan parent. -/
private theorem Interleaved.holds {optimistic : OptimisticStore preset fork}
    {store : Store preset fork}
    (interleaved : Interleaved config anchorState anchorBlock gloas optimistic store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    InterleavedHolds optimistic store anchorBlock.parentRoot := by
  induction interleaved with
  | start reachable unknown same tracked =>
    exact ⟨.of_eq same, reachable.linked_of_unknown anchorSlot unknown, unknown,
      reachable.statesKeepBidHashes anchorHashes, reachable.linkedBids anchorHashes unknown,
      tracked⟩
  | frame _ blocks states holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked⟩ := holds
    exact ⟨⟨fun r b found => closed.kept r b (blocks ▸ found),
        fun r b p found parentFound => blocks ▸ closed.parents r b p (blocks ▸ found) parentFound⟩,
      linked.of_maps blocks states, blocks ▸ unknown, hashes.of_maps blocks states,
      bids.of_blocks blocks,
      fun r member => blocks ▸ tracked r member⟩
  | importBlock _ rooted fresh added notAnchorParent holds =>
    exact holds.importBlock rooted fresh added notAnchorParent
  | importPayload _ known holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked⟩ := holds
    refine ⟨⟨closed.kept, closed.parents⟩, linked, unknown, hashes, bids, fun r member => ?_⟩
    -- The new optimistic root is a block of the fork choice store, by the premise of the step.
    rcases List.mem_cons.mp member with rfl | earlier
    · exact known
    · exact tracked r earlier
  | validated _ validated holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked⟩ := holds
    obtain ⟨ancestors, -, stays, -, blocks⟩ := OptimisticStore.onValidPayload_spec _ validated
    exact ⟨⟨fun r b found => blocks ▸ closed.kept r b found,
        fun r b p found parentFound => closed.parents r b p found (blocks ▸ parentFound)⟩,
      linked, unknown, hashes, bids, fun r member => tracked r ((stays r).mp member).1⟩
  | @invalidated _ _ _ after _ _ invalidated removed holds =>
    obtain ⟨closed, linked, unknown, hashes, bids, tracked⟩ := holds
    obtain ⟨closed', bids', -, tracked'⟩ := closed.onInvalidatedPayload_removeFullDescendants gloas
      bids linked.parentsBelow tracked invalidated removed
    refine ⟨closed', linked.removeFullDescendants removed, ?_,
      hashes.removeFullDescendants removed, bids', tracked'⟩
    -- A removal only drops blocks.
    cases found : after.blocks[anchorBlock.parentRoot]? with
    | none => rfl
    | some block =>
      rw [Store.blocks_of_removeFullDescendants removed found] at unknown
      cases unknown

/-- From Gloas, the stores of a node keep the premises of the relation between their removals.

It assumes that the anchor block sits at or before the slot of the anchor state.

It assumes that the anchor state names hashes of the bid of the anchor block.

The fork choice store is then ancestor closed in the optimistic store, with linked bids.

Each known parent of the fork choice store sits below its child.

The fork choice store knows each optimistic root. -/
theorem Interleaved.premises {optimistic : OptimisticStore preset fork}
    {store : Store preset fork}
    (interleaved : Interleaved config anchorState anchorBlock gloas optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    --
    -- The state after a valid block sits at the slot of the block, so a genuine anchor meets that.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state names hashes of the bid of the anchor block.
    --
    -- The state after the anchor block meets that, with no payload of the anchor applied.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    optimistic.AncestorClosed store ∧ store.LinkedBids ∧ store.ParentsBelow ∧
      ∀ root ∈ optimistic.optimisticRoots, store.blocks.contains root :=
  have holds := interleaved.holds anchorSlot anchorHashes
  ⟨holds.closed, holds.bids, holds.linked.parentsBelow, holds.tracked⟩

/-- From Gloas, an invalid payload after any steps drops an optimistic root as the fork choice does.

It assumes that the anchor block sits at or before the slot of the anchor state.

It assumes that the anchor state names hashes of the bid of the anchor block.

An optimistic root stays exactly when it is not the first invalid block and the fork choice has it.
-/
theorem Interleaved.onInvalidatedPayload_removeFullDescendants
    {optimistic kept : OptimisticStore preset fork} {store after : Store preset fork}
    (interleaved : Interleaved config anchorState anchorBlock gloas optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state names hashes of the bid of the anchor block.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash))
    {first : Root} (invalidated : optimistic.onInvalidatedPayload first = .ok kept)
    (removed : store.removeFullDescendants gloas first = .ok after) {root : Root}
    (member : root ∈ optimistic.optimisticRoots) :
    root ∈ kept.optimisticRoots ↔ root ≠ first ∧ after.blocks.contains root :=
  have premises := interleaved.premises anchorSlot anchorHashes
  OptimisticStore.onInvalidatedPayload_removeFullDescendants gloas premises.1 premises.2.1
    invalidated removed member (premises.2.2.2 root member)

end OptimisticStore

end EthLib.Consensus
