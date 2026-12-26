module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ReqResp.Serving

/-!
# Proofs: the ancestor chain of a reachable fork-choice store

In a reachable store, every known block connects back to the anchor block by parent links.

Along that chain the slots increase.

The anchor block must not be after the anchor state.

With an accepted backfill, the chain to the selected head gives the exact range answer.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- In a reachable store, the walk from a known block back to the anchor gives a chain.

With the anchor in front, each block of the walk names the one before as parent, at a higher slot.

The roots gathered before the walk stay after the roots that it adds. -/
private theorem walkToAnchor {store : Store preset fork} {anchorRoot : Root}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    -- Every known block other than the anchor, at a slot up to `n`, has a walk to the anchor.
    ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork) (acc : List Root),
      block.slot.toNat ≤ n → root ≠ anchorRoot → store.blocks[root]? = some block →
      let anchorEntry : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      ∃ above : List ResponseBlock,
        -- The walk lists the roots of `above`, oldest first, before the roots in `acc`.
        store.getAncestorRoots root anchorRoot acc = .ok (above.map ResponseBlock.root ++ acc) ∧
        -- Each of them reads a known block that hashes to its root, with its slot and parent root.
        (∀ b ∈ above, ∃ value : BeaconBlock preset fork,
          store.block b.root = .ok value ∧
          SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
          b.parentRoot = value.parentRoot) ∧
        -- With the anchor in front, the chain ends at the block.
        (∃ init, anchorEntry :: above =
          init ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }]) ∧
        -- From the anchor up, each block names the one before it as parent.
        ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
        -- From the anchor up, the slots increase.
        ResponseBlock.slotsAscending (anchorEntry :: above) = true := by
  obtain ⟨keptRoot, keptHashed, kept⟩ := reachable.anchor_known
  rw [anchorRooted, Except.ok.injEq] at keptHashed
  subst keptHashed
  -- Each known block at a root other than the anchor's is not the anchor block.
  have notAnchor : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
      r ≠ anchorRoot → b ≠ anchorBlock := fun found ne same =>
    ne (Except.ok.inj ((reachable.root found).symm.trans (same ▸ anchorRooted)))
  -- So it has a known parent below it.
  have parentBelow : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
      r ≠ anchorRoot → ∃ p, store.blocks[b.parentRoot]? = some p ∧ p.slot < b.slot :=
    fun found ne => reachable.parent_of_ne_anchor anchorSlot found (notAnchor found ne)
  -- And it sits above the anchor slot.
  have higher : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      r ≠ anchorRoot → anchorBlock.slot < b.slot := fun _ _ found ne => by
    obtain ⟨_, pFound, lower⟩ := parentBelow found ne
    exact UInt64.lt_of_le_of_lt (reachable.anchorSlot_le anchorSlot pFound) lower
  -- Each known block hashes to its own key in the store.
  have elem : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      ∃ value : BeaconBlock preset fork, store.block r = .ok value ∧
        SszType.hashTreeRoot value = .ok r ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot := by
    intro r b found
    exact ⟨b, block_ok_iff.mpr found, reachable.root found, rfl, rfl⟩
  have terminal : store.block anchorRoot = .ok anchorBlock := block_ok_iff.mpr kept
  intro n
  induction n with
  | zero =>
    intro root block acc small ne found
    have := UInt64.lt_iff_toNat_lt.mp (higher root block found ne)
    omega
  | succ n ih =>
    intro root block acc small ne found
    have up := higher root block found ne
    have notLe : ¬ block.slot ≤ anchorBlock.slot := UInt64.not_le.mpr up
    obtain ⟨value, blockOk, hashed, slotEq, parentEq⟩ := elem root block found
    by_cases stop : block.parentRoot = anchorRoot
    · refine ⟨[{ slot := block.slot, parentRoot := block.parentRoot, root := root }], ?_, ?_,
        ⟨[_], rfl⟩, ?_, ?_⟩
      · rw [Store.getAncestorRoots]
        generalize hb : store.blocks[root]? = o
        rw [found] at hb
        subst hb
        simp [terminal, notLe, stop, bind, Except.bind, pure, Except.pure]
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · simp [ResponseBlock.parentsLinked, stop]
      · simp [ResponseBlock.slotsAscending, up]
    · obtain ⟨p, pFound, lt⟩ := parentBelow found ne
      obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
        ih block.parentRoot p (root :: acc)
          (by have := UInt64.lt_iff_toNat_lt.mp lt; omega) stop pFound
      refine ⟨above ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }],
        ?_, ?_, ⟨_, by rw [← List.cons_append, shape, List.append_assoc]⟩, ?_, ?_⟩
      · rw [Store.getAncestorRoots]
        generalize hb : store.blocks[root]? = o
        rw [found] at hb
        subst hb
        simp only [terminal, stop, bind, Except.bind, pure, Except.pure, ↓reduceIte]
        generalize hp : store.blocks[block.parentRoot]? = o
        rw [pFound] at hp
        subst hp
        simp [lt, walked, up]
      · intro b mem
        rcases List.mem_append.mp mem with mem | mem
        · exact elems b mem
        · rw [List.mem_singleton.mp mem]
          exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.parentsLinked at lk ⊢
        rw [shape] at lk
        exact isChain_append_pair lk (by simp)
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.slotsAscending at asc ⊢
        rw [shape] at asc
        exact isChain_append_pair asc (by simpa using lt)

/-- In a reachable store, the walk from each known block back to the anchor block succeeds.

With the anchor in front, it lists a chain: each block names the one before as parent.

Their slots increase.

The block may be on any branch: the head block is one case, and nothing here picks it out. -/
theorem _root_.EthLib.Consensus.Store.Reachable.getAncestorRoots_chain
    {store : Store preset fork} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at `root`.
    (found : store.blocks[root]? = some block) :
    -- The walk lists the roots of the blocks `above`, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each of them reads a known block that hashes to its root, with its slot and parent root.
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      -- From the anchor block up, each block names the one before it as parent.
      ResponseBlock.parentsLinked
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- From the anchor block up, the slots increase.
      ResponseBlock.slotsAscending
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- The chain ends at the block.
      ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } := by
  by_cases atAnchor : root = anchorRoot
  · -- The block is the anchor block, so the walk lists no root.
    subst atAnchor
    have kept : store.blocks[root]? = some block := found
    refine ⟨[], ?_, by simp, by simp [ResponseBlock.parentsLinked],
      by simp [ResponseBlock.slotsAscending], ?_⟩
    · rw [Store.getAncestorRoots]
      generalize hb : store.blocks[root]? = o
      rw [kept] at hb
      subst hb
      simp [block_ok_iff.mpr kept, bind, Except.bind, pure, Except.pure]
    · obtain ⟨anchorRootOf, anchorHashed, anchorFound⟩ := reachable.anchor_known
      rw [anchorRooted, Except.ok.injEq] at anchorHashed
      subst anchorHashed
      rw [anchorFound, Option.some.injEq] at kept
      subst kept
      rfl
  · obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
      walkToAnchor reachable anchorSlot anchorRooted _ root block [] (Nat.le_refl _)
        atAnchor found
    exact ⟨above, by simpa using walked, elems, lk, asc, by rw [shape]; simp⟩

/-- A node serves the requested part of the chain from its backfill to its selected head. -/
theorem _root_.EthLib.Consensus.Store.Reachable.serveBlocksByRange_of_getHead
    {store : Store preset fork} {anchorRoot : Root} {head : ForkChoiceNode}
    {checks : SignatureChecks} {backfilled : List ResponseBlock}
    {signedBlocks : List ((blockFork : Fork) × SignedBeaconBlock preset blockFork)}
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Fork choice selects this head in that store.
    (selected : store.getHead config = .ok head)
    -- The anchor block hashes to the root where the walk stops.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block has the slot of the latest block header of the anchor state.
    (atSlot : anchorBlock.slot = anchorState.latestBlockHeader.slot)
    -- It also has the parent root of that header.
    (named : anchorBlock.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The node accepts the backfill below that header.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok backfilled) :
    -- The walk from the head lists exactly the roots above the anchor, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots head.root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each entry has the root, slot and parent root of the block at that root in the store.
      (∀ b ∈ above, ∃ block, store.block b.root = .ok block ∧
        SszType.hashTreeRoot block = .ok b.root ∧ b.slot = block.slot ∧
        b.parentRoot = block.parentRoot) ∧
      -- The backfill and the walk share the anchor block, which occurs once at the join.
      let anchor : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      let blocks := backfilled ++ anchor :: above
      -- The chain ends at the selected head, even when it is the anchor.
      blocks.getLast?.map ResponseBlock.root = some head.root ∧
      -- The same chain serves every request, given the serving fork and earliest available slot.
      ∀ (servedFork : Fork) (earliest : Slot) (request : BeaconBlocksByRangeRequest),
        let history : BlockHistory := { earliestAvailableSlot := earliest, blocks }
        -- The node reports ResourceUnavailable for a range that starts before that slot.
        if request.startSlot < earliest then
          serveBlocksByRange config servedFork history request = .resourceUnavailable
        else
          -- It serves the blocks in range, in order, up to the count and the fork limit.
          let answer := (blocks.filter fun b => request.containsSlot b.slot).take
            (min request.count.toNat (config.maxRequestBlocks servedFork).toNat)
          serveBlocksByRange config servedFork history request = .blocks answer ∧
            -- That list passes the response check.
            isValidBlocksByRangeResponse config servedFork request answer = true := by
  obtain ⟨block, found⟩ := getHead_known selected
  obtain ⟨above, walked, entries, linked, ascending, last⟩ :=
    reachable.getAncestorRoots_chain anchorSlot anchorRooted found
  refine ⟨above, walked, entries, ?_⟩
  intro anchor blocks
  refine ⟨?_, ?_⟩
  · -- The anchor makes the part after the backfill nonempty.
    simp only [blocks, List.getLast?_append, anchor, last]
    rfl
  intro servedFork earliest request history
  split
  · rename_i below
    exact serveBlocksByRange_eq_resourceUnavailable_iff.mpr below
  · rename_i available
    -- The two chains meet at the anchor, so the slots increase across the join.
    have ordered : ResponseBlock.slotsAscending history.blocks = true :=
      isChain_append_cons (chain_backfillFromAnchor (anchor := anchor) computed named atSlot).2
        ascending
    have served := serveBlocksByRange_eq_filter (config := config) (fork := servedFork)
      (history := history) (request := request) ordered (UInt64.not_lt.mp available)
    exact ⟨served, isValidBlocksByRangeResponse_of_backfillFromAnchor (anchor := anchor)
      computed named atSlot linked ascending rfl served⟩

end EthLib.Consensus.Proofs.ReqResp.Serving
