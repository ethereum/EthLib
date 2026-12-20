module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ReqResp.Serving

/-!
# Proofs: the ancestor chain of a reachable fork-choice store

In a reachable store, every known block connects back to the anchor block by parent links.

Along that chain the slots increase.

The anchor block must not be after the anchor state.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- In a reachable store, the walk from a known block back to the anchor gives a chain.

With the anchor in front, each block of the walk names the one before as parent, at a higher slot.

The roots gathered before the walk stay after the roots that it adds. -/
private theorem walkToAnchor {store : Store preset} {anchorRoot : Root}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    -- Every known block other than the anchor, at a slot up to `n`, has a walk to the anchor.
    ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork) (acc : List Root),
      block.slot.toNat ≤ n → root ≠ anchorRoot → store.blocks[root]? = some ⟨fork, block⟩ →
      let anchorEntry : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      ∃ above : List ResponseBlock,
        -- The walk lists the roots of `above`, oldest first, before the roots in `acc`.
        store.getAncestorRoots root anchorRoot acc = .ok (above.map ResponseBlock.root ++ acc) ∧
        -- Each of them reads a known block that hashes to its root, with its slot and parent root.
        (∀ b ∈ above, ∃ value : BeaconBlock preset fork,
          store.blockAt fork b.root = .ok value ∧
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
  have notAnchor : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some ⟨fork, b⟩ →
      r ≠ anchorRoot → b ≠ anchorBlock := fun found ne same =>
    ne (Except.ok.inj ((reachable.root found).symm.trans (same ▸ anchorRooted)))
  -- So it has a known parent below it.
  have parentBelow : ∀ {r : Root} {b : BeaconBlock preset fork},
      store.blocks[r]? = some ⟨fork, b⟩ → r ≠ anchorRoot →
        ∃ p : BeaconBlock preset fork, store.blocks[b.parentRoot]? = some ⟨fork, p⟩ ∧
          p.slot < b.slot := fun found ne => by
    obtain ⟨p, pFound, lt⟩ := reachable.parent_of_ne_anchor anchorSlot found (notAnchor found ne)
    -- Every block of the store is of the anchor's fork.
    obtain ⟨p, rfl⟩ := reachable.block_of_fork pFound
    exact ⟨p, pFound, lt⟩
  -- And it sits above the anchor slot.
  have higher : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some ⟨fork, b⟩ →
      r ≠ anchorRoot → anchorBlock.slot < b.slot := fun _ _ found ne => by
    obtain ⟨_, pFound, lower⟩ := parentBelow found ne
    exact UInt64.lt_of_le_of_lt (reachable.anchorSlot_le anchorSlot pFound) lower
  -- Each known block hashes to its own key in the store.
  have elem : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some ⟨fork, b⟩ →
      ∃ value : BeaconBlock preset fork, store.blockAt fork r = .ok value ∧
        SszType.hashTreeRoot value = .ok r ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot := by
    intro r b found
    exact ⟨b, blockAt_ok_iff.mpr found, reachable.root found, rfl, rfl⟩
  have terminal : store.block anchorRoot = .ok ⟨fork, anchorBlock⟩ := block_ok_iff.mpr kept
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
        simp [terminal, notLe, stop, bind, Except.bind, pure, Except.pure,
          ForkedBeaconBlock.slot_mk, ForkedBeaconBlock.parentRoot_mk]
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · simp [ResponseBlock.parentsLinked, allAdjacent, stop]
      · simp [ResponseBlock.slotsAscending, allAdjacent, up]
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
        simp only [terminal, stop, bind, Except.bind, pure, Except.pure, ↓reduceIte,
          ForkedBeaconBlock.slot_mk, ForkedBeaconBlock.parentRoot_mk]
        generalize hp : store.blocks[block.parentRoot]? = o
        rw [pFound] at hp
        subst hp
        simp [lt, walked, up, ForkedBeaconBlock.slot_mk]
      · intro b mem
        rcases List.mem_append.mp mem with mem | mem
        · exact elems b mem
        · rw [List.mem_singleton.mp mem]
          exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.parentsLinked at lk ⊢
        rw [shape] at lk
        exact allAdjacent_append_pair lk (by simp)
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.slotsAscending at asc ⊢
        rw [shape] at asc
        exact allAdjacent_append_pair asc (by simpa using lt)

/-- In a reachable store, the walk from each known block back to the anchor block succeeds.

With the anchor in front, it lists a chain: each block names the one before as parent.

Their slots increase.

The block may be on any branch: the head block is one case, and nothing here picks it out. -/
theorem _root_.EthLib.Consensus.Store.ReachableAt.getAncestorRoots_chain
    {store : Store preset} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at `root`.
    (found : store.blocks[root]? = some ⟨fork, block⟩) :
    -- The walk lists the roots of the blocks `above`, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each of them reads a known block that hashes to its root, with its slot and parent root.
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.blockAt fork b.root = .ok value ∧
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
    have kept : store.blocks[root]? = some ⟨fork, block⟩ := found
    refine ⟨[], ?_, by simp, by simp [ResponseBlock.parentsLinked, allAdjacent],
      by simp [ResponseBlock.slotsAscending, allAdjacent], ?_⟩
    · rw [Store.getAncestorRoots]
      generalize hb : store.blocks[root]? = o
      rw [kept] at hb
      subst hb
      simp [block_ok_iff.mpr kept, bind, Except.bind, pure, Except.pure]
    · obtain ⟨anchorRootOf, anchorHashed, anchorFound⟩ := reachable.anchor_known
      rw [anchorRooted, Except.ok.injEq] at anchorHashed
      subst anchorHashed
      rw [anchorFound, Option.some.injEq, Forked.mk.injEq, heq_eq_eq] at kept
      rw [← kept.2]
      rfl
  · obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
      walkToAnchor reachable anchorSlot anchorRooted _ root block [] (Nat.le_refl _)
        atAnchor found
    exact ⟨above, by simpa using walked, elems, lk, asc, by rw [shape]; simp⟩

end EthLib.Consensus.Proofs.ReqResp.Serving
