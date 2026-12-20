module

public import EthLib.Consensus.Proofs.ForkChoice.AncestorRoots
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ReqResp.Serving
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: by-range serving from a reachable fork-choice store

In a reachable store, every known block connects back to the anchor block by parent links.

Along that chain the slots increase, in the order that a by-range answer needs.

The anchor block must not be after the anchor state.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- In a reachable store, a known block other than the anchor has a known parent below it.

The anchor block must not be after the anchor state, and that puts the block above the anchor. -/
private theorem parent_of_ne_anchor {store : Store preset fork} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at a root other than that of the anchor.
    (found : store.blocks[root]? = some block) (notAnchorRoot : root ≠ anchorRoot) :
    -- The store knows its parent, at a lower slot.
    ∃ parent, store.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot ∧
      -- The block is above the anchor block.
      anchorBlock.slot < block.slot := by
  -- The block is not the anchor block, since each known block hashes to its own root.
  have notAnchor : block ≠ anchorBlock := by
    rintro rfl
    exact notAnchorRoot (Except.ok.inj ((reachable.root found).symm.trans anchorRooted))
  obtain ⟨_, -, -, fromParent⟩ := reachable.blockStatesFromParents found
  obtain ⟨parentState, _, _, signed, -, message, parentStateFound, transition⟩ :=
    fromParent notAnchor
  obtain ⟨parent, parentFound⟩ := reachable.known_of_blockState parentStateFound
  have lower : parentState.slot < block.slot := message ▸ (stateTransition_slot transition).1
  have parentLower := UInt64.lt_of_le_of_lt
    (reachable.slot_le_of_blockState anchorSlot parentFound parentStateFound) lower
  exact ⟨parent, parentFound, parentLower,
    UInt64.lt_of_le_of_lt (reachable.anchorSlot_le anchorSlot parentFound) parentLower⟩

/-- In a reachable store, the walk from a known block back to the anchor gives a chain.

The anchor and the blocks of the walk name each one before as parent, at increasing slots.

The walk keeps the roots it already holds after its own. -/
private theorem walkToAnchor {store : Store preset fork} {anchorRoot : Root}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    -- Every known block other than the anchor, at a slot up to `n`, has such a walk.
    ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork) (acc : List Root),
      block.slot.toNat ≤ n → root ≠ anchorRoot → store.blocks[root]? = some block →
      let anchorEntry : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      ∃ above : List ResponseBlock,
        store.getAncestorRoots root anchorRoot acc = .ok (above.map ResponseBlock.root ++ acc) ∧
        (∀ b ∈ above, ∃ value : BeaconBlock preset fork,
          store.block b.root = .ok value ∧
          SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
          b.parentRoot = value.parentRoot) ∧
        (∃ init, anchorEntry :: above =
          init ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }]) ∧
        ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
        ResponseBlock.slotsAscending (anchorEntry :: above) = true := by
  obtain ⟨keptRoot, keptHashed, kept⟩ := reachable.anchor_known
  rw [anchorRooted, Except.ok.injEq] at keptHashed
  subst keptHashed
  -- Each known block other than the anchor sits above the anchor slot.
  have higher : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      r ≠ anchorRoot → anchorBlock.slot < b.slot := fun _ _ found ne =>
    (parent_of_ne_anchor reachable anchorSlot anchorRooted found ne).choose_spec.2.2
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
      · simp [ResponseBlock.parentsLinked, allAdjacent, stop]
      · simp [ResponseBlock.slotsAscending, allAdjacent, up]
    · obtain ⟨p, pFound, lt, -⟩ := parent_of_ne_anchor reachable anchorSlot anchorRooted found ne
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
        exact allAdjacent_append_pair lk (by simp)
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.slotsAscending at asc ⊢
        rw [shape] at asc
        exact allAdjacent_append_pair asc (by simpa using lt)

/-- In a reachable store, the walk from each known block back to the anchor block succeeds.

With the anchor in front, it lists a chain: each block names the one before as parent.

Their slots increase, as the blocks above the anchor in a by-range answer must.

The block may be on any branch, so this says nothing on the chain of the head.

The anchor block must not be after the anchor state. -/
theorem ancestorChain_of_reachable {store : Store preset fork} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at `root`.
    (found : store.blocks[root]? = some block) :
    -- The anchor block as a served block, at its slot with its parent root and its root.
    let anchorEntry : ResponseBlock :=
      { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
    -- The walk lists the roots of the served blocks `above`, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each of them reads a known block that hashes to its root.
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      -- From the anchor up, each block names the one before it as parent.
      ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
      -- From the anchor up, the slots increase.
      ResponseBlock.slotsAscending (anchorEntry :: above) = true ∧
      -- The chain ends at the block.
      (anchorEntry :: above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } := by
  by_cases atAnchor : root = anchorRoot
  · -- The block is the anchor block, so the walk lists no root.
    subst atAnchor
    have kept : store.blocks[root]? = some block := found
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
      rw [anchorFound, Option.some.injEq] at kept
      subst kept
      rfl
  · obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
      walkToAnchor reachable anchorSlot anchorRooted _ root block [] (Nat.le_refl _)
        atAnchor found
    exact ⟨above, by simpa using walked, elems, lk, asc, by rw [shape]; simp⟩

end EthLib.Consensus.Proofs.ReqResp.Serving
