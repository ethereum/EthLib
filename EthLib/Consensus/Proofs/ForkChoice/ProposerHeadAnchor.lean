module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.ProposerHead

/-!
# Proofs: the choice of a proposer has no answer on an anchor without its parent

The choice reads the parent of the head, so it fails when the store does not hold that parent.

A store holds no parent of its anchor until it adds one, so the choice fails at genesis.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- The choice of a proposer has no answer when the store does not hold the parent of the head. -/
theorem Store.getProposerHead_ne_ok_of_parent_unknown {headNode : ForkChoiceNode}
    {head : BeaconBlock preset fork} (known : store.blocks[headNode.root]? = some head)
    (unknown : store.blocks[head.parentRoot]? = none) (slot : Slot) (chosen : ForkChoiceNode) :
    store.getProposerHead config headNode slot ≠ .ok chosen := by
  intro answered
  obtain ⟨-, block, parent, _, _, _, _, _, _, _, _, found, foundParent, -⟩ :=
    Store.getProposerHead_ok_iff.mp answered
  rw [known, Option.some.injEq] at found
  subst found
  rw [unknown] at foundParent
  cases foundParent

/-- In a reachable store that lacks the parent of the anchor, a proposer has no answer on it. -/
theorem Store.Reachable.getProposerHead_ne_ok_of_anchor
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {headNode : ForkChoiceNode}
    -- The head is the anchor block.
    (anchored : SszType.hashTreeRoot anchorBlock = .ok headNode.root)
    (slot : Slot) (chosen : ForkChoiceNode) :
    -- The choice at that head has no answer, whatever the slot.
    store.getProposerHead config headNode slot ≠ .ok chosen := by
  obtain ⟨root, hashed, known⟩ := reachable.anchor_known
  rw [anchored, Except.ok.injEq] at hashed
  exact getProposerHead_ne_ok_of_parent_unknown (hashed ▸ known) unknown slot chosen

/-- While a reachable store holds one block, the choice of a proposer has no answer. -/
theorem Store.Reachable.getProposerHead_ne_ok_of_size_eq_one
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is not its own parent.
    (apart : SszType.hashTreeRoot anchorBlock ≠ .ok anchorBlock.parentRoot)
    -- The store holds no other block.
    (one : store.blocks.size = 1)
    (headNode : ForkChoiceNode) (slot : Slot) (chosen : ForkChoiceNode) :
    -- The choice has no answer, whatever the head and the slot.
    store.getProposerHead config headNode slot ≠ .ok chosen := by
  intro answered
  obtain ⟨-, block, parent, _, _, _, _, _, _, _, _, found, foundParent, -⟩ :=
    Store.getProposerHead_ok_iff.mp answered
  obtain ⟨root, hashed, known⟩ := reachable.anchor_known
  -- Every entry of the store is the only one.
  have length : store.blocks.toList.length = 1 := by rw [Std.TreeMap.length_toList]; exact one
  obtain ⟨entry, only⟩ := List.length_eq_one_iff.mp length
  have same : ∀ {key : Root} {value : BeaconBlock preset fork},
      store.blocks[key]? = some value → (key, value) = entry := by
    intro key value held
    have listed := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr held
    rwa [only, List.mem_singleton] at listed
  have headEq := (same found).trans (same known).symm
  have parentEq := (same foundParent).trans (same known).symm
  rw [Prod.mk.injEq] at headEq parentEq
  exact apart (by rw [hashed, ← parentEq.1, headEq.2])

end EthLib.Consensus
