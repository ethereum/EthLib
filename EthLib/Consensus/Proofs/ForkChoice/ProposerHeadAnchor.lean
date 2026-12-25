module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.ProposerHead

/-!
# Proofs: the choice of a proposer has no answer on a store that holds only its anchor

The choice reads the parent of the head, and such a store holds no block but the anchor.

So the choice fails at genesis and at a start from a checkpoint, before any other block.

The anchor must not be its own parent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- While a reachable store holds only its anchor, the choice of a proposer has no answer. -/
theorem Store.ReachableAt.getProposerHead_ne_ok_of_size_eq_one
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor block is not its own parent.
    (notOwnParent : SszType.hashTreeRoot anchorBlock ≠ .ok anchorBlock.parentRoot)
    -- The store holds no other block.
    (onlyAnchor : store.blocks.size = 1)
    {headNode chosen : ForkChoiceNode} {slot : Slot} :
    -- The choice has no answer, whatever the head and the slot.
    store.getProposerHead config fork headNode slot ≠ .ok chosen := by
  intro answered
  obtain ⟨-, block, parent, _, _, _, _, _, _, _, _, found, foundParent, -⟩ :=
    Store.getProposerHead_ok_iff.mp answered
  obtain ⟨root, hashed, known⟩ := reachable.anchor_known
  -- Every entry of the store is the only one.
  have length : store.blocks.toList.length = 1 := by
    rw [Std.TreeMap.length_toList]
    exact onlyAnchor
  obtain ⟨entry, only⟩ := List.length_eq_one_iff.mp length
  have same : ∀ {key : Root} {value : ForkedBeaconBlock preset},
      store.blocks[key]? = some value → (key, value) = entry := by
    intro key value held
    have listed := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr held
    rwa [only, List.mem_singleton] at listed
  have headEq := (same found).trans (same known).symm
  have parentEq := (same foundParent).trans (same known).symm
  rw [Prod.mk.injEq] at headEq parentEq
  exact notOwnParent (by rw [hashed, ← parentEq.1, headEq.2, ForkedBeaconBlock.parentRoot_mk])

end EthLib.Consensus
