module

public import EthLib.Consensus.Proofs.BeaconApi.Debug
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync

/-!
# Proofs: the fork choice answer on a reachable store

A store that the handlers build with a forward clock never answers the fork choice with code 500.

That needs the state of the justified checkpoint, which a block alone does not store.

The bounds are those of the head computation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork} {config : Config}

namespace BeaconApi

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset} {optimistic : OptimisticStore preset fork}

/-- The response succeeds when each shown node has a weight and a validity. -/
private theorem forkChoiceResponse_exists_ok_of_nodes
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- Each node of a held block has a weight.
    (weight : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
        ∃ w, store.getWeight config fork (store.justifiedTally fork) node = .ok w)
    -- Each shown node has a validity, at the status that the API names.
    (validity : ∀ node ∈ viewNodes store config fork,
      ∃ v, nodeValidity optimistic ⟨node.root, viewStatus store config fork node⟩ = .ok v) :
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  have views : ∃ views, nodeViews config store optimistic = .ok views := by
    refine Base.mapM_exists_ok fun node mem => ?_
    obtain ⟨block, found⟩ := known_of_isTreeNode (mem_viewNodes.mp mem).1
    obtain ⟨value, atFork⟩ := forward.reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := forward.reachable.blockStatesFromParents (atFork ▸ found)
    obtain ⟨w, wOk⟩ := weight node block found
    obtain ⟨v, vOk⟩ := validity node mem
    have atBlock : store.blockAt fork node.root = .ok value :=
      Store.blockAt_ok_iff.mpr (atFork ▸ found)
    simp [nodeView, atBlock, Store.blockState, stateFound, wOk, vOk, bind, Except.bind, pure,
      Except.pure]
  obtain ⟨views, viewsOk⟩ := views
  simp [forkChoiceResponse, viewsOk, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Before Gloas, a forward store with its justified state never answers the fork choice with 500.

The hypotheses are those of the head computation, without the viable nodes. -/
theorem forkChoiceResponse_exists_ok (before : fork < .glamsterdam)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState fork store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  refine forkChoiceResponse_exists_ok_of_nodes forward
    (fun _ _ found => Store.getWeight_exists before forward anchorSlot unknown
      positive fits stateOk bounded found) fun node _ => ?_
  -- Before Gloas the chain ends at the block, so the validity is read.
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [nodeValidity, notGloas, bind, Except.bind, pure, Except.pure]

/-- From Gloas, a forward store with its justified state never answers the fork choice with 500.

The hypotheses are those of the head computation, without the viable nodes. -/
theorem forkChoiceResponse_exists_ok_of_gloas (gloas : .glamsterdam ≤ fork)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState fork store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    --
    -- Each held state must have its registry within the limit too.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store fork)
    -- Each set of active or known equivocating validators of that state weighs at most the cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state)
    -- The optimistic store holds the blocks of the store at its fork, as the exports build it.
    (sameBlocks : optimistic.blocks =
      store.blocks.filterMap fun _ (block : ForkedBeaconBlock preset) => block.get? fork) :
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  refine forkChoiceResponse_exists_ok_of_nodes forward
    (fun _ _ found => Store.getWeight_exists_of_gloas gloas forward anchorSlot unknown fit fits
      weights stateOk within held heads registered found) fun node mem => ?_
  obtain ⟨block, found⟩ := known_of_isTreeNode (mem_viewNodes.mp mem).1
  obtain ⟨block, rfl⟩ := forward.reachable.block_of_fork found
  -- The optimistic store holds a block exactly when the store holds it at its fork.
  have held {r : Root} {b : BeaconBlock preset fork} :
      optimistic.blocks[r]? = some b ↔ store.blocks[r]? = some ⟨fork, b⟩ := by
    rw [sameBlocks, Std.TreeMap.getElem?_filterMap']
    cases store.blocks[r]? <;> simp [Forked.get?_eq_some_iff]
  -- The payload chain of the block is read, as the blocks are those of the store.
  obtain ⟨roots, rootsOk⟩ := OptimisticStore.payloadChain_exists (store := optimistic)
    (fun root block parent blockFound parentFound =>
      forward.reachable.parentsBelow anchorSlot unknown root _ _ (held.mp blockFound)
        (held.mp parentFound)) (root := node.root) (block := block) (held.mpr found)
  by_cases full : viewStatus store config fork node = .full
  · simp [nodeValidity, full, bind, Except.bind, pure, Except.pure]
  · simp [nodeValidity, full, gloas, rootsOk, bind, Except.bind, pure, Except.pure]

end BeaconApi

end EthLib.Consensus
