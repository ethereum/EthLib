module

public import EthLib.Consensus.Proofs.BeaconApi.Debug
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Ghost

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

/-- The response succeeds when each shown node has a weight. -/
private theorem forkChoiceResponse_exists_ok_of_nodes
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- Each node of a held block has a weight.
    (weight : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
        ∃ w, store.getWeight config fork (store.justifiedTally fork) node = .ok w) :
    -- The response succeeds with some envelope.
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  have views : ∃ views, nodeViews config store optimistic = .ok views := by
    refine Base.mapM_exists_ok fun node mem => ?_
    obtain ⟨block, found⟩ := known_of_isTreeNode (mem_viewNodes.mp mem).1
    obtain ⟨value, atFork⟩ := forward.reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := forward.reachable.blockStatesFromParents (atFork ▸ found)
    obtain ⟨w, wOk⟩ := weight node block found
    simp [nodeView, Store.block, found, Store.forkedBlockState, stateFound, wOk, bind,
      Except.bind, pure, Except.pure]
  obtain ⟨views, viewsOk⟩ := views
  simp [forkChoiceResponse, viewsOk, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Before Gloas, a forward store with its justified state gives the fork choice no code 500. -/
theorem forkChoiceResponse_exists_ok
    -- The store is before Gloas.
    (before : fork < .glamsterdam)
    -- The handlers build the store from the anchor, and no tick sets its time back.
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
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The response succeeds with some envelope.
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  -- The hypotheses are those of the head computation, without the viable nodes.
  exact forkChoiceResponse_exists_ok_of_nodes forward
    (fun _ _ found => Store.getWeight_exists before forward anchorSlot unknown
      positive fits stateOk bounded found)

/-- From Gloas, a forward store with its justified state never answers the fork choice with 500. -/
theorem forkChoiceResponse_exists_ok_of_gloas
    -- The store is from Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor, and no tick sets its time back.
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
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have its registry within the limit.
    -- Each held state must have its registry within the limit too.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store fork)
    -- Each set of active or known equivocating validators of that state weighs at most the cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- The response succeeds with some envelope.
    ∃ envelope, forkChoiceResponse config store optimistic = .ok envelope := by
  -- The hypotheses are those of the head computation, without the viable nodes.
  exact forkChoiceResponse_exists_ok_of_nodes forward
    (fun _ _ found => Store.getWeight_exists_of_gloas gloas forward anchorSlot unknown fit fits
      weights stateOk within held heads registered found)

end BeaconApi

end EthLib.Consensus
