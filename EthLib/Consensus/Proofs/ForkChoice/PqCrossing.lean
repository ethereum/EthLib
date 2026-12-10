module

public import EthLib.Consensus.Proofs.ForkChoice.ReachableForks
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# `Consensus.Proofs.ForkChoice.PqCrossing`

A block runs from the state of its parent, which may be of an earlier fork.

So the first PQ block may build on a Heze block: it runs from the Heze state, across the upgrade.

That block keeps the votes of the payload committee on its Heze parent.

The payload timeliness of the parent still reads those votes at the Heze committee size.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} (config : Config)

namespace Store

/-- A new PQ block on a Heze parent of a reachable store runs across the upgrade.

The store holds the Heze state of the parent, and the block runs from it.

The store keeps the PQ state after the block at its root.

The block keeps the votes of the payload committee on its parent, and their verdict.

The verdict is a majority of the votes at the Heze committee size, not at the PQ one. -/
theorem onBlock_first_pq_keeps_parent_votes {anchorFork : Fork}
    {anchorState : BeaconState preset anchorFork} {anchorBlock : BeaconBlock preset anchorFork}
    {store after : Store preset}
    {checks : SignatureChecks} {sources : BlockSources preset .pq}
    {signed : SignedBeaconBlock preset .pq} {parent : BeaconBlock preset .hegota}
    {blockRoot : Root} {votes : Array (Option Bool)}
    (reachable : Reachable config anchorState anchorBlock store)
    (held : store.blocks[signed.message.parentRoot]? = some ⟨.hegota, parent⟩)
    (rooted : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (accepted : store.onBlock config checks sources signed = .ok after)
    (voted : store.payloadTimelinessVote[signed.message.parentRoot]? = some votes)
    (verified : store.isPayloadVerified signed.message.parentRoot = true) (timely : Bool) :
    (∃ parentState,
        store.blockStates[signed.message.parentRoot]? = some ⟨.hegota, parentState⟩ ∧
        ∃ state, stateTransitionAcross config checks sources.engine ⟨.hegota, parentState⟩
          signed true = .ok state ∧ after.blockStates[blockRoot]? = some ⟨.pq, state⟩) ∧
      after.payloadTimelinessVote[signed.message.parentRoot]? = some votes ∧
      after.payloadTimeliness signed.message.parentRoot timely =
        .ok (decide ((ptcSize preset .hegota).toNat / 2 <
          votes.toList.countP (· == some timely))) := by
  -- The parent is held, so the new block is another block and leaves its votes alone.
  have known : store.blocks.contains signed.message.parentRoot := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, held]
  have kept := onBlock_votes_of_pq (root := signed.message.parentRoot) (by decide) accepted known
    (by decide)
  have verdict := onBlock_payloadVerdicts_of_pq (root := signed.message.parentRoot) (by decide)
    accepted known (by decide) timely
  -- The parent of a reachable store has its state, and its votes the size of its committee.
  obtain ⟨parentState, parentKnown⟩ := reachable.blockState_of_block held
  have sized := reachable.payloadTimelinessVote_size held voted
  -- The block ran from the state of its parent, the Heze one.
  obtain ⟨-, -, pre, state, found, transition, stored⟩ := onBlock_new rooted new accepted
  cases found.symm.trans parentKnown
  refine ⟨⟨parentState, parentKnown, state, transition, stored⟩, kept.1.trans voted, ?_⟩
  rw [verdict.1]
  -- The verdict is a majority over `n / 2` of the `n` positions, for the votes as they were.
  have denominator : PAYLOAD_TIMELY_THRESHOLD_DENOMINATOR.toNat = 2 := by decide
  have majority := ptcMajority_iff (denominator := PAYLOAD_TIMELY_THRESHOLD_DENOMINATOR)
    (votes := votes) (value := timely)
  rw [denominator, sized] at majority
  simp only [payloadTimeliness, ptcVotes, voted, verified, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  exact Bool.eq_iff_iff.mpr (majority.trans decide_eq_true_iff.symm)

end Store

end EthLib.Consensus
