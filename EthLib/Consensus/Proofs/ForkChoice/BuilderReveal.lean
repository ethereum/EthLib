module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal

import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: builder reveal safety

The honest proposer of the next slot builds on a payload that its payload committee saw on time.

[EIP-7732] states builder reveal safety under "Fork choice"; this is its half in the fork choice.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The honest proposer of the next slot builds on the full block of a timely, available payload. -/
theorem ProposalAt.buildsOnFull_of_timely {anchor : Store preset fork}
    -- The honest stores start from the anchor store, whose block is no later than its state.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot has a duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An honest validator proposes a block at the slot `next`, at the event `n`.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v next time n signed)
    -- An assumption on roots: the proposer's store holds no block at the anchor's parent root.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- From Gloas, the proposer's store holds a block of the slot before `next` at `root`.
    {gloas : .glamsterdam ≤ fork} {root : Root} {block : BeaconBlock preset fork}
    (found : ((e.world n).state v).blocks[root]? = some block)
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- That store has verified the payload of the block.
    (verified : ((e.world n).state v).isPayloadVerified gloas root = true)
    -- More than half of the payload committee voted that the payload came on time.
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    (timelyFound : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some timelyVotes)
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- More than half voted that its blob data is available.
    (availableFound :
      (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    -- The full node of the block is viable in that store.
    {nodes : List ForkChoiceNode}
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    (fullIn : ⟨root, .full⟩ ∈ nodes)
    -- The head of that store goes through the block.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head ⟨root, .pending⟩ = .ok true) :
    -- The proposed block has the block as its parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the block hash of the bid of the block, so its parent is full.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- The store of the proposer is reachable from the anchor, and linked under its parent root.
  have reachable := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have linked := reachable.linked_of_unknown anchorSlot unknown
  -- The store is at the slot `next` when it proposes.
  obtain ⟨begin, beginOk, timeEq⟩ := proposal.atStart
  have current := e.getCurrentSlot_of_slot_start slots proposal.genesis beginOk
    (proposal.atTime.trans timeEq) (by rw [proposal.atTime]; exact proposal.upToDate)
  -- The head goes through the full node of the block.
  obtain ⟨head, parent, headOk, headRoot, parentFound, status⟩ := proposal.onHead
  have full := reachable.isAncestor_full_getHead_of_timely anchorSlot unknown found nextOk current
    verified timelyFound timely availableFound available tree fullIn headOk (through head headOk)
  -- The parent of the accepted block sits before the slot `next`.
  obtain ⟨after, added⟩ := proposal.accepted
  have parentBelow : parent.slot < next := by
    cases rootOk : Serialization.Ssz.SszType.hashTreeRoot signed.message with
    | error err => simp [Store.onBlock, rootOk, bind, Except.bind, Except.mapError] at added
    | ok blockRoot =>
      obtain ⟨run⟩ := Store.onBlock_run rootOk (by simp [proposal.fresh blockRoot rootOk]) added
      -- The state of the parent sits at or after the parent, and before the new block.
      obtain ⟨pre, preFound, transition⟩ := run.parentState
      obtain ⟨known, knownFound, knownLe⟩ := linked.stateAfter _ _ preFound
      rw [parentFound, Option.some.injEq] at knownFound
      subst knownFound
      have earlier := (stateTransition_slot transition).1
      rw [proposal.inSlot] at earlier
      exact UInt64.lt_of_le_of_lt knownLe earlier
  -- So the parent sits at or before the slot of the block.
  have parentLe : parent.slot ≤ block.slot := by
    have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
    rw [UInt64.lt_iff_toNat_lt] at parentBelow
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at sum
    omega
  -- The walk from the head to the slot of the block stops at the head.
  have walk := Store.getAncestor_of_le (headRoot ▸ parentFound) parentLe
  simp only [Store.isAncestor, Store.block_ok_iff.mpr found, walk, gloas, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, Except.ok.injEq] at full
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at full
  obtain ⟨rootEq, fullEq⟩ := full
  have parentRoot := headRoot.symm.trans rootEq
  refine ⟨parentRoot, ?_⟩
  -- The parent is the block, and the head is its full node.
  rw [parentRoot, found, Option.some.injEq] at parentFound
  subst parentFound
  -- A full parent status means that the bid builds on the block hash of the parent bid.
  by_contra differs
  simp only [Store.parentPayloadStatus, gloas, differs, dite_true, ↓reduceIte] at status
  simp [← status] at fullEq

end EthLib.Consensus.Models.Network
