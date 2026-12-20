module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: builder reveal safety

An honest proposer whose head goes through a block builds on its payload when seen on time.

[EIP-7732] states builder reveal safety under "Fork choice"; this is the step of an honest proposer.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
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

/-- An honest proposer whose head is above a block with a timely payload builds on its full node. -/
theorem ProposalAt.extendsPayload_of_timely {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot has a duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- That validator proposes the block `signed` at the slot `next`, at the event `n`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {root : Root} {block : BeaconBlock preset fork}
    -- The proposer's store holds a block at `root`.
    (found : ((e.world n).state v).blocks[root]? = some ⟨fork, block⟩)
    -- That block is of the slot just before `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- That store has verified the payload of the block.
    (verified : ((e.world n).state v).isPayloadVerified root = true)
    {timelyVotes availableVotes : Array (Option Bool)}
    -- The store holds the timeliness votes of the payload committee for the block.
    (timelyFound : ((e.world n).state v).payloadTimelinessVote[root]? = some timelyVotes)
    -- More than half of the payload committee voted that the payload came on time.
    (timely : timelyVotes.size / 2 < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes of the payload committee for the block.
    (availableFound :
      ((e.world n).state v).payloadDataAvailabilityVote[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : availableVotes.size / 2 < availableVotes.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its viable nodes.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- Its full node is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of that store goes through the block; under the duty, this is the first part below.
    (through : ∀ head, ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root } = .ok true) :
    -- The proposed block has the block as its parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the block hash of the bid of the block, so its parent is full.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- The store of the proposer is reachable from the anchor, and linked under its parent root.
  have reachable := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  have linked := reachable.linked_of_unknown anchorSlot unknown
  -- The store is at the slot `next` when it proposes.
  obtain ⟨begin, beginOk, timeEq⟩ := proposal.atStart
  have current := e.getCurrentSlot_of_slot_start slots proposal.genesis beginOk
    (proposal.atTime.trans timeEq) (by rw [proposal.atTime]; exact proposal.upToDate)
  -- The head goes through the full node of the block.
  obtain ⟨head, parent, headOk, headRoot, parentFound, status⟩ := proposal.onHead
  have full := reachable.isAncestor_full_getHead_of_timely anchorSlot unknown gloas found nextOk
    current verified timelyFound timely availableFound available tree fullIn headOk
    (through head headOk)
  -- The parent of the accepted block sits before the slot `next`.
  obtain ⟨after, added⟩ := proposal.accepted
  obtain ⟨blockRoot, rooted⟩ :
      ∃ blockRoot, Serialization.Ssz.SszType.hashTreeRoot signed.message = .ok blockRoot := by
    revert added
    unfold Store.onBlock
    cases Serialization.Ssz.SszType.hashTreeRoot signed.message <;>
      simp [Except.mapError, bind, Except.bind]
  -- The store holds the state after the parent, at the fork of the anchor.
  obtain ⟨parentState, parentStateFound⟩ := reachable.reachable.blockState_of_block parentFound
  obtain ⟨parentValue, parentStateEq⟩ := reachable.blockState_of_fork parentStateFound
  rw [parentStateEq] at parentStateFound
  have parentBelow : parent.slot < next := proposal.inSlot ▸
    parentSlot_of_onBlock (parentState := ⟨fork, parentValue⟩) linked rooted
      (by simp [proposal.fresh blockRoot rooted]) added parentFound parentStateFound
  -- So the parent sits at or before the slot of the block.
  have parentLe : parent.slot ≤ block.slot := by
    have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
    rw [UInt64.lt_iff_toNat_lt] at parentBelow
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at sum
    omega
  -- The head descends from the full node of the block, so its walk reaches that node.
  obtain ⟨reached, reachedFound, walked⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : reached = ⟨fork, block⟩ := Option.some.inj (reachedFound.symm.trans found)
  -- The walk from the head to the slot of the block stops at the head, so the head is that node.
  rw [Store.getAncestor_of_le (slot := ForkedBeaconBlock.slot ⟨fork, block⟩)
    (headRoot ▸ parentFound) parentLe, Except.ok.injEq] at walked
  subst walked
  refine ⟨headRoot.symm, ?_⟩
  -- The parent is the block, and the head is its full node.
  rw [← headRoot, found, Option.some.injEq] at parentFound
  subst parentFound
  -- A full parent status means that the bid builds on the block hash of the parent bid.
  exact (Store.parentPayloadStatus_eq_full_iff gloas).mp status

end EthLib.Consensus.Models.Network
