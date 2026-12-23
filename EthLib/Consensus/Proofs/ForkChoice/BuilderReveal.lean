module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: builder reveal safety

An honest proposer whose head goes through a block builds on its payload when seen on time.

Its block then applies that payload, and queues the builder's payment if the window holds it.

An honest attester of the next slot above that block votes for its full node or a child built on it.

[EIP-7732] states builder reveal safety under "Fork choice"; these are steps of honest validators.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz.SszType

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

section Helpers

/-- For a block other than the anchor, its stored state holds its bid at the slot of its header. -/
private theorem stored_latestBid
    -- The store, block root, block and stored state.
    {s : Store preset} {r : Root} {parent : BeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The store is reachable from the anchor.
    (reach : Store.ReachableAt config anchorState anchorBlock s)
    -- The block is stored at `r` and differs from the anchor block.
    (found : s.blocks[r]? = some ⟨fork, parent⟩) (other : parent ≠ anchorBlock)
    -- The store holds `post` at `r`.
    (held : s.blockStates[r]? = some ⟨fork, post⟩)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest bid of `post` is the bid of the block, at the slot of the latest header.
    post.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      (post.latestExecutionPayloadBid gloas).slot = post.latestBlockHeader.slot := by
  obtain ⟨kept, keptHeld, -, history⟩ := reach.blockStatesFromParents found
  simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
    at keptHeld
  subst keptHeld
  obtain ⟨_, _, _, _, -, msg, -, ok⟩ := history other
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  rw [msg] at processed
  exact ⟨latestExecutionPayloadBid_processBlock gloas processed,
    latestExecutionPayloadBid_slot_processBlock gloas processed⟩

/-- Empty slots keep the slot of the latest block header. -/
private theorem processSlots_latestBlockHeader_slot {post pre : BeaconState preset fork}
    {slot : Slot} (ok : processSlots config checks post slot = .ok pre) :
    pre.latestBlockHeader.slot = post.latestBlockHeader.slot := by
  refine invariant_of_processSlots
    (fun t => t.latestBlockHeader.slot = post.latestBlockHeader.slot)
    (fun same step => ?_) rfl ok
  obtain ⟨_, cached, -, -, header, -⟩ := advanceSlot_cachedRoots step
  rw [header, (builderFrame_processSlot cached).headerSlot, same]

/-- Builder debt covered at the anchor stays covered in each stored state with small registries. -/
private theorem builderDebtCovered_of_stored
    -- The store, a root, and the fork, Gloas or later.
    {s : Store preset} {r : Root} {gloas : .glamsterdam ≤ fork}
    -- The store is reachable from the anchor.
    (reach : Store.ReachableAt config anchorState anchorBlock s)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas)
    -- The store holds `post` at `r`.
    {post : BeaconState preset fork} (held : s.blockStates[r]? = some ⟨fork, post⟩) :
    -- If both registries of `post` hold at most 2^40 entries, its builder debt is covered.
    post.validators.data.size ≤ 2 ^ 40 → (post.builders gloas).data.size ≤ 2 ^ 40 →
      BuilderDebtCovered post gloas := by
  refine reach.blockState_induction reach.blockStatesFromParents (fun _ t =>
    t.validators.data.size ≤ 2 ^ 40 → (t.builders gloas).data.size ≤ 2 ^ 40 →
      BuilderDebtCovered t gloas) (fun _ _ _ _ => debt) ?_ held
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ ok ih hv hb
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have grow := processBlock_buildersGrow gloas run.block.processedOk
  rw [processSlots_builders gloas run.advancedOk] at grow
  have vals := Nat.le_trans (processSlots_registryGrows run.advancedOk)
    (frame_processBlock run.block.processedOk).registryGrows
  exact (ih (vals.trans hv) (grow.trans hb)).stateTransition positive two hv hb ok

/-- Importing a fresh block into the store records the state transition output at its root. -/
private theorem onBlock_fresh_stateTransition
    -- The store before and after, the signed block and the parent post-state.
    {s next : Store preset} {signed : SignedBeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The parent post-state is stored at the parent root.
    (held : s.blockStates[signed.message.parentRoot]? = some ⟨fork, post⟩)
    -- The block root is not already in the store.
    (fresh : ∀ root, hashTreeRoot signed.message = .ok root → s.blocks.contains root = false)
    -- Importing the signed block succeeds with `next`.
    (added : s.onBlock config checks sources signed = .ok next) :
    -- The block hashes to `root`, whose stored state equals the state transition output.
    ∃ root after, hashTreeRoot signed.message = .ok root ∧
      next.blockStates[root]? = some ⟨fork, after⟩ ∧
      stateTransition config checks sources.engine post signed true = .ok after := by
  have step := added
  unfold Store.onBlock at step
  obtain ⟨root, hashed, -⟩ := bind_ok_iff.mp step
  have hashed := mapError_ok_iff.mp hashed
  have new : ¬ s.blocks.contains root := Bool.eq_false_iff.mp (fresh root hashed)
  obtain ⟨-, -, input, after, read, ok, saved⟩ := Store.onBlock_new hashed new added
  rw [held, Option.some.injEq] at read
  subst read
  -- The store holds the parent state at the fork of the block, so no upgrade runs on the way.
  exact ⟨root, after, hashed, saved, stateTransition_of_stateTransitionAcross ok⟩

/-- When the bid of a block builds on the parent bid, the parent payload step applies it. -/
private theorem processParentExecutionPayload_applied
    -- The state before, the state after the parent payload, and the block body.
    {pre mid : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block bid builds on the parent bid's block hash.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (pre.latestExecutionPayloadBid gloas).blockHash)
    -- Processing the parent execution payload succeeds with `mid`.
    (ok : processParentExecutionPayload config checks pre gloas body = .ok mid) :
    -- The parent requests have the root in the parent bid, and applying them gives `mid`.
    parentRequestsRoot config (pre.latestExecutionPayloadBid gloas)
        (body.parentExecutionRequests gloas) =
        .ok (pre.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      applyParentExecutionPayload config checks pre gloas
        (body.parentExecutionRequests gloas) = .ok mid := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  rw [ite_eq_right (not_not.mpr full)] at ok
  obtain ⟨root, rooted, tail⟩ := bind_ok_iff.mp ok
  obtain ⟨_, equal, applied⟩ := bind_ok_iff.mp tail
  exact ⟨(ensure_ok_iff.mp equal) ▸ rooted, applied⟩

/-- A head above the full node of the previous slot is either that full node or a direct child. -/
private theorem vote_head_cases
    -- The store, parent root, next slot, parent and head blocks, head node and attestation fields.
    {s : Store preset} {r : Root} {next : Slot}
    {parent headBlock : BeaconBlock preset fork} {head : ForkChoiceNode}
    {data : AttestationData} {i : CommitteeIndex}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The parent block is stored at `r` and sits one slot before `next`.
    (found : s.blocks[r]? = some ⟨fork, parent⟩)
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The head descends from the full node of `r`.
    (full : s.isAncestor fork head { root := r, payloadStatus := .full } = .ok true)
    -- The head block is stored and sits at or before `next`.
    (known : s.blocks[head.root]? = some ⟨fork, headBlock⟩) (bound : headBlock.slot ≤ next)
    -- The attestation data index matches the fork-choice head.
    (index : attestationDataIndex fork next headBlock.slot i head.payloadStatus = .ok data.index) :
    -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
    (head = { root := r, payloadStatus := .full } ∧ data.index = 1) ∨
      (headBlock.slot = next ∧ headBlock.parentRoot = r ∧ data.index = 0 ∧
        (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  obtain ⟨block, read, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = ⟨fork, parent⟩ := Option.some.inj (read.symm.trans found)
  change s.getAncestor fork head parent.slot = .ok _ at walk
  have sum := (Uint64.addChecked_ok_iff.mp succ).2
  rw [UInt64.toNat_one] at sum
  obtain ⟨start, held, cases⟩ := Store.getAncestor_ok_cases walk
  have same : start = ⟨fork, headBlock⟩ := Option.some.inj (held.symm.trans known)
  subst start
  rw [UInt64.le_iff_toNat_le] at bound
  simp only [ForkedBeaconBlock.slot_mk] at cases
  rcases cases with stop | ⟨above, prev, prevHeld, lower, reached⟩
  · have eq := Except.ok.inj ((Store.getAncestor_of_le known stop).symm.trans walk)
    have different : headBlock.slot ≠ next := by
      rw [UInt64.le_iff_toNat_le] at stop
      intro heq
      rw [heq] at stop
      omega
    rw [eq, attestationDataIndex_of_glamsterdam_of_ne gloas different] at index
    exact .inl ⟨eq, (Except.ok.inj index).symm⟩
  · rw [UInt64.le_iff_toNat_le] at above
    rw [UInt64.lt_iff_toNat_lt] at lower
    have atNext : headBlock.slot = next := UInt64.toNat_inj.mp (by omega)
    have le : prev.slot ≤ parent.slot := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [Store.getAncestor_of_le (node := ⟨ForkedBeaconBlock.parentRoot ⟨fork, headBlock⟩,
      Store.parentPayloadStatus fork ⟨fork, headBlock⟩ prev⟩) prevHeld le] at reached
    have eq := Except.ok.inj reached
    have rootEq : headBlock.parentRoot = r := congrArg ForkChoiceNode.root eq
    have status := congrArg ForkChoiceNode.payloadStatus eq
    have prevAt : s.blocks[r]? = some prev := by
      rw [← rootEq]
      exact prevHeld
    obtain rfl : prev = ⟨fork, parent⟩ := Option.some.inj (prevAt.symm.trans found)
    rw [attestationDataIndex_of_glamsterdam_of_eq gloas atNext] at index
    exact .inr ⟨atNext, rootEq, (Except.ok.inj index).symm,
      (Store.parentPayloadStatus_eq_full_iff gloas).mp status⟩

end Helpers

/-- A timely payload puts an honest next-slot vote through the block on its full node or a child. -/
theorem VoteAt.head_full_of_timely {anchor : Store preset}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest validators start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {i : CommitteeIndex} {time n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- Validator `v` casts a duty vote at slot `next`.
    (vote : VoteAt e v next i time n att indexed)
    {due : UInt64}
    -- The vote happens at the attestation deadline of slot `next`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs next time)
    -- The attestation due offset in milliseconds.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The due offset falls within the slot duration.
    (inside : due < config.SLOT_DURATION_MS)
    -- The parent root of the anchor names no block of the voter's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {r : Root} {parent : BeaconBlock preset fork}
    -- The voter's store holds the parent block at `r`.
    (found : ((e.world n).state v).blocks[r]? = some ⟨fork, parent⟩)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The store has verified the payload of the parent block.
    (verified : ((e.world n).state v).isPayloadVerified r = true)
    {tv av : Array (Option Bool)}
    -- The store holds the timeliness votes for the parent block.
    (times : ((e.world n).state v).payloadTimelinessVote[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : ((e.world n).state v).payloadDataAvailabilityVote[r]? = some av)
    -- More than half of the PTC voted available.
    (available : av.size / 2 < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config fork = .ok h →
      ((e.world n).state v).isAncestor fork h { root := r } = .ok true) :
    -- There exists a fork-choice head `head` for the voter's store.
    ∃ head,
      -- The store selects `head`.
      ((e.world n).state v).getHead config fork = .ok head ∧
      -- The attestation votes for `head.root`.
      att.data.beaconBlockRoot = head.root ∧
      -- The head descends from the full node of the parent block.
      ((e.world n).state v).isAncestor fork head { root := r, payloadStatus := .full } =
        .ok true ∧
      -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
      ((head = { root := r, payloadStatus := .full } ∧ att.data.index = 1) ∨
        ∃ child : BeaconBlock preset fork,
          ((e.world n).state v).blocks[head.root]? = some ⟨fork, child⟩ ∧
          child.slot = next ∧ child.parentRoot = r ∧ att.data.index = 0 ∧
          (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  obtain ⟨atSlot, -, head, block, headOk, known, voted, bound⟩ :=
    vote.data_head anchored anchorSlot start honest deadline dueOk inside
  have current := getCurrentSlot_of_attestationDeadline vote.genesis vote.upToDate.1
    deadline dueOk inside
  have full := reach.isAncestor_full_getHead_of_timely anchorSlot unknown gloas found succ
    current verified times timely votes available tree viable headOk (through head headOk)
  refine ⟨head, headOk, voted, full, ?_⟩
  obtain ⟨h, entry, _, _, read, held, -, -, made⟩ := vote.honestData
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  obtain rfl : entry = block := Option.some.inj (held.symm.trans known)
  obtain ⟨index, -, atState, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [← atState, atSlot] at index
  -- The head block is a block of the anchor's fork, as each block of the store.
  obtain ⟨child, rfl⟩ := reach.block_of_fork known
  rcases vote_head_cases gloas found succ full known bound index with fullCase | childCase
  · exact .inl fullCase
  · exact .inr ⟨child, known, childCase⟩

/-- An honest proposal above a timely payload applies it and queues its payment if still pending. -/
theorem ProposalAt.paymentRelease_of_timely {anchor : Store preset}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest validators start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot has positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- Validator `v` proposes `signed` at slot `next`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {r : Root} {parent : BeaconBlock preset fork}
    -- The proposer's store holds the parent block at `r`.
    (found : ((e.world n).state v).blocks[r]? = some ⟨fork, parent⟩)
    -- The parent block is distinct from the anchor block.
    (other : parent ≠ anchorBlock)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The store has verified the payload of the parent block.
    (verified : ((e.world n).state v).isPayloadVerified r = true)
    {tv av : Array (Option Bool)}
    -- The store holds the timeliness votes for the parent block.
    (times : ((e.world n).state v).payloadTimelinessVote[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : ((e.world n).state v).payloadDataAvailabilityVote[r]? = some av)
    -- More than half of the PTC voted available.
    (available : av.size / 2 < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config fork = .ok h →
      ((e.world n).state v).isAncestor fork h { root := r } = .ok true)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas) :
    -- There exist states `post`, `pre` and `mid`, a store `out`, a root and its state `after`.
    ∃ post pre mid out root after,
      -- The store holds `post` for the parent, and the empty slots up to `next` take it to `pre`.
      ((e.world n).state v).blockStates[r]? = some ⟨fork, post⟩ ∧
      processSlots config checks post next = .ok pre ∧
      -- The state `pre` has the bid of the parent as its latest bid, at the slot of the parent.
      pre.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      pre.latestBlockHeader.slot = parent.slot ∧
      -- Importing the proposal succeeds, and the new store holds `after` at its root.
      ((e.world n).state v).onBlock config checks sources signed = .ok out ∧
      hashTreeRoot signed.message = .ok root ∧
      out.blockStates[root]? = some ⟨fork, after⟩ ∧
      -- The state `after` is the block step of the proposal on `pre`.
      processBlock config checks sources.engine pre signed.message = .ok after ∧
      -- The parent payload step of the proposal gives `mid`.
      processParentExecutionPayload config checks pre gloas signed.message.body = .ok mid ∧
      -- It applies the parent payload: the latest block hash is the block hash of the parent bid.
      mid.latestBlockHash gloas = (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- The slot of the parent is marked as having a payload.
      (mid.executionPayloadAvailability gloas).bits[
        (parent.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true ∧
      -- If the registries of `after` hold at most 2^40 entries each, as the release requires,
      (after.validators.data.size ≤ 2 ^ 40 → (after.builders gloas).data.size ≤ 2 ^ 40 →
        -- and the window of `pre` still holds the parent payment with a positive amount,
        PaymentInWindow pre gloas parent.slot →
        -- then the parent payload step releases exactly the parent payment,
        PaymentRelease pre mid gloas [parent.slot] ∧
        -- the rest of the block releases nothing, and the parent payment is closed after it,
        PaymentStep mid after gloas [] ∧ ¬ PaymentOpen after gloas parent.slot ∧
        -- and the queue gains the withdrawal of the parent bid's payment, and nothing else.
        (mid.builderPendingWithdrawals gloas).data.toList =
          (pre.builderPendingWithdrawals gloas).data.toList ++
            [(bidPayment (parent.body.signedExecutionPayloadBid gloas).message
              parent.proposerIndex).withdrawal]) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  obtain ⟨parentRoot, extendsBid⟩ := proposal.extendsPayload_of_timely anchored start
    anchorSlot slots honest unknown (gloas := gloas) found succ verified times timely votes
    available tree viable through
  -- The state stored for the parent holds its bid, at the slot of its header.
  obtain ⟨post, held, -, -⟩ := reach.blockStatesFromParents found
  obtain ⟨-, -, bodyRoot, -, header⟩ := reach.blockState_header found held other
  obtain ⟨latest, located⟩ := stored_latestBid reach found other held gloas
  have headerSlot : post.latestBlockHeader.slot = parent.slot := by rw [header]
  -- The proposal is imported by the state transition of that state.
  obtain ⟨out, added⟩ := proposal.accepted
  obtain ⟨root, after, hashed, saved, ok⟩ :=
    onBlock_fresh_stateTransition (post := post) (by rw [parentRoot]; exact held)
      proposal.fresh added
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  have advance := run.advancedOk
  rw [proposal.inSlot] at advance
  -- The empty slots keep the bid and the header slot of the parent.
  have kept := processSlots_latestBlockHeader_slot advance
  have bidKept := congrFun (processSlots_latestBid advance).2 gloas
  have read := bidKept.trans latest
  have slot := kept.trans headerSlot
  -- The bid of the proposal builds on the parent bid, so the parent payload step applies it.
  have full := extendsBid.trans (congrArg ExecutionPayloadBid.blockHash read.symm)
  obtain ⟨mid, _, _, _, _, parentOk, -⟩ := processBlock_steps gloas processed
  obtain ⟨-, appliedOk⟩ := processParentExecutionPayload_applied full parentOk
  have hash := applyParentExecutionPayload_latestBlockHash appliedOk
  have bit := applyParentExecutionPayload_available appliedOk
  rw [read] at hash
  rw [slot] at bit
  refine ⟨post, run.advanced, mid, out, root, run.result, held, advance, read, slot, added,
    hashed, saved, processed, parentOk, hash, bit, ?_⟩
  intro hv hb window
  -- The debt invariant holds at the parent state, and after the empty slots.
  have grow := processBlock_buildersGrow gloas processed
  rw [processSlots_builders gloas advance] at grow
  have vals := Nat.le_trans (processSlots_registryGrows advance)
    (frame_processBlock processed).registryGrows
  have holds := (builderDebtCovered_of_stored reach positive two debt held (vals.trans hv)
    (grow.trans hb)).processSlots positive advance
  have atHeader : (run.advanced.latestExecutionPayloadBid gloas).slot =
      run.advanced.latestBlockHeader.slot := by rw [bidKept, kept, located]
  -- The block releases the open parent payment through the parent payload step.
  obtain ⟨paid, paidOk, release, rest, closed⟩ := processBlock_paymentRelease_of_full positive
    two holds (fun _ => atHeader) hv hb full (.inl (slot.symm ▸ window)) processed
  obtain rfl : paid = mid := Except.ok.inj (paidOk.symm.trans parentOk)
  -- That release queues the withdrawal of the latest bid, the bid of the parent.
  have queue := release.queue
  rw [List.map_singleton, openWithdrawal_eq_latestBidWithdrawal holds.parentFresh rfl,
    latestBidWithdrawal, read] at queue
  rw [slot] at release closed
  exact ⟨release, rest, closed, queue⟩

end EthLib.Consensus.Models.Network
