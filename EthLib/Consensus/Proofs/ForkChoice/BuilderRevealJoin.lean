module

public import EthLib.Consensus.Proofs.ForkChoice.BuilderReveal
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Joining timely builder reveal to next-slot votes and parent payment release

A timely EIP-7732 reveal aligns the next-slot honest attester vote and honest proposal transition.

The honest proposal applies the parent payload and queues the parent builder payment withdrawal.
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

section Helpers

/-- Above the anchor, the stored block state comes from processing the block at that root. -/
private theorem stored_blockState
    -- The store, block root and block.
    {s : Store preset fork} {r : Root} {parent : BeaconBlock preset fork}
    -- The store is reachable from the anchor.
    (reach : s.Reachable config anchorState anchorBlock)
    -- The block is stored at `r` and differs from the anchor block.
    (found : s.blocks[r]? = some parent) (other : parent ≠ anchorBlock)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The stored state at `r` records the block slot, header slot and winning bid.
    ∃ post, s.blockStates[r]? = some post ∧ post.slot = parent.slot ∧
      post.latestBlockHeader.slot = parent.slot ∧
      post.latestExecutionPayloadBid gloas =
        (parent.body.signedExecutionPayloadBid gloas).message ∧
      (post.latestExecutionPayloadBid gloas).slot = post.latestBlockHeader.slot := by
  obtain ⟨post, held, -, history⟩ := reach.blockStatesFromParents found
  obtain ⟨_, _, _, _, -, msg, -, ok⟩ := history other
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  rw [msg] at processed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
  exact ⟨_, held, (stateTransition_slot ok).2.trans (congrArg BeaconBlock.slot msg),
    congrArg BeaconBlockHeader.slot header, latestExecutionPayloadBid_processBlock gloas processed,
    latestExecutionPayloadBid_slot_processBlock gloas processed⟩

/-- Processing slots preserves the slot of `latestBlockHeader`. -/
private theorem processSlots_latestBlockHeader_slot {post pre : BeaconState preset fork}
    {slot : Slot} (ok : processSlots config checks post slot = .ok pre) :
    pre.latestBlockHeader.slot = post.latestBlockHeader.slot := by
  refine invariant_of_processSlots
    (fun t => t.latestBlockHeader.slot = post.latestBlockHeader.slot)
    (fun same step => ?_) rfl ok
  obtain ⟨_, cached, -, -, header, -⟩ := advanceSlot_cachedRoots step
  rw [header, (builderFrame_processSlot cached).headerSlot, same]

/-- Along a reachable store, `BuilderDebtCovered` flows from the anchor to any stored state. -/
private theorem debt_at_stored {s : Store preset fork} {r : Root} {gloas : .glamsterdam ≤ fork}
    (reach : s.Reachable config anchorState anchorBlock)
    (positive : preset.PaymentQuorumPositive)
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (debt : BuilderDebtCovered anchorState gloas)
    {post : BeaconState preset fork} (held : s.blockStates[r]? = some post) :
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
    {s next : Store preset fork} {signed : SignedBeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The parent post-state is stored at the parent root.
    (held : s.blockStates[signed.message.parentRoot]? = some post)
    -- The block root is not already in the store.
    (fresh : ∀ root, hashTreeRoot signed.message = .ok root → s.blocks.contains root = false)
    -- Importing the signed block succeeds with `next`.
    (added : s.onBlock config checks sources signed = .ok next) :
    -- The block hashes to `root`, whose stored state equals the state transition output.
    ∃ root after, hashTreeRoot signed.message = .ok root ∧
      next.blockStates[root]? = some after ∧
      stateTransition config checks sources.engine post signed true = .ok after := by
  have step := added
  unfold Store.onBlock at step
  obtain ⟨root, hashed, -⟩ := bind_ok_iff.mp step
  have hashed := mapError_ok_iff.mp hashed
  have new : ¬ s.blocks.contains root := Bool.eq_false_iff.mp (fresh root hashed)
  obtain ⟨-, -, input, after, read, ok, saved⟩ := Store.onBlock_new hashed new added
  obtain rfl : input = post := Option.some.inj (read.symm.trans held)
  exact ⟨root, after, hashed, saved, ok⟩

/-- When a block's bid extends the parent bid, `processParentExecutionPayload` applies it. -/
private theorem processParentExecutionPayload_applied
    -- The pre-state, post-parent-payload state and block body.
    {pre mid : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block bid builds on the parent bid's block hash.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (pre.latestExecutionPayloadBid gloas).blockHash)
    -- Processing the parent execution payload succeeds with `mid`.
    (ok : processParentExecutionPayload config checks pre gloas body = .ok mid) :
    -- The parent requests hash to the parent bid's commitment and apply cleanly to `mid`.
    hashTreeRoot (body.parentExecutionRequests gloas) =
        .ok (pre.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      applyParentExecutionPayload config checks pre gloas
        (body.parentExecutionRequests gloas) = .ok mid := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  rw [ite_eq_right (not_not.mpr full)] at ok
  obtain ⟨root, rooted, tail⟩ := bind_ok_iff.mp ok
  obtain ⟨_, equal, applied⟩ := bind_ok_iff.mp tail
  exact ⟨(ensure_ok_iff.mp equal) ▸ mapError_ok_iff.mp rooted, applied⟩

/-- A head above the full node of the previous slot is either that full node or a direct child. -/
private theorem vote_head_cases
    -- The store, parent root, next slot, parent and head blocks, head node and attestation fields.
    {s : Store preset fork} {r : Root} {next : Slot}
    {parent headBlock : BeaconBlock preset fork} {head : ForkChoiceNode}
    {data : AttestationData} {i : CommitteeIndex}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The parent block is stored at `r` and sits one slot before `next`.
    (found : s.blocks[r]? = some parent) (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The head descends from the full node of `r`.
    (full : s.isAncestor head { root := r, payloadStatus := .full } = .ok true)
    -- The head block is stored and sits at or before `next`.
    (known : s.blocks[head.root]? = some headBlock) (bound : headBlock.slot ≤ next)
    -- The attestation data index matches the fork-choice head.
    (index : attestationDataIndex fork next headBlock.slot i head.payloadStatus = .ok data.index) :
    -- Either the head is the full node with index 1, or a direct full-building child with 0.
    (head = { root := r, payloadStatus := .full } ∧ data.index = 1) ∨
      (headBlock.slot = next ∧ headBlock.parentRoot = r ∧ data.index = 0 ∧
        (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  obtain ⟨block, read, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = parent := Option.some.inj (read.symm.trans found)
  change s.getAncestor head block.slot = .ok _ at walk
  have sum := (Uint64.addChecked_ok_iff.mp succ).2
  rw [UInt64.toNat_one] at sum
  obtain ⟨start, held, cases⟩ := Store.getAncestor_ok_cases walk
  have same : start = headBlock := Option.some.inj (held.symm.trans known)
  subst start
  rw [UInt64.le_iff_toNat_le] at bound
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
    have le : prev.slot ≤ block.slot := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [Store.getAncestor_of_le prevHeld le] at reached
    have eq := Except.ok.inj reached
    have rootEq : headBlock.parentRoot = r := congrArg ForkChoiceNode.root eq
    have status := congrArg ForkChoiceNode.payloadStatus eq
    rw [rootEq] at prevHeld
    obtain rfl : prev = block := Option.some.inj (prevHeld.symm.trans found)
    rw [attestationDataIndex_of_glamsterdam_of_eq gloas atNext] at index
    exact .inr ⟨atNext, rootEq, (Except.ok.inj index).symm,
      (Store.parentPayloadStatus_eq_full_iff gloas).mp status⟩

end Helpers

/-- After a timely reveal, an honest next-slot vote targets the full node or a full child. -/
theorem VoteAt.head_full_of_timely {anchor : Store preset fork}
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
    (found : ((e.world n).state v).blocks[r]? = some parent)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The store has verified the payload of the parent block.
    (verified : ((e.world n).state v).isPayloadVerified gloas r = true)
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes for the parent block.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : (((e.world n).state v).payloadDataAvailabilityVote gloas)[r]? = some av)
    -- More than half of the PTC voted available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config = .ok h →
      ((e.world n).state v).isAncestor h { root := r } = .ok true) :
    -- There exists a fork-choice head `head` for the voter's store.
    ∃ head,
      -- The store selects `head`.
      ((e.world n).state v).getHead config = .ok head ∧
      -- The attestation votes for `head.root`.
      att.data.beaconBlockRoot = head.root ∧
      -- The head descends from the full node of the parent block.
      ((e.world n).state v).isAncestor head { root := r, payloadStatus := .full } = .ok true ∧
      -- Either the head is that full node with index 1, or a direct full-building child with 0.
      ((head = { root := r, payloadStatus := .full } ∧ att.data.index = 1) ∨
        ∃ child : BeaconBlock preset fork,
          ((e.world n).state v).blocks[head.root]? = some child ∧
          child.slot = next ∧ child.parentRoot = r ∧ att.data.index = 0 ∧
          (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  obtain ⟨atSlot, -, head, block, headOk, known, voted, bound⟩ :=
    vote.data_head anchored anchorSlot start honest deadline dueOk inside
  have current := getCurrentSlot_of_attestationDeadline vote.genesis vote.upToDate.1
    deadline dueOk inside
  have full := reach.isAncestor_full_getHead_of_timely anchorSlot unknown found succ current
    verified times timely votes available tree viable headOk (through head headOk)
  refine ⟨head, headOk, voted, full, ?_⟩
  obtain ⟨h, entry, _, _, read, held, -, -, made⟩ := vote.honestData
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  obtain rfl : entry = block := Option.some.inj (held.symm.trans known)
  obtain ⟨index, -, atState, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [← atState, atSlot] at index
  rcases vote_head_cases gloas found succ full known bound index with fullCase | childCase
  · exact .inl fullCase
  · exact .inr ⟨entry, known, childCase⟩

/-- After a timely reveal, an honest next-slot proposal applies the parent payload and pays it. -/
theorem ProposalAt.paymentRelease_of_timely {anchor : Store preset fork}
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
    (found : ((e.world n).state v).blocks[r]? = some parent)
    -- The parent block is distinct from the anchor block.
    (other : parent ≠ anchorBlock)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The store has verified the payload of the parent block.
    (verified : ((e.world n).state v).isPayloadVerified gloas r = true)
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes for the parent block.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : (((e.world n).state v).payloadDataAvailabilityVote gloas)[r]? = some av)
    -- More than half of the PTC voted available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config = .ok h →
      ((e.world n).state v).isAncestor h { root := r } = .ok true) :
    -- The winning bid of the parent block.
    let bid := (parent.body.signedExecutionPayloadBid gloas).message
    -- There exist the parent, pre-block, post-parent-payload, post-block states and new store.
    ∃ post pre mid after out root,
      -- The parent post-state is stored at `r` with matching slot and bid.
      ((e.world n).state v).blockStates[r]? = some post ∧
      post.slot = parent.slot ∧
      post.latestExecutionPayloadBid gloas = bid ∧
      post.latestBlockHeader.slot = parent.slot ∧
      -- Importing the proposed block succeeds and stores `after` at `root`.
      ((e.world n).state v).onBlock config checks sources signed = .ok out ∧
      hashTreeRoot signed.message = .ok root ∧
      out.blockStates[root]? = some after ∧
      -- The state transition advances `post` to `pre` at `next` and processes `signed.message`.
      stateTransition config checks sources.engine post signed true = .ok after ∧
      processSlots config checks post next = .ok pre ∧
      pre.slot = next ∧
      pre.latestExecutionPayloadBid gloas = bid ∧
      pre.latestBlockHeader.slot = parent.slot ∧
      processBlock config checks sources.engine pre signed.message = .ok after ∧
      -- Processing the parent execution payload checks its requests root and applies it to `mid`.
      hashTreeRoot (signed.message.body.parentExecutionRequests gloas) =
        .ok bid.executionRequestsRoot ∧
      processParentExecutionPayload config checks pre gloas signed.message.body = .ok mid ∧
      applyParentExecutionPayload config checks pre gloas
        (signed.message.body.parentExecutionRequests gloas) = .ok mid ∧
      mid.latestBlockHash gloas = bid.blockHash ∧
      (mid.executionPayloadAvailability gloas).bits[
        (parent.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true ∧
      -- Under quorum, debt coverage and registry bounds, the parent builder payment is queued.
      (preset.PaymentQuorumPositive → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
        BuilderDebtCovered anchorState gloas →
        after.validators.data.size ≤ 2 ^ 40 → (after.builders gloas).data.size ≤ 2 ^ 40 →
        PaymentInWindow pre gloas parent.slot ∨
          (slotPaymentPosition pre parent.slot = none ∧ 0 < bid.value) →
        PaymentRelease pre mid gloas [parent.slot] ∧ PaymentStep mid after gloas [] ∧
        ¬ PaymentOpen after gloas parent.slot ∧
        (mid.builderPendingWithdrawals gloas).data.toList =
          (pre.builderPendingWithdrawals gloas).data.toList ++
            [(bidPayment bid parent.proposerIndex).withdrawal]) := by
  intro bid
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  obtain ⟨parentRoot, extendsBid⟩ := proposal.extendsPayload_of_timely anchored start
    anchorSlot slots honest unknown (gloas := gloas) found succ verified times timely votes
    available tree viable through
  obtain ⟨post, held, atParent, header, latest, located⟩ :=
    stored_blockState reach found other gloas
  obtain ⟨out, added⟩ := proposal.accepted
  obtain ⟨root, after, hashed, saved, ok⟩ :=
    onBlock_fresh_stateTransition (post := post) (by rw [parentRoot]; exact held)
      proposal.fresh added
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  have advance := run.advancedOk
  rw [proposal.inSlot] at advance
  have kept := processSlots_latestBlockHeader_slot advance
  have bidKept := congrFun (processSlots_latestBid advance).2 gloas
  have read := bidKept.trans latest
  have slot := kept.trans header
  have full := extendsBid.trans (congrArg ExecutionPayloadBid.blockHash read.symm)
  obtain ⟨mid, _, _, _, _, parentOk, -⟩ := processBlock_steps gloas processed
  obtain ⟨requests, appliedOk⟩ := processParentExecutionPayload_applied full parentOk
  have hash := applyParentExecutionPayload_latestBlockHash appliedOk
  have bit := applyParentExecutionPayload_available appliedOk
  rw [read] at hash requests
  rw [slot] at bit
  refine ⟨post, run.advanced, mid, run.result, out, root,
    held, atParent, latest, header, added, hashed, saved, ok, advance,
    (processSlots_slot advance).2, read, slot, processed, requests, parentOk, appliedOk,
    hash, bit, ?_⟩
  intro positive two debt hv hb opened
  have grow := processBlock_buildersGrow gloas processed
  rw [processSlots_builders gloas advance] at grow
  have vals := Nat.le_trans (processSlots_registryGrows advance)
    (frame_processBlock processed).registryGrows
  have holds := (debt_at_stored reach positive two debt held (vals.trans hv)
    (grow.trans hb)).processSlots positive advance
  have atHeader : (run.advanced.latestExecutionPayloadBid gloas).slot =
      run.advanced.latestBlockHeader.slot := by rw [bidKept, kept, located]
  obtain ⟨paid, paidOk, release, rest, closed⟩ := processBlock_paymentRelease_of_full positive
    two holds (fun _ => atHeader) hv hb full (by
      rcases opened with window | ⟨gone, value⟩
      · exact .inl (slot.symm ▸ window)
      · exact .inr ⟨by rw [slot]; exact gone, paymentOpen_latestBlock atHeader
          (by rw [read]; exact value)⟩) processed
  obtain rfl : paid = mid := Except.ok.inj (paidOk.symm.trans parentOk)
  have queue := release.queue
  rw [List.map_singleton, openWithdrawal_eq_latestBidWithdrawal holds.parentFresh rfl,
    latestBidWithdrawal, read] at queue
  rw [slot] at release closed
  exact ⟨release, rest, closed, queue⟩

end EthLib.Consensus.Models.Network
