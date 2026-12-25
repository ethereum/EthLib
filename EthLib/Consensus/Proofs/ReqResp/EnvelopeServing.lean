module

public import EthLib.Consensus.Proofs.ReqResp.Serving
public import EthLib.Consensus.ReqResp.EnvelopeServing
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.ReqResp.ResponseReads
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# `Consensus.Proofs.ReqResp.EnvelopeServing`

A block fixes what a response check reads from its envelope: a slot, a root and two hashes.

An envelope that passes its check after the block has those values.

A node serves the payloads of its chain in the requested slots, up to the limits.

That answer is a valid response when two facts hold of the chain.

Its slots increase, and each bid builds on the payload of the block before it, or on what it does.

A node that serves by root answers with held envelopes at requested roots, and passes the check.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.EnvelopeServing

open EthLib.Consensus EthLib.Base

/-! ## The envelope of a block -/

/-- An envelope that passes its check after its block has the values that the block fixes.

The transition of the block must check its state root, so that the block root is the one checked.

So a response check reads the same from the envelope as from the block. -/
theorem _root_.EthLib.Consensus.ResponseEnvelope.ofBlock_eq_ok_of_verifyExecutionPayloadEnvelope
    {preset : Preset} {fork : Base.Fork} {config : Config}
    -- The signature checks and the execution engine of the block, then those of the envelope.
    {blockChecks checks : SignatureChecks} {blockEngine engine : ExecutionEngine preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {before after : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {envelope : SignedExecutionPayloadEnvelope preset fork}
    -- The transition of the block takes `before` to `after`, and checks the state root.
    (transition : stateTransition config blockChecks blockEngine before block true = .ok after)
    -- The envelope passes its check on the state after the block.
    (verified : verifyExecutionPayloadEnvelope config checks engine after gloas envelope = .ok ()) :
    -- The block fixes what a check reads from the envelope.
    ResponseEnvelope.ofBlock gloas block.message =
      .ok (ResponseEnvelope.ofSigned gloas envelope) := by
  have atSlot := (stateTransition_slot transition).2
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have processed := run.block.processedOk
  obtain ⟨-, ⟨stateRoot, rooted, named⟩, -, -, -, -, blockHash, -, slot, parentHash, -⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp verified
  -- The latest header with the root of the state is the header of the block.
  obtain ⟨_, bodyRooted, header⟩ := latestBlockHeader_processBlock processed
  rw [run.block.rootOk rfl, Except.ok.injEq] at rooted
  rw [header, ← rooted, BeaconBlock.hashTreeRoot_header bodyRooted] at named
  -- The state holds the bid of the block, and its latest block hash is the parent hash of the bid.
  have bid := latestExecutionPayloadBid_processBlock gloas processed
  rw [latestBlockHash_processBlock gloas processed, bid] at parentHash
  rw [bid] at blockHash
  exact ResponseEnvelope.ofBlock_eq_ok_iff.mpr ⟨_, named, by
    simp only [ResponseEnvelope.ofSigned, slot, atSlot, parentHash, blockHash]⟩

/-! ## The payloads of a chain -/

/-- The payloads of a chain are some of those of its blocks, in the same order. -/
theorem chainPayloads_sublist (headStatus : PayloadStatus) :
    ∀ committed : List ResponseEnvelope, (chainPayloads headStatus committed).Sublist committed
  | [] => .slnil
  | [head] => by
    rw [chainPayloads]
    split
    · exact .refl _
    · exact List.nil_sublist _
  | payload :: next :: rest => by
    have later := chainPayloads_sublist headStatus (next :: rest)
    rw [chainPayloads]
    split
    · exact later.cons_cons _
    · exact later.cons _

/-- The payloads of a chain are those that the next block builds on, and that of a full head. -/
theorem mem_chainPayloads_iff {headStatus : PayloadStatus} {payload : ResponseEnvelope} :
    ∀ {committed : List ResponseEnvelope},
      payload ∈ chainPayloads headStatus committed ↔
        -- The bid of the next block names the hash of the payload as its parent hash.
        (∃ next, [payload, next] <:+: committed ∧ next.parentHash = payload.blockHash) ∨
          -- Or the payload is that of the last block, the head, and the head is full.
          (committed.getLast? = some payload ∧ headStatus = .full)
  | [] => by simp [chainPayloads]
  | [head] => by
    have short (next : ResponseEnvelope) : ¬ [payload, next] <:+: [head] := fun part => by
      simpa using part.length_le
    rw [chainPayloads]
    split <;> simp_all [eq_comm]
  | first :: next :: rest => by
    -- The payload and the block after it are the first two elements, or both are later ones.
    have pairs : (∃ after, [payload, after] <:+: first :: next :: rest ∧
          after.parentHash = payload.blockHash) ↔
        (payload = first ∧ next.parentHash = payload.blockHash) ∨
          ∃ after, [payload, after] <:+: next :: rest ∧ after.parentHash = payload.blockHash := by
      simp [List.infix_cons_iff (l₂ := next :: rest), or_and_right, exists_or, and_assoc]
    rw [chainPayloads, pairs, List.getLast?_cons_cons, or_assoc, ← mem_chainPayloads_iff]
    split
    · rename_i onFirst
      rw [List.mem_cons]
      exact or_congr_left ⟨fun same => ⟨same, same ▸ onFirst⟩, And.left⟩
    · rename_i skipped
      exact (or_iff_right fun ⟨same, onFirst⟩ => skipped (same ▸ onFirst)).symm

/-- The payloads of a chain follow one another, and the oldest builds on what the chain builds on.

That oldest payload is at or after the slot of the first block, and has its parent hash. -/
private theorem isChain_chainPayloads_cons {headStatus : PayloadStatus} :
    -- Take a chain with a first block `first` and the blocks `rest` after it.
    ∀ {first : ResponseEnvelope} {rest : List ResponseEnvelope},
      -- The slots increase along the chain.
      (first :: rest).Pairwise (fun a b => a.slot < b.slot) →
      -- Each bid builds on the payload of the block before it, or on the one that block builds on.
      (first :: rest).IsChain
        (fun a b => b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash) →
      -- The payloads of the chain may follow one another in a response.
      isChain ResponseEnvelope.mayFollow (chainPayloads headStatus (first :: rest)) = true ∧
        -- The oldest one, if any, is not before `first`, and has its parent hash.
        ∀ payload ∈ (chainPayloads headStatus (first :: rest)).head?,
          first.slot ≤ payload.slot ∧ payload.parentHash = first.parentHash
  | first, [], _, _ => by
    rw [chainPayloads]
    split <;> simp
  | first, next :: rest, ascending, linked => by
    obtain ⟨higher, ascending⟩ := List.pairwise_cons.mp ascending
    have higher := higher next List.mem_cons_self
    obtain ⟨builds, linked⟩ := List.isChain_cons_cons.mp linked
    obtain ⟨chain, oldest⟩ :=
      isChain_chainPayloads_cons (headStatus := headStatus) ascending linked
    rw [chainPayloads]
    split
    · rename_i onFirst
      refine ⟨?_, by simp⟩
      cases found : chainPayloads headStatus (next :: rest) with
      | nil => exact isChain_singleton _
      | cons second others =>
        -- The next payload of the chain builds on what the next block builds on: the first payload.
        rw [found] at chain oldest
        obtain ⟨after, parent⟩ := oldest second rfl
        rw [isChain_cons_cons, Bool.and_eq_true]
        exact ⟨(Validity.envelopeMayFollow_iff _ _).mpr
          ⟨UInt64.lt_of_lt_of_le higher after, parent.trans onFirst⟩, chain⟩
    · rename_i skipped
      refine ⟨chain, fun payload mem => ?_⟩
      -- The chain skipped the first payload, so the next block builds on what the first one does.
      obtain ⟨after, parent⟩ := oldest payload mem
      exact ⟨UInt64.le_trans (UInt64.le_of_lt higher) after,
        parent.trans (builds.resolve_left skipped)⟩

/-! ## Serving payload envelopes by range -/

/-- A node answers ResourceUnavailable exactly when the range starts below its earliest slot. -/
theorem serveEnvelopesByRange_eq_resourceUnavailable_iff {config : Config} {fork : Base.Fork}
    {history : EnvelopeHistory} {request : ExecutionPayloadEnvelopesByRangeRequest} :
    serveEnvelopesByRange config fork history request = .resourceUnavailable ↔
      request.startSlot < history.earliestAvailableSlot := by
  unfold serveEnvelopesByRange
  split <;> simp_all

/-- Each envelope that a node serves is a payload of its chain, none that the chain skipped. -/
theorem mem_chainPayloads_of_serveEnvelopesByRange {config : Config} {fork : Base.Fork}
    {history : EnvelopeHistory} {request : ExecutionPayloadEnvelopesByRangeRequest}
    {envelopes : List ResponseEnvelope}
    (served : serveEnvelopesByRange config fork history request = .envelopes envelopes)
    {envelope : ResponseEnvelope} (mem : envelope ∈ envelopes) :
    envelope ∈ chainPayloads history.headStatus history.committed := by
  unfold serveEnvelopesByRange at served
  split at served
  · cases served
  simp only [EnvelopesByRangeAnswer.envelopes.injEq] at served
  subst served
  exact Serving.itemsInRange_sublist.subset mem

/-- A node serves the payloads of its chain in the requested slots, in order, up to the limits.

A payload of the range is left out only when the chain skipped it, or when a limit cuts the answer.

So it serves at least the first payload of the range, when both limits are positive. -/
theorem serveEnvelopesByRange_eq_filter {config : Config} {fork : Base.Fork}
    {history : EnvelopeHistory} {request : ExecutionPayloadEnvelopesByRangeRequest}
    -- The slots increase along the blocks of the chain.
    (ascending : history.committed.Pairwise fun a b => a.slot < b.slot)
    -- The request starts at or after the earliest available slot.
    (notBelow : history.earliestAvailableSlot ≤ request.startSlot) :
    -- The node answers with envelopes, not with ResourceUnavailable.
    serveEnvelopesByRange config fork history request =
      -- The payloads that are part of the chain, by the status of its head.
      .envelopes (((chainPayloads history.headStatus history.committed).filter fun payload =>
        -- Those in the requested slots.
        decide (InCountRange request.startSlot request.count payload.slot)).take
          -- At most the request limit of blocks at the fork, and at most that of payloads.
          (min (config.maxRequestBlocks fork).toNat config.MAX_REQUEST_PAYLOADS.toNat)) := by
  have below : ¬ request.startSlot < history.earliestAvailableSlot := UInt64.not_lt.mpr notBelow
  simp only [serveEnvelopesByRange, below, ↓reduceIte,
    Serving.itemsInRange_eq_filter_take_limit
      (ascending.sublist (chainPayloads_sublist history.headStatus history.committed))]

/-- **The envelopes that a node serves to a request by range are a valid response.**

The slots of its chain must increase, and its bids must link, as the two hypotheses say. -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_of_serveEnvelopesByRange {config : Config}
    {fork : Base.Fork} {history : EnvelopeHistory}
    {request : ExecutionPayloadEnvelopesByRangeRequest} {envelopes : List ResponseEnvelope}
    -- The slots increase along the blocks of the chain.
    (ascending : history.committed.Pairwise fun a b => a.slot < b.slot)
    -- Each bid builds on the payload of the block before it, or on the one that block builds on.
    (linked : history.committed.IsChain fun a b =>
      b.parentHash = a.blockHash ∨ b.parentHash = a.parentHash)
    -- At the fork, the node serves these envelopes for the request.
    (served : serveEnvelopesByRange config fork history request = .envelopes envelopes) :
    -- They are a valid response to the request at that fork.
    isValidExecutionPayloadEnvelopesByRangeResponse config fork request envelopes = true := by
  unfold serveEnvelopesByRange at served
  split at served
  · cases served
  simp only [EnvelopesByRangeAnswer.envelopes.injEq] at served
  subst served
  have chain : isChain ResponseEnvelope.mayFollow
      (chainPayloads history.headStatus history.committed) = true := by
    cases found : history.committed with
    | nil => rfl
    | cons first rest =>
      rw [found] at ascending linked
      exact (isChain_chainPayloads_cons ascending linked).1
  have short := Serving.length_itemsInRange_le (slotOf := ResponseEnvelope.slot)
    (startSlot := request.startSlot) (count := request.count)
    (limit := min (config.maxRequestBlocks fork).toNat config.MAX_REQUEST_PAYLOADS.toNat)
    (items := chainPayloads history.headStatus history.committed)
  simp only [isValidExecutionPayloadEnvelopesByRangeResponse, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩,
    fun _ mem => Serving.inCountRange_of_mem_itemsInRange mem⟩, Serving.isChain_itemsInRange chain⟩

/-! ## Serving payload envelopes by root -/

/-- Each envelope served by root is held by the node and has a requested beacon block root. -/
theorem mem_held_and_requested_of_mem_serveEnvelopesByRoot {config : Config}
    {held : List ResponseEnvelope} {request : ExecutionPayloadEnvelopesByRootRequest config}
    {envelope : ResponseEnvelope} (served : envelope ∈ serveEnvelopesByRoot held request) :
    envelope ∈ held ∧ envelope.beaconBlockRoot ∈ request.data := by
  obtain ⟨root, requested, found⟩ := List.mem_filterMap.mp served
  have sameRoot : envelope.beaconBlockRoot = root := by simpa using List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found, sameRoot.symm ▸ Array.mem_toList_iff.mp requested⟩

/-- The response by root has at most as many envelopes as requested roots, all for those roots. -/
theorem isValidExecutionPayloadEnvelopesByRootResponse_serveEnvelopesByRoot {config : Config}
    (held : List ResponseEnvelope) (request : ExecutionPayloadEnvelopesByRootRequest config) :
    isValidExecutionPayloadEnvelopesByRootResponse request
      (serveEnvelopesByRoot held request) = true := by
  refine (Validity.isValidExecutionPayloadEnvelopesByRootResponse_iff _ _).mpr ⟨?_, ?_⟩
  · exact List.length_filterMap_le _ _
  · exact fun _ served => (mem_held_and_requested_of_mem_serveEnvelopesByRoot served).2

/-- A root occurs in the answer exactly when it was requested and the node holds its envelope. -/
theorem exists_mem_serveEnvelopesByRoot_iff {config : Config} {root : Root}
    {held : List ResponseEnvelope} {request : ExecutionPayloadEnvelopesByRootRequest config} :
    (∃ envelope ∈ serveEnvelopesByRoot held request, envelope.beaconBlockRoot = root) ↔
      root ∈ request.data ∧ ∃ envelope ∈ held, envelope.beaconBlockRoot = root := by
  constructor
  · rintro ⟨envelope, served, rfl⟩
    obtain ⟨heldMem, requested⟩ := mem_held_and_requested_of_mem_serveEnvelopesByRoot served
    exact ⟨requested, envelope, heldMem, rfl⟩
  · rintro ⟨requested, envelope, heldMem, sameRoot⟩
    have available : (held.find? fun item => item.beaconBlockRoot == root).isSome :=
      List.find?_isSome.mpr ⟨envelope, heldMem, beq_iff_eq.mpr sameRoot⟩
    obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp available
    have firstMatches : first.beaconBlockRoot = root := by simpa using List.find?_some found
    exact ⟨first, List.mem_filterMap.mpr ⟨root, Array.mem_toList_iff.mpr requested, found⟩,
      firstMatches⟩

end EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
