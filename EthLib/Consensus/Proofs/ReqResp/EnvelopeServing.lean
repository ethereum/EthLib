module

public import EthLib.Consensus.Proofs.ReqResp.Serving
public import EthLib.Consensus.ReqResp.EnvelopeServing
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.ReqResp.ResponseReads
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.ReqResp.Validity
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# `Consensus.Proofs.ReqResp.EnvelopeServing`

A block fixes what a response check reads from its envelope: a slot, a root and two hashes.

An envelope that passes its check after the block has those values.

A node serves the payloads of its chain in the requested slots, up to the limits.

That answer is a valid response when two facts hold of the chain.

Its slots increase, and each bid builds on the payload of the block before it, or on what it does.

By root, a node answers with held envelopes at requested roots, which passes the check by root.

A backfilled envelope that passes its check is a payload of a chain with its block, then the next.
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

/-- In slot order, the number of earlier entries gives the position of a payload. -/
private theorem mem_take_iff_of_slots {xs : List ResponseEnvelope} {payload : ResponseEnvelope}
    (ordered : xs.Pairwise fun a b => a.slot < b.slot) (mem : payload ∈ xs) (limit : Nat) :
    payload ∈ xs.take limit ↔
      (xs.filter fun p => decide (p.slot < payload.slot)).length < limit := by
  induction xs generalizing limit with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp ordered
    cases limit with
    | zero => simp
    | succ limit =>
      rcases List.mem_cons.mp mem with same | later
      · subst first
        have none : (rest.filter fun p => decide (p.slot < payload.slot)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p member
          exact fun h => (UInt64.not_lt.mpr (UInt64.le_of_lt (before p member)))
            (of_decide_eq_true h)
        simp [none]
      · have earlier := before payload later
        have different : payload ≠ first := by
          intro same
          subst first
          exact (UInt64.lt_irrefl _) earlier
        simp [different, earlier, ih sorted later limit]

/-- A node serves a chain payload in range exactly when earlier ones leave room under the limits. -/
theorem mem_serveEnvelopesByRange_iff {config : Config} {fork : Base.Fork}
    {history : EnvelopeHistory} {request : ExecutionPayloadEnvelopesByRangeRequest}
    {answer : List ResponseEnvelope} {payload : ResponseEnvelope}
    -- The slots increase along the blocks of the chain.
    (ascending : history.committed.Pairwise fun a b => a.slot < b.slot)
    -- At the fork, the node serves these envelopes for the request.
    (served : serveEnvelopesByRange config fork history request = .envelopes answer) :
    -- The payloads of the chain in the requested slots.
    let requested := (chainPayloads history.headStatus history.committed).filter fun p =>
      decide (InCountRange request.startSlot request.count p.slot)
    -- A node may send fewer; this answer sends as many as both limits allow.
    payload ∈ answer ↔
      -- The chain keeps the payload: the next block builds on it, or it is that of a full head.
      payload ∈ chainPayloads history.headStatus history.committed ∧
      -- Its slot is in the requested range.
      InCountRange request.startSlot request.count payload.slot ∧
      -- The payloads of the range before it leave room under both limits.
      (requested.filter fun p => decide (p.slot < payload.slot)).length <
        min (config.maxRequestBlocks fork).toNat config.MAX_REQUEST_PAYLOADS.toNat := by
  intro requested
  have available : history.earliestAvailableSlot ≤ request.startSlot := by
    apply UInt64.not_lt.mp
    intro below
    rw [serveEnvelopesByRange_eq_resourceUnavailable_iff.mpr below] at served
    contradiction
  rw [serveEnvelopesByRange_eq_filter ascending available,
    EnvelopesByRangeAnswer.envelopes.injEq] at served
  subst answer
  have sorted : requested.Pairwise fun a b => a.slot < b.slot :=
    (ascending.sublist (chainPayloads_sublist history.headStatus history.committed)).filter _
  by_cases mem : payload ∈ requested
  · obtain ⟨part, inside⟩ := List.mem_filter.mp mem
    exact (mem_take_iff_of_slots sorted mem _).trans
      ⟨fun room => ⟨part, of_decide_eq_true inside, room⟩, fun held => held.2.2⟩
  · refine iff_of_false (fun taken => mem (List.mem_of_mem_take taken)) ?_
    exact fun ⟨part, inside, _⟩ => mem (List.mem_filter.mpr ⟨part, decide_eq_true inside⟩)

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

/-- The answer by root passes the response check: at most one envelope per requested root. -/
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

/-! ## Envelopes below the weak subjectivity checkpoint -/

open EthLib.Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {gloas : .glamsterdam ≤ fork}
  {config : Config} {checks : SignatureChecks} {state : BeaconState preset fork}
  {engine : ExecutionEngine preset fork} {block nextBlock : BeaconBlock preset fork}
  {envelope : ExecutionPayloadEnvelope preset fork}
  {signed : SignedExecutionPayloadEnvelope preset fork}

/-- A backfilled envelope passes exactly when the next bid, the block and the engine agree. -/
theorem verifyBackfilledExecutionPayloadEnvelope_ok_iff :
    -- The check passes.
    verifyBackfilledExecutionPayloadEnvelope engine gloas block nextBlock envelope = .ok () ↔
      let payload := envelope.payload
      let bid := (block.body.signedExecutionPayloadBid gloas).message
      -- The next bid builds on this payload.
      (nextBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        payload.blockHash ∧
      -- The envelope names the builder, gas limit and slot of the block and its bid.
      envelope.builderIndex = bid.builderIndex ∧ payload.gasLimit = bid.gasLimit ∧
      payload.slotNumber gloas = block.slot ∧
      -- It names the block by its root, and the parent of the block.
      hashTreeRoot block = .ok envelope.beaconBlockRoot ∧
      envelope.parentBeaconBlockRoot = block.parentRoot ∧
      -- It carries the RANDAO mix and both execution hashes of the bid.
      payload.prevRandao = bid.prevRandao ∧ payload.blockHash = bid.blockHash ∧
      payload.parentHash = bid.parentBlockHash ∧
      -- The bid commits to the root of its requests.
      hashTreeRoot envelope.executionRequests = .ok bid.executionRequestsRoot ∧
      -- The engine accepts the block hash with the parent beacon root and the encoded requests.
      ∃ requests, getExecutionRequestsList envelope.executionRequests = .ok requests ∧
        engine.isValidBlockHash payload (fun _ => envelope.parentBeaconBlockRoot)
          (fun _ => requests) = true := by
  simp only [verifyBackfilledExecutionPayloadEnvelope, bind_ok_iff, exists_const, ensure_ok_iff,
    mapError_ok_iff]
  constructor
  · rintro ⟨link, _, rooted, builder, gas, slot, rfl, parent, randao, hash, parentHash, _,
      requestsRooted, rfl, requests, encoded, valid⟩
    exact ⟨link, builder, gas, slot, rooted, parent, randao, hash, parentHash, requestsRooted,
      requests, encoded, valid⟩
  · rintro ⟨link, builder, gas, slot, rooted, parent, randao, hash, parentHash, requestsRooted,
      requests, encoded, valid⟩
    exact ⟨link, _, rooted, builder, gas, slot, rfl, parent, randao, hash, parentHash, _,
      requestsRooted, rfl, requests, encoded, valid⟩

/-- Backfill rejects a payload that the next block skips. -/
theorem verifyBackfilledExecutionPayloadEnvelope_of_skipped
    (skipped : (nextBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      envelope.payload.blockHash) :
    verifyBackfilledExecutionPayloadEnvelope engine gloas block nextBlock envelope =
      .error .skippedPayload := by
  simp only [verifyBackfilledExecutionPayloadEnvelope, ensure, ite_eq_right skipped, error_bind]

/-- A backfilled envelope gives the slot, the root and the two hashes that its block fixes. -/
theorem ofBlock_eq_ok_ofSigned_of_verifyBackfilledExecutionPayloadEnvelope
    (accepted :
      verifyBackfilledExecutionPayloadEnvelope engine gloas block nextBlock signed.message =
        .ok ()) :
    ResponseEnvelope.ofBlock gloas block = .ok (ResponseEnvelope.ofSigned gloas signed) := by
  obtain ⟨-, -, -, slot, rooted, -, -, hash, parentHash, -⟩ :=
    verifyBackfilledExecutionPayloadEnvelope_ok_iff.mp accepted
  rw [ResponseEnvelope.ofBlock_eq_ok_iff, ResponseEnvelope.ofSigned_eq]
  exact ⟨_, rooted, by rw [slot, hash, parentHash]⟩

/-- A backfilled payload belongs to any chain that holds its block followed by the next block. -/
theorem mem_chainPayloads_of_verifyBackfilledExecutionPayloadEnvelope
    {committed : List ResponseEnvelope} {next : ResponseEnvelope} {headStatus : PayloadStatus}
    -- Backfill accepts the envelope.
    (accepted :
      verifyBackfilledExecutionPayloadEnvelope engine gloas block nextBlock signed.message =
        .ok ())
    -- The next block fixes the entry after that of the envelope.
    (second : ResponseEnvelope.ofBlock gloas nextBlock = .ok next)
    -- The entry of the envelope, which its block fixes, comes right before that entry.
    (adjacent : [ResponseEnvelope.ofSigned gloas signed, next] <:+: committed) :
    -- The payload belongs to the chain for any status of its head.
    ResponseEnvelope.ofSigned gloas signed ∈ chainPayloads headStatus committed := by
  obtain ⟨link, -⟩ := verifyBackfilledExecutionPayloadEnvelope_ok_iff.mp accepted
  obtain ⟨_, _, rfl⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp second
  exact mem_chainPayloads_iff.mpr (.inl ⟨_, adjacent, link⟩)

/-- A backfilled signature must verify for a self-build or an identifiable original builder. -/
theorem verifyBackfilledExecutionPayloadEnvelopeSignature_ok_iff :
    -- A missing proposer is an error, but a missing builder leaves no key to check.
    verifyBackfilledExecutionPayloadEnvelopeSignature config checks state gloas block signed =
      .ok () ↔
      -- Look up the signer at the index in the envelope for the epoch of the block.
      let epoch := computeEpochAtSlot preset block.slot
      let index := signed.message.builderIndex
      -- The signature covers the whole message in the builder domain at the block epoch.
      let verifies := fun key => ∃ domain root,
        computeDomain config DOMAIN_BEACON_BUILDER (config.computeForkVersion epoch)
          state.genesisValidatorsRoot = .ok domain ∧
        computeSigningRoot signed.message domain = .ok root ∧
        checks.verify key (bytesOfVector root) signed.signature = true
      -- A self-build requires the proposer of this block.
      if index = BUILDER_INDEX_SELF_BUILD then
        ∃ proposer, getValidator state block.proposerIndex = .ok proposer ∧ verifies proposer.pubkey
      -- Check a builder key only if its deposit predates the block epoch.
      else ∀ builder, (state.builders gloas).data[index.toNat]? = some builder →
        builder.depositEpoch < epoch → verifies builder.pubkey := by
  unfold verifyBackfilledExecutionPayloadEnvelopeSignature
  dsimp only
  split
  · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, ensure_ok_iff, exists_and_left]
  · cases found : (state.builders gloas).data[signed.message.builderIndex.toNat]? with
    | none => simp [pure, Except.pure]
    | some builder =>
      by_cases early : builder.depositEpoch < computeEpochAtSlot preset block.slot
      · simp [early, bind_ok_iff, liftSsz_ok, ensure_ok_iff, exists_and_left]
      · simp [early, pure, Except.pure]


/-! ## Range responses across a Gloas chain -/

/-- Slot and upgrade steps from Gloas preserve `latestBlockHash` and the latest bid's block hash. -/
private def ChainHashesKept (s t : ForkedBeaconState preset) : Prop :=
  ∀ g : .glamsterdam ≤ s.fork, ∃ g' : .glamsterdam ≤ t.fork,
    t.state.latestBlockHash g' = s.state.latestBlockHash g ∧
    (t.state.latestExecutionPayloadBid g').blockHash =
      (s.state.latestExecutionPayloadBid g).blockHash

/-- Reflexivity of `ChainHashesKept`. -/
private theorem ChainHashesKept.refl (s : ForkedBeaconState preset) : ChainHashesKept s s :=
  fun g => ⟨g, rfl, rfl⟩

/-- Transitivity of `ChainHashesKept`. -/
private theorem ChainHashesKept.trans {s m t : ForkedBeaconState preset}
    (a : ChainHashesKept s m) (b : ChainHashesKept m t) : ChainHashesKept s t := by
  intro g
  obtain ⟨g1, h1, h2⟩ := a g
  obtain ⟨g2, h3, h4⟩ := b g1
  exact ⟨g2, h3.trans h1, h4.trans h2⟩

/-- A fork upgrade from Gloas preserves `latestBlockHash` and the latest bid's block hash. -/
private theorem chainHashesKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : upgradeNext config checks pre = .ok post) : ChainHashesKept pre post.val := by
  obtain ⟨fork, s⟩ := pre
  intro g
  cases fork <;> first
    | (dsimp only at g; exact absurd g (by decide))
    | cases h

/-- Advancing one slot across forks preserves `latestBlockHash` and the latest bid's block hash. -/
private theorem chainHashesKept_advanceSlotAcross {s t : ForkedBeaconState preset}
    (h : advanceSlotAcross config checks s = .ok t) : ChainHashesKept s t := by
  obtain ⟨m, hm, hu⟩ := bind_ok_iff.mp h
  have one : ChainHashesKept s ⟨s.fork, m⟩ := by
    intro g
    obtain ⟨c, hc, -, -, -, hh, hb, -⟩ := advanceSlot_cachedRoots hm
    obtain ⟨_, rfl⟩ := processSlot_ok hc
    exact ⟨g, congrFun hh g, by rw [congrFun hb g]⟩
  exact processUpgrades_induction (property := fun x => ChainHashesKept s x)
    (fun held step => held.trans (chainHashesKept_upgradeNext step)) one hu

/-- One block step raises the slot and moves `latestBlockHash` iff the next bid builds on it. -/
private theorem block_step_hashes {f f' : Fork} {s : BeaconState preset f}
    {t : BeaconState preset f'}
    -- Both states are at Gloas or later.
    (g : .glamsterdam ≤ f) (g' : .glamsterdam ≤ f')
    -- The execution engine and signed block of the step.
    {engine : ExecutionEngine preset f'} {b : SignedBeaconBlock preset f'}
    -- The transition across forks applies `b` to `s` and produces `t`.
    (h : stateTransitionAcross config checks engine ⟨f, s⟩ b true = .ok t) :
    -- The slot rises, and `latestBlockHash` advances iff `b`'s bid builds on `s`'s bid.
    s.slot < t.slot ∧
    ((b.message.body.signedExecutionPayloadBid g').message.parentBlockHash =
        (s.latestExecutionPayloadBid g).blockHash →
      t.latestBlockHash g' = (s.latestExecutionPayloadBid g).blockHash) ∧
    ((b.message.body.signedExecutionPayloadBid g').message.parentBlockHash ≠
        (s.latestExecutionPayloadBid g).blockHash →
      t.latestBlockHash g' = s.latestBlockHash g) := by
  obtain ⟨m, hm, ha⟩ := stateTransitionAcross_ok h
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ha
  obtain ⟨slt, hadv⟩ := processSlotsAcross_ok_iff.mp hm
  have hslot : s.slot < m.slot := by
    have stepSlot : ∀ {a b : ForkedBeaconState preset},
        advanceSlotAcross config checks a = .ok b → a.state.slot < b.state.slot := by
      intro a b hstep
      obtain ⟨mid, hmid, hup⟩ := bind_ok_iff.mp hstep
      rw [processUpgrades_slot hup]
      exact UInt64.lt_iff_toNat_lt.mpr (by rw [advanceSlot_slot hmid]; omega)
    have hpos : 0 < b.message.slot.toNat - s.slot.toNat := by
      dsimp only at slt
      have := UInt64.lt_iff_toNat_lt.mp slt
      omega
    generalize b.message.slot.toNat - s.slot.toNat = k at hadv hpos
    cases k with
    | zero => omega
    | succ k =>
      simp only [advanceSlotsAcross, bind_ok_iff] at hadv
      obtain ⟨first, hfirst, hrest⟩ := hadv
      have h1 := stepSlot hfirst
      have h2 := relation_of_advanceSlotsAcross
        (fun a b : ForkedBeaconState preset => a.state.slot ≤ b.state.slot)
        (fun _ => UInt64.le_refl _) (fun a b => UInt64.le_trans a b)
        (fun h => UInt64.le_of_lt (stepSlot h)) hrest
      exact UInt64.lt_of_lt_of_le h1 h2
  have hk := relation_of_advanceSlotsAcross ChainHashesKept ChainHashesKept.refl
    ChainHashesKept.trans chainHashesKept_advanceSlotAcross hadv
  obtain ⟨_, hash, bid⟩ := hk g
  have post := latestBlockHash_processBlock g' run.processedOk
  have last := latestExecutionPayloadBid_processBlock g' run.processedOk
  refine ⟨?_, fun full => ?_, fun empty => ?_⟩
  · change s.slot < run.processed.slot
    rw [(frame_processBlock run.processedOk).slot]
    exact hslot
  · change run.processed.latestBlockHash g' = _
    rw [post, last, full]
  · change run.processed.latestBlockHash g' = _
    rw [post, last, ← hash]
    exact (latestBlockHash_of_parentEmpty_processBlock g' run.processedOk
      (fun e => empty (e.trans bid))).symm

/-- No element of a strictly increasing list lies strictly between two adjacent entries. -/
private theorem not_mem_between_adjacent {l : List Nat} (inc : l.Pairwise (· < ·)) {k j : Nat}
    (h : k + 1 < l.length) (hj : j ∈ l) (lo : l[k] < j) (hi : j < l[k + 1]) : False := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
  have mono := List.pairwise_iff_getElem.mp inc
  rcases Nat.lt_trichotomy m k with c | c | c
  · exact absurd (mono m k hm (by omega) c) (by omega)
  · subst c
    omega
  · rcases Nat.lt_or_ge (k + 1) m with d | d
    · exact absurd (mono (k + 1) m h hm d) (by omega)
    · obtain rfl : m = k + 1 := by omega
      omega

/-- A pointer stepping to `B i` at kept indices links `a` to `b` iff no kept index sits between. -/
private theorem pointer_walk {α : Type} {n : Nat} {P B : Nat → α} {kept : Nat → Prop}
    (yes : ∀ i < n, kept i → P (i + 1) = B i) (no : ∀ i < n, ¬ kept i → P (i + 1) = P i) :
    (∀ a b, a < b → b ≤ n → kept a → (∀ j, a < j → j < b → ¬ kept j) → P b = B a) ∧
    (∀ a, P 0 ≠ B a → (∀ j < n, kept j → B j = B a → j = a) → ∀ b ≤ n, P b = B a →
      kept a ∧ ∀ j, a < j → j < b → ¬ kept j) := by
  constructor
  · intro a b
    induction b with
    | zero =>
      intro h
      omega
    | succ b ih =>
      intro lt le ka gap
      rcases Nat.lt_or_ge a b with c | c
      · rw [no b (by omega) (gap b c (by omega))]
        exact ih c (by omega) ka fun j h1 h2 => gap j h1 (by omega)
      · obtain rfl : a = b := by omega
        exact yes a (by omega) ka
  · intro a start distinct b
    induction b with
    | zero =>
      intro _ h
      exact absurd h start
    | succ b ih =>
      intro le h
      by_cases kb : kept b
      · rw [yes b (by omega) kb] at h
        obtain rfl := distinct b (by omega) kb h
        exact ⟨kb, fun j h1 h2 => by omega⟩
      · rw [no b (by omega) kb] at h
        obtain ⟨ka, gap⟩ := ih (by omega) h
        refine ⟨ka, fun j h1 h2 => ?_⟩
        rcases Nat.lt_or_ge j b with c | c
        · exact gap j h1 c
        · obtain rfl : j = b := by omega
          exact kb

/-- Range response validity over an abstract pointer walk. -/
private theorem range_response_core {config : Config} {fork : Fork}
    {request : ExecutionPayloadEnvelopesByRangeRequest} {n : Nat}
    {r : Nat → ResponseEnvelope} {P B : Nat → Hash32} {S : Nat → Slot} {ok kept : Nat → Prop}
    [DecidablePred kept]
    -- The pointer moves to `B i` at kept indices and stays put otherwise.
    (yes : ∀ i < n, kept i → P (i + 1) = B i) (no : ∀ i < n, ¬ kept i → P (i + 1) = P i)
    -- Slots strictly increase along the walk.
    (up : ∀ i < n, S i < S (i + 1))
    -- Every valid envelope reads its slot, parent hash and block hash from the walk.
    (read : ∀ i, ok i → (r i).slot = S i ∧ (r i).parentHash = P i ∧ (r i).blockHash = B i) :
    -- Honest filtered answers pass, and increasing selections pass iff they skip no kept payload.
    (∀ last : Bool, (∀ i, kept i ∨ (last = true ∧ i = n) → ok i) →
      isValidExecutionPayloadEnvelopesByRangeResponse config fork request
        ((((List.range (n + 1)).filter fun i => (kept i ∨ (last = true ∧ i = n)) ∧
            InCountRange request.startSlot request.count (S i)).take
          (min request.count.toNat (min (config.maxRequestBlocks fork).toNat
            config.MAX_REQUEST_PAYLOADS.toNat))).map r) = true) ∧
    (∀ served : List Nat, served.Pairwise (· < ·) → (∀ i ∈ served, i ≤ n ∧ ok i) →
      (∀ i ∈ served, P 0 ≠ B i ∧ ∀ j, kept j → B j = B i → j = i) →
      (isValidExecutionPayloadEnvelopesByRangeResponse config fork request (served.map r) = true ↔
        served.length ≤ min request.count.toNat (min (config.maxRequestBlocks fork).toNat
            config.MAX_REQUEST_PAYLOADS.toNat) ∧
        (∀ i ∈ served, InCountRange request.startSlot request.count (S i)) ∧
        ∀ k (h : k + 1 < served.length), kept served[k] ∧
          ∀ j, served[k] < j → j < served[k + 1] → ¬ kept j)) := by
  have walk := pointer_walk yes no
  have slots : ∀ a b, a < b → b ≤ n → S a < S b := by
    intro a b
    induction b with
    | zero =>
      intro h
      omega
    | succ b ih =>
      intro lt le
      rcases Nat.lt_or_ge a b with c | c
      · exact UInt64.lt_trans (ih c (by omega)) (up b (by omega))
      · obtain rfl : a = b := by omega
        exact up a (by omega)
  have valid : ∀ served : List Nat, served.Pairwise (· < ·) →
      (∀ i ∈ served, i ≤ n ∧ ok i) →
      (isValidExecutionPayloadEnvelopesByRangeResponse config fork request (served.map r) = true ↔
        served.length ≤ min request.count.toNat (min (config.maxRequestBlocks fork).toNat
            config.MAX_REQUEST_PAYLOADS.toNat) ∧
        (∀ i ∈ served, InCountRange request.startSlot request.count (S i)) ∧
        ∀ k (h : k + 1 < served.length), P served[k + 1] = B served[k]) := by
    intro served inc good
    rw [Validity.isValidExecutionPayloadEnvelopesByRangeResponse_iff]
    simp only [List.length_map, List.getElem_map]
    have range : (∀ x ∈ served.map r, request.startSlot.toNat ≤ x.slot.toNat ∧
          x.slot.toNat < request.startSlot.toNat + request.count.toNat) ↔
        ∀ i ∈ served, InCountRange request.startSlot request.count (S i) := by
      constructor
      · intro h i hi
        have := h _ (List.mem_map_of_mem (f := r) hi)
        rwa [(read i (good i hi).2).1] at this
      · intro h x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        rw [(read i (good i hi).2).1]
        exact h i hi
    have chainEq : (∀ k (h : k + 1 < served.length),
          (r served[k]).slot < (r served[k + 1]).slot ∧
            (r served[k + 1]).parentHash = (r served[k]).blockHash) ↔
        ∀ k (h : k + 1 < served.length), P served[k + 1] = B served[k] := by
      refine forall_congr' fun k => forall_congr' fun h => ?_
      have h1 := good served[k] (List.getElem_mem _)
      have h2 := good served[k + 1] (List.getElem_mem _)
      have r1 := read _ h1.2
      have r2 := read _ h2.2
      rw [r1.1, r2.1, r2.2.1, r1.2.2]
      exact and_iff_right
        (slots _ _ (List.pairwise_iff_getElem.mp inc k (k + 1) _ h (Nat.lt_succ_self k)) h2.1)
    rw [range, chainEq]
    constructor
    · rintro ⟨a, b, c, d, e⟩
      exact ⟨by omega, d, e⟩
    · rintro ⟨a, d, e⟩
      exact ⟨by omega, by omega, by omega, d, e⟩
  constructor
  · intro last good
    have mem : ∀ {i m},
        i ∈ (((List.range (n + 1)).filter fun i => (kept i ∨ (last = true ∧ i = n)) ∧
            InCountRange request.startSlot request.count (S i)).take m) →
        i ≤ n ∧ (kept i ∨ (last = true ∧ i = n)) ∧
          InCountRange request.startSlot request.count (S i) := by
      intro i m h
      have h := List.mem_filter.mp (List.mem_of_mem_take h)
      exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp h.1), of_decide_eq_true h.2⟩
    have inc : ((List.range (n + 1)).filter fun i => (kept i ∨ (last = true ∧ i = n)) ∧
            InCountRange request.startSlot request.count (S i)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    rw [valid _ (inc.sublist (List.take_sublist _ _)) fun i h => ⟨(mem h).1, good i (mem h).2.1⟩]
    refine ⟨by rw [List.length_take]; omega, fun i h => (mem h).2.2, ?_⟩
    intro k h
    have ha := mem (List.getElem_mem (Nat.lt_of_succ_lt h))
    have hb := mem (List.getElem_mem h)
    have lt := List.pairwise_iff_getElem.mp (inc.sublist (List.take_sublist _ _)) k (k + 1)
      (Nat.lt_of_succ_lt h) h (Nat.lt_succ_self k)
    refine walk.1 _ _ lt hb.1 (ha.2.1.resolve_right fun e => ?_) fun j h1 h2 kj => ?_
    · have := e.2
      omega
    · have hj : j ∈ (List.range (n + 1)).filter fun i => (kept i ∨ (last = true ∧ i = n)) ∧
            InCountRange request.startSlot request.count (S i) := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨.inl kj, ?_⟩⟩
        have s1 := UInt64.lt_iff_toNat_lt.mp (slots _ _ h1 (by omega))
        have s2 := UInt64.lt_iff_toNat_lt.mp (slots _ _ h2 hb.1)
        have r1 := ha.2.2
        have r2 := hb.2.2
        exact ⟨by have := r1.1; omega, by have := r2.2; omega⟩
      rw [List.getElem_take] at h1 h2
      have h' := h
      rw [List.length_take] at h'
      exact not_mem_between_adjacent inc (Nat.lt_of_lt_of_le h' (Nat.min_le_right _ _)) hj h1 h2
  · intro served inc good distinct
    rw [valid served inc good]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun k => forall_congr' fun h => ?_
    have hb := (good _ (List.getElem_mem h)).1
    have lt := List.pairwise_iff_getElem.mp inc k (k + 1) (Nat.lt_of_succ_lt h) h
      (Nat.lt_succ_self k)
    have da := distinct _ (List.getElem_mem (Nat.lt_of_succ_lt h))
    exact ⟨walk.2 _ da.1 (fun j _ => da.2 j) _ hb, fun c => walk.1 _ _ lt hb c.1 c.2⟩

/-- From Gloas, an honest filtered list of kept payloads along a chain passes the range check. -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_of_chain
    -- A chain of `n` transitions from Gloas on, across any forks.
    {n : Nat} {f : Nat → Fork} (gloas : ∀ i, .glamsterdam ≤ f i)
    -- The states, blocks and execution engines of the chain.
    {state : ∀ i, BeaconState preset (f i)} {block : ∀ i, SignedBeaconBlock preset (f i)}
    {engine : ∀ i, ExecutionEngine preset (f i)}
    -- Each state `i + 1` follows `state i` by `stateTransitionAcross` on `block (i + 1)`.
    (chain : ∀ i < n, stateTransitionAcross config checks (engine (i + 1)) ⟨f i, state i⟩
      (block (i + 1)) true = .ok (state (i + 1)))
    -- `kept` marks the indices whose payload is kept by the next block.
    {kept : Nat → Prop} [DecidablePred kept]
    -- `kept i` holds iff block `i + 1` builds its bid on the block hash of bid `i`.
    (kept_iff : ∀ i, kept i ↔ i < n ∧
      ((block (i + 1)).message.body.signedExecutionPayloadBid
        (gloas (i + 1))).message.parentBlockHash =
        ((state i).latestExecutionPayloadBid (gloas i)).blockHash)
    -- The envelopes, request fork, request and optional inclusion of the last block.
    {envelope : ∀ i, SignedExecutionPayloadEnvelope preset (f i)}
    {fork : Fork} {request : ExecutionPayloadEnvelopesByRangeRequest} {last : Bool}
    -- Every kept payload (and optionally the last block) has a verified envelope.
    (verified : ∀ i, kept i ∨ (last = true ∧ i = n) →
      ∃ el, verifyExecutionPayloadEnvelope config checks el (state i) (gloas i)
        (envelope i) = .ok ()) :
    -- The filtered response up to the request and fork caps passes the client range check.
    isValidExecutionPayloadEnvelopesByRangeResponse config fork request
      ((((List.range (n + 1)).filter fun i => (kept i ∨ (last = true ∧ i = n)) ∧
          InCountRange request.startSlot request.count (state i).slot).take
        (min request.count.toNat (min (config.maxRequestBlocks fork).toNat
          config.MAX_REQUEST_PAYLOADS.toNat))).map
        fun i => ResponseEnvelope.ofSigned (gloas i) (envelope i)) = true := by
  have step := fun i (h : i < n) => block_step_hashes (gloas i) (gloas (i + 1)) (chain i h)
  exact (range_response_core (config := config) (fork := fork) (request := request) (n := n)
    (kept := kept) (r := fun i => ResponseEnvelope.ofSigned (gloas i) (envelope i))
    (P := fun i => (state i).latestBlockHash (gloas i))
    (B := fun i => ((state i).latestExecutionPayloadBid (gloas i)).blockHash)
    (S := fun i => (state i).slot)
    (ok := fun i => ∃ el, verifyExecutionPayloadEnvelope config checks el
      (state i) (gloas i) (envelope i) = .ok ())
    (fun i h k => (step i h).2.1 ((kept_iff i).mp k).2)
    (fun i h k => (step i h).2.2 fun e => k ((kept_iff i).mpr ⟨h, e⟩))
    (fun i h => (step i h).1)
    (by
      rintro i ⟨el, h⟩
      obtain ⟨-, -, -, -, -, -, hash, -, slot, parent, -⟩ :=
        verifyExecutionPayloadEnvelope_ok_iff.mp h
      exact ⟨slot, parent, hash⟩)).1 last verified

/-- From Gloas, verified envelopes pass the range check iff they form an unbroken run. -/
theorem isValidExecutionPayloadEnvelopesByRangeResponse_iff_of_chain
    -- A chain of `n` transitions from Gloas on, across any forks.
    {n : Nat} {f : Nat → Fork} (gloas : ∀ i, .glamsterdam ≤ f i)
    -- The states, blocks and execution engines of the chain.
    {state : ∀ i, BeaconState preset (f i)} {block : ∀ i, SignedBeaconBlock preset (f i)}
    {engine : ∀ i, ExecutionEngine preset (f i)}
    -- Each state `i + 1` follows `state i` by `stateTransitionAcross` on `block (i + 1)`.
    (chain : ∀ i < n, stateTransitionAcross config checks (engine (i + 1)) ⟨f i, state i⟩
      (block (i + 1)) true = .ok (state (i + 1)))
    -- `kept` marks the indices whose payload is kept by the next block.
    {kept : Nat → Prop} [DecidablePred kept]
    -- `kept i` holds iff block `i + 1` builds its bid on the block hash of bid `i`.
    (kept_iff : ∀ i, kept i ↔ i < n ∧
      ((block (i + 1)).message.body.signedExecutionPayloadBid
        (gloas (i + 1))).message.parentBlockHash =
        ((state i).latestExecutionPayloadBid (gloas i)).blockHash)
    -- The envelopes, request fork and range request.
    {envelope : ∀ i, SignedExecutionPayloadEnvelope preset (f i)}
    {fork : Fork} {request : ExecutionPayloadEnvelopesByRangeRequest}
    -- `served` is a strictly increasing list of chain indices.
    {served : List Nat} (inc : served.Pairwise (· < ·))
    -- Every served index lies in the chain and has a verified envelope.
    (verified : ∀ i ∈ served, i ≤ n ∧
      ∃ el, verifyExecutionPayloadEnvelope config checks el (state i) (gloas i)
        (envelope i) = .ok ())
    -- No served bid hash collides with the starting block hash or with another kept bid hash.
    (distinct : ∀ i ∈ served,
      (state 0).latestBlockHash (gloas 0) ≠
        ((state i).latestExecutionPayloadBid (gloas i)).blockHash ∧
      ∀ j, kept j → ((state j).latestExecutionPayloadBid (gloas j)).blockHash =
        ((state i).latestExecutionPayloadBid (gloas i)).blockHash → j = i) :
    -- The response passes iff it fits the cap, lies in the slot range, and skips no kept payload.
    isValidExecutionPayloadEnvelopesByRangeResponse config fork request
        (served.map fun i => ResponseEnvelope.ofSigned (gloas i) (envelope i)) = true ↔
      served.length ≤ min request.count.toNat (min (config.maxRequestBlocks fork).toNat
          config.MAX_REQUEST_PAYLOADS.toNat) ∧
      (∀ i ∈ served, InCountRange request.startSlot request.count (state i).slot) ∧
      ∀ k (h : k + 1 < served.length), kept (served[k]'(Nat.lt_of_succ_lt h)) ∧
        ∀ j, served[k]'(Nat.lt_of_succ_lt h) < j → j < served[k + 1]'h → ¬ kept j := by
  have step := fun i (h : i < n) => block_step_hashes (gloas i) (gloas (i + 1)) (chain i h)
  exact (range_response_core (config := config) (fork := fork) (request := request) (n := n)
    (kept := kept) (r := fun i => ResponseEnvelope.ofSigned (gloas i) (envelope i))
    (P := fun i => (state i).latestBlockHash (gloas i))
    (B := fun i => ((state i).latestExecutionPayloadBid (gloas i)).blockHash)
    (S := fun i => (state i).slot)
    (ok := fun i => ∃ el, verifyExecutionPayloadEnvelope config checks el
      (state i) (gloas i) (envelope i) = .ok ())
    (fun i h k => (step i h).2.1 ((kept_iff i).mp k).2)
    (fun i h k => (step i h).2.2 fun e => k ((kept_iff i).mpr ⟨h, e⟩))
    (fun i h => (step i h).1)
    (by
      rintro i ⟨el, h⟩
      obtain ⟨-, -, -, -, -, -, hash, -, slot, parent, -⟩ :=
        verifyExecutionPayloadEnvelope_ok_iff.mp h
      exact ⟨slot, parent, hash⟩)).2 served inc verified distinct

end EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
