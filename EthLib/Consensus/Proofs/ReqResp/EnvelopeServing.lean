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

/-- A range answer contains a checked backfilled payload exactly when the range and limits allow. -/
theorem mem_serveEnvelopesByRange_iff_of_backfill {history : EnvelopeHistory}
    {request : ExecutionPayloadEnvelopesByRangeRequest} {answer : List ResponseEnvelope}
    {next : ResponseEnvelope}
    -- Backfill accepts the envelope against its block and the next block.
    (accepted :
      verifyBackfilledExecutionPayloadEnvelope engine gloas block nextBlock signed.message =
        .ok ())
    -- The next entry has the fields of the next block.
    (second : ResponseEnvelope.ofBlock gloas nextBlock = .ok next)
    -- The two entries occur together in this history.
    (adjacent : [ResponseEnvelope.ofSigned gloas signed, next] <:+: history.committed)
    -- The slots of the blocks increase.
    (ascending : history.committed.Pairwise fun a b => a.slot < b.slot)
    -- The node serves envelopes for this request.
    (served : serveEnvelopesByRange config fork history request = .envelopes answer) :
    -- Read the fields of the signed envelope that a response carries.
    let payload := ResponseEnvelope.ofSigned gloas signed
    -- Count only payloads on this chain in the requested slots.
    let requested := (chainPayloads history.headStatus history.committed).filter fun p =>
      decide (InCountRange request.startSlot request.count p.slot)
    -- The answer contains those fields exactly under the following conditions.
    payload ∈ answer ↔
      -- The slot is in range.
      InCountRange request.startSlot request.count payload.slot ∧
      -- Earlier payloads in range leave room under both limits.
      (requested.filter fun p => decide (p.slot < payload.slot)).length <
        min (config.maxRequestBlocks fork).toNat config.MAX_REQUEST_PAYLOADS.toNat := by
  intro payload requested
  have available : history.earliestAvailableSlot ≤ request.startSlot := by
    apply UInt64.not_lt.mp
    intro below
    rw [serveEnvelopesByRange_eq_resourceUnavailable_iff.mpr below] at served
    contradiction
  rw [serveEnvelopesByRange_eq_filter ascending available,
    EnvelopesByRangeAnswer.envelopes.injEq] at served
  subst answer
  -- The next bid puts the payload on the chain regardless of the status of the head.
  have part : payload ∈ chainPayloads history.headStatus history.committed :=
    mem_chainPayloads_of_verifyBackfilledExecutionPayloadEnvelope accepted second adjacent
  have sorted := ascending.sublist (chainPayloads_sublist history.headStatus history.committed)
  by_cases inside : InCountRange request.startSlot request.count payload.slot
  · have mem : payload ∈ requested := List.mem_filter.mpr ⟨part, decide_eq_true inside⟩
    rw [and_iff_right inside]
    exact mem_take_iff_of_slots (sorted.filter _) mem _
  · refine iff_of_false (fun mem => inside ?_) (fun h => inside h.1)
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take mem)).2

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

end EthLib.Consensus.Proofs.ReqResp.EnvelopeServing
