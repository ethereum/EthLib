module

public import EthLib.Engine.Proofs.WithdrawalRun
public import EthLib.Execution.Proofs.Blocks.Requests
import EthLib.Consensus.Proofs.HonestProposer
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Engine.Proofs.WithdrawalHistory
import EthLib.Execution.Proofs.Blocks.BodyRequests
import EthLib.Execution.Proofs.Rpc.Receipt

/-!
# Validator deposit requests from a Gloas parent's receipts

A child that extends a full parent checks the request root in the parent's [bid][7732].

Its deposits then come from the parent's [deposit logs][6110] unless SHA-256 collides.

The collision can be in that root or in the [requests hash][7685].

[7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
[7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[6110]: https://eips.ethereum.org/EIPS/eip-6110#block-validity
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The deposit bytes decode to the consensus deposit list, even when the deposit row is omitted. -/
private theorem deserialize_deposits
    -- The execution environment and the state after withdrawals.
    {env : Execution.Evm.BlockEnvironment .glamsterdam} {state : BodyState}
    -- The request contracts produce the rows after the deposits.
    {rest : RequestsOutput} (read : readRequests env state = .ok rest)
    -- The consensus requests and the deposit bytes from execution.
    {requests : ExecutionRequests preset .glamsterdam} {data : ByteArray}
    -- The consensus lists give the same rows, with the validator deposits first.
    (rows : getExecutionRequestsList requests =
      .ok (requestList .deposit data ++ rest.requestLists)) :
    -- The deposit bytes decode to the validator list.
    SszType.deserialize _ data = .ok requests.deposits := by
  obtain ⟨-, each, absent⟩ :=
    getExecutionRequestsFrom_spec (getExecutionRequests_eq_ok_iff.mpr rows)
  apply SszType.deserialize_serialize
  change (requestSlot requests 0).2 = .ok data
  by_cases empty : data.size = 0
  · simp only [requestList, empty, ↓reduceIte, List.nil_append] at each absent
    -- No system call can supply type 0x00 in place of the omitted row.
    rw [absent 0, requestSlot_empty, ByteArray.size_eq_zero_iff.mp empty]
    intro mem
    obtain ⟨row, member, tag⟩ := List.mem_map.mp mem
    obtain ⟨t, first, -⟩ := each row member
    rw [first] at tag
    change t = 0 at tag
    subst t
    have impossible := (readRequests_requests read).2.subset
      (List.mem_map.mpr ⟨row, member, first⟩)
    exact (by decide : some (0 : UInt8) ∉
      ((requestContracts .glamsterdam).map (·.requestType.toByte)).map some) impossible
  · simp only [requestList, empty, ↓reduceIte, List.singleton_append, RequestType.toByte] at each
    obtain ⟨t, first, -, -, -, _, -, slot⟩ := each _ List.mem_cons_self
    rw [getElem?_zero_cons_append] at first
    cases first
    rw [extract_one_cons_append] at slot
    rw [slot]

/-- Two distinct 64-byte inputs, one from each request tree, share a SHA-256 digest. -/
def VerifiedParent.RequestRootCollision (parent : VerifiedParent preset config checks)
    (child : ExecutionRequests preset .glamsterdam) : Prop :=
  let shape := SszType.desc (ExecutionRequests preset .glamsterdam)
  let envelope := parent.signed.message.executionRequests
  ∃ left right,
    valueTree shape (SszType.toValue child) = .ok left ∧
    valueTree shape (SszType.toValue envelope) = .ok right ∧
    ∃ x y, findMessageCollision left.messages right.messages = some (x, y) ∧
      x ∈ left.messages ∧ y ∈ right.messages ∧ MessageCollision x y

/-- The parent's execution gives the child's requests and its logs the deposits, or a collision. -/
def VerifiedParent.ReceiptDeposits (parent : VerifiedParent preset config checks)
    (child : ExecutionRequests preset .glamsterdam) : Prop :=
  -- The engine builds this block from the envelope and runs its body on the same chain.
  ∃ block, parent.Executed block ∧
    ∃ body, runBody parent.chain block = .ok body ∧
      -- Read every receipt and log in order, filtering by the chain's address and first topic.
      ∃ bytes, depositRequests parent.chain.config.depositContractAddress
        (body.output.receipts.flatMap (·.2.logs)) = .ok bytes ∧
        -- The child's rows are those of the execution, and its deposits those of the logs.
        (getExecutionRequestsList child = .ok body.output.requests ∧
            SszType.deserialize _ bytes = .ok child.deposits ∨
          -- Only the two commitment checks can hide a different list.
          parent.RequestRootCollision child ∨
          ∃ rows, getExecutionRequestsList parent.signed.message.executionRequests = .ok rows ∧
            RequestHashCollision body.output.requests rows)

/-- The two checks of the bid and the header bind the child's requests to the execution. -/
private theorem VerifiedParent.receiptDeposits (parent : VerifiedParent preset config checks)
    {child : ExecutionRequests preset .glamsterdam}
    (root : SszType.hashTreeRoot child =
      .ok (parent.post.latestExecutionPayloadBid (by decide)).executionRequestsRoot) :
    parent.ReceiptDeposits child := by
  obtain ⟨block, executed⟩ := parent.executed
  obtain ⟨_, lists, encoded, built⟩ := executed.1
  obtain ⟨_, _, _, passed, -⟩ := executed.2.2
  obtain ⟨st, -⟩ := stateTransition_steps passed
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp st.bodyOk
  obtain ⟨body, output⟩ := applyBody_steps applied
  obtain ⟨data, rest, parsed, calls, rows⟩ :=
    (blockRequests_eq_ok body.requestedOk).2 (by decide)
  refine ⟨block, executed, st.body, st.bodyOk, data, ?_, ?_⟩
  · rw [output]
    change depositRequests _ (body.txs.receipts.flatMap (·.2.logs)) = _
    rw [Execution.Rpc.applyTransactions_logs body.txsOk]
    exact parsed
  -- The child and the envelope both pass the root check against the same bid.
  obtain ⟨-, -, -, -, -, -, -, envelope, -⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot root)
      (SszType.sized_of_hashTreeRoot envelope) root envelope with same | collision
  · have supplied : getExecutionRequestsList parent.signed.message.executionRequests =
        .ok (lists (by decide)) :=
      NewPayloadRequest.requestsList_eq_ok_iff.mp encoded (by decide)
    have hash := (requestsHash_of_outputChecks (by decide) st.outputChecksOk).trans
      (requestsHash_of_payloadBlock (by decide) (by decide) built)
    -- Neither list has a type-only row that the hash would discard.
    rcases eq_or_requestHashCollision_of_requestsHash_eq (size_of_applyBody applied)
        (getExecutionRequestsList_size_gt_one supplied) hash with agree | collision
    · left
      rw [same]
      refine ⟨by rw [supplied, agree], ?_⟩
      apply deserialize_deposits ((readRequests_of_pectra (by decide)).trans calls)
      rw [supplied, ← agree, output]
      exact congrArg Except.ok (congrArg RequestsOutput.requestLists rows)
    · exact .inr (.inr ⟨_, supplied, collision⟩)
  · exact .inr (.inl collision)

variable {first last post before after : BeaconState preset .glamsterdam}
  {parents : List (VerifiedParent preset config checks)}

/-- The run selects one verified parent for each block on a full parent. -/
private theorem VerifiedParents.length_eq_fullParentCount
    {run : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := last }}
    (selected : VerifiedParents run post parents) :
    parents.length = run.fullParentCount := by
  induction selected with
  | nil => rfl
  | slot _ ih => exact ih
  | empty _ empty ih => simp only [Run.fullParentCount, empty, Bool.toNat_false, Nat.add_zero, ih]
  | full _ _ full ih =>
    rw [List.length_append, ih, Run.fullParentCount, full]
    rfl

/-- A prefix of a run selects a prefix of its verified parents. -/
private theorem VerifiedParents.exists_prefix
    {pre : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := before }}
    {tail : Run config checks { fork := .glamsterdam, state := before }
      { fork := .glamsterdam, state := last }}
    (selected : VerifiedParents (pre.append tail) post parents) :
    ∃ mid earlier, VerifiedParents pre mid earlier ∧ earlier <+: parents := by
  -- Removing the last step removes a parent only for a block on a full parent.
  generalize eq : pre.append tail = run at selected
  induction selected with
  | nil =>
    cases tail with
    | nil => cases eq; exact ⟨_, _, .nil, List.prefix_refl _⟩
    | snoc => cases eq
  | slot prior ih =>
    cases tail with
    | nil => cases eq; exact ⟨_, _, prior.slot, List.prefix_refl _⟩
    | snoc => cases eq; exact ih rfl
  | empty prior skip ih =>
    cases tail with
    | nil => cases eq; exact ⟨_, _, prior.empty skip, List.prefix_refl _⟩
    | snoc => cases eq; exact ih rfl
  | full parent prior full ih =>
    cases tail with
    | nil => cases eq; exact ⟨_, _, .full parent prior full, List.prefix_refl _⟩
    | snoc =>
      cases eq
      obtain ⟨_, _, earlier, kept⟩ := ih rfl
      exact ⟨_, _, earlier, kept.trans (List.prefix_append _ _)⟩

/-- A Gloas child has its parent's requests up to collisions, or none on a skip. -/
theorem VerifiedParents.validatorDeposits
    -- The run up to the signed block and the run after it.
    {pre : Run config checks { fork := .glamsterdam, state := first }
      { fork := .glamsterdam, state := before }}
    {tail : Run config checks { fork := .glamsterdam, state := after }
      { fork := .glamsterdam, state := last }}
    -- The block runs when no upgrade is due.
    {engine : ExecutionEngine preset .glamsterdam} {signed : SignedBeaconBlock preset .glamsterdam}
    {due : upgradeDue config { fork := .glamsterdam, state := before } = false}
    -- The signature and state root checks pass.
    {ok : applySignedBlock config checks engine before signed true = .ok after}
    -- Assumed: each full parent has a verified envelope at its own post-state.
    (selected : VerifiedParents ((pre.snoc (.block engine signed due ok)).append tail)
      post parents) :
    -- The parent requests that this block carries.
    let child := signed.message.body.parentExecutionRequests (by decide)
    if (Step.block engine signed due ok).onFullParent then
      -- The parent's execution gives the requests unless one of the two commitments collides.
      ∃ parent, parents[pre.fullParentCount]? = some parent ∧ parent.ReceiptDeposits child
    else
      -- A skipped payload leaves no requests of any type.
      child.isEmpty (by decide) = true := by
  obtain ⟨block, -⟩ := applySignedBlock_steps ok
  obtain ⟨steps, -⟩ := processBlock_ok block.processedOk
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  rcases processParentExecutionPayload_cases (steps.input.parentedOk g) with
    ⟨skip, empty, -⟩ | ⟨full, root, -⟩
  · simp only [Step.onFullParent, g, ↓reduceDIte, skip, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact empty
  · -- Before Heze, the parent requests root is the hash tree root of the requests.
    rw [parentRequestsRoot, dite_eq_right (fun heze => absurd heze.1 (by decide)), liftSsz_ok]
      at root
    have included : (Step.block engine signed due ok).onFullParent = true := by
      simp only [Step.onFullParent, g, ↓reduceDIte, decide_eq_true_eq, full]
    simp only [included, ↓reduceIte]
    -- Cut immediately after the child to identify the parent at this position.
    obtain ⟨_, _, prior, rest, rfl⟩ := selected.exists_prefix
    cases prior with
    | empty _ skip => simp [included] at skip
    | full parent earlier _ =>
      -- Intervening slots kept the bid whose root the child checked.
      rw [earlier.latestBlockHash_and_bid_eq.2] at root
      exact ⟨parent, by simp [← earlier.length_eq_fullParentCount, List.append_assoc],
        parent.receiptDeposits root⟩

end EthLib.Engine
