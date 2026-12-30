module

public import EthLib.Engine.Proofs.ForkchoiceConsistent
public import EthLib.Engine.Proofs.Node.Ancestry
public import EthLib.Engine.Proofs.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: consecutive execution of the payloads a Gloas branch selects

The [parent rule][epbs] orders the blocks and fresh [valid answers][api] supply the states.

[epbs]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
[api]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_newpayloadv5
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {first last post : BeaconState preset .glamsterdam}
  {run : Run config checks { fork := .glamsterdam, state := first }
    { fork := .glamsterdam, state := last }}
  {parents : List (VerifiedParent preset config checks)}

/-- Slots since the last block keep its execution hash and bid. -/
private theorem VerifiedParents.latest (selected : VerifiedParents run post parents) :
    last.latestBlockHash = post.latestBlockHash ∧
    last.latestExecutionPayloadBid = post.latestExecutionPayloadBid := by
  induction selected with
  | nil | full | empty => exact ⟨rfl, rfl⟩
  | @slot _ _ _ _ _ ok _ ih =>
    obtain ⟨_, advanced, upgraded⟩ := bind_ok_iff.mp ok
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
    obtain ⟨_, cached, -, -, -, hash, bid, -⟩ := advanceSlot_cachedRoots advanced
    obtain ⟨_, rfl⟩ := processSlot_ok cached
    exact ⟨hash.trans ih.1, bid.trans ih.2⟩

/-- The selected payloads link the opening execution hash to the closing one, in order. -/
theorem VerifiedParents.parent_hashes (selected : VerifiedParents run post parents) :
    parents.map (fun p => p.signed.message.payload.parentHash) ++
        [last.latestBlockHash (by decide)] =
      first.latestBlockHash (by decide) ::
        parents.map (fun p => p.signed.message.payload.blockHash) := by
  have g : Fork.glamsterdam ≤ .glamsterdam := by decide
  induction selected with
  | nil => rfl
  | @slot _ _ _ _ _ ok prior ih =>
    rw [(VerifiedParents.slot (ok := ok) prior).latest.1, ← prior.latest.1]
    exact ih
  | @empty _ _ _ _ _ _ _ _ ok _ empty ih =>
    simp only [Step.onFullParent, g, ↓reduceDIte, decide_eq_false_iff_not] at empty
    obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
    rw [show block.result = block.processed from rfl,
      latestBlockHash_processBlock g block.processedOk,
      latestExecutionPayloadBid_processBlock g block.processedOk,
      ← latestBlockHash_of_parentEmpty_processBlock g block.processedOk empty]
    exact ih
  | @full _ _ _ _ _ _ _ ok parent prior full ih =>
    simp only [Step.onFullParent, g, ↓reduceDIte, decide_eq_true_eq] at full
    obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨-, -, -, -, -, -, hash, -, -, parentHash, -⟩ :=
      verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
    -- The child advances the hash to the bid verified at the parent's post-state.
    rw [show block.result = block.processed from rfl,
      latestBlockHash_processBlock g block.processedOk,
      latestExecutionPayloadBid_processBlock g block.processedOk, full, prior.latest.2, ← hash,
      List.map_append, List.map_append, List.append_assoc]
    simp only [List.map_singleton, parentHash, ← prior.latest.1, ← List.append_assoc,
      ← List.cons_append, ← ih]

/-- Fresh valid V5 calls in one node history, with arbitrary steps between observations. -/
inductive Node.ValidRequests :
    Node → List (NewPayloadRequest preset .glamsterdam) → Node → Prop where
  /-- With no observations, any reachable suffix is allowed. -/
  | nil {start node} : Reachable start node → ValidRequests start [] node
  /-- The node runs the request, then the history continues from the resulting node. -/
  | cons {start before after node request rest params answer}
      (prior : Reachable start before)
      (json : newPayloadRequestJson request = some params)
      (fresh : ∀ b, before.blocks[request.executionPayload.blockHash]? = some b →
        b.validity.isAccepted = true)
      (step : before.newPayloadStep 5 params = (.ok answer, after))
      (valid : answer.payloadStatus.status = .valid)
      (tail : ValidRequests after rest node) :
      ValidRequests start (request :: rest) node

namespace Node

variable {start node : Node} {requests : List (NewPayloadRequest preset .glamsterdam)}

private theorem after_call {before after : Node} {params : Lean.Json} {answer : NewPayloadAnswer}
    (step : before.newPayloadStep 5 params = (.ok answer, after)) : Reachable before after := by
  have reached := Reachable.newPayload 5 params (Reachable.refl (start := before))
  rwa [step] at reached

/-- Forgetting the observed answers leaves a reachable node. -/
theorem ValidRequests.reachable (history : ValidRequests start requests node) :
    Reachable start node := by
  induction history with
  | nil reached => exact reached
  | cons prior _ _ step _ _ ih =>
    exact prior.trans ((after_call step).trans ih)

/-- Locate a request in the history, keeping the steps before and after it. -/
private theorem ValidRequests.locate (history : ValidRequests start requests node)
    -- The request is among the observed calls.
    {request : NewPayloadRequest preset .glamsterdam} (mem : request ∈ requests) :
    -- The node before the call is reachable from the start.
    ∃ before after params answer, Reachable start before ∧
      -- The method receives the parameters of this request.
      newPayloadRequestJson request = some params ∧
      -- The node has no earlier judgement on this payload.
      (∀ b, before.blocks[request.executionPayload.blockHash]? = some b →
        b.validity.isAccepted = true) ∧
      -- The call gives the next node.
      before.newPayloadStep 5 params = (.ok answer, after) ∧
      -- The answer is valid.
      answer.payloadStatus.status = .valid ∧
      -- The rest of the history reaches the given node.
      Reachable after node := by
  induction history with
  | nil => cases mem
  | cons prior json fresh step valid tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, _, _, prior, json, fresh, step, valid, tail.reachable⟩
    obtain ⟨before, after, params, answer, pre, rest⟩ := ih later
    exact ⟨before, after, params, answer, prior.trans ((after_call step).trans pre), rest⟩

end Node

variable {start node : Node} {requests : List (NewPayloadRequest preset .glamsterdam)}
  {chainConfig : ChainConfig} {transition : TransitionConfiguration}
  {anchor : RecentBlock} {initial : Execution.State.State} {total : Nat}

/-- The history includes the call with the envelope and the versioned hashes of its bid. -/
def VerifiedParent.Observed (parent : VerifiedParent preset config checks)
    (requests : List (NewPayloadRequest preset .glamsterdam)) : Prop :=
  ∃ bound, parent.signed.message.newPayloadRequest
    (parent.post.latestExecutionPayloadBid (by decide)).blobKzgCommitments.data bound ∈ requests

/-- The observed call ran the same block that the withdrawal proof uses. -/
private theorem VerifiedParent.transition_of_observed
    -- The execution node starts from one anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- All calls occur in one history.
    (history : Node.ValidRequests start requests node)
    -- No block closes a cycle through the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- A selected parent and its execution block.
    {parent : VerifiedParent preset config checks}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    (paid : parent.Executed block)
    -- The node answered the request of that envelope.
    (observed : parent.Observed requests) :
    -- The header names the parent of this payload.
    let payload := parent.signed.message.payload
    block.header.parentHash = payload.parentHash ∧
      -- The header hashes to the block hash of this payload.
      block.header.hash = .ok payload.blockHash ∧
      -- The node retains the state after the parent.
      ∃ pre post, node.validPostState payload.parentHash = some pre ∧
        -- The transition runs on that state.
        stateTransition (node.chainAt payload.parentHash pre) block false = .ok post ∧
        -- The node retains the result under the payload hash.
        node.validPostState payload.blockHash = some post := by
  obtain ⟨bound, mem⟩ := observed
  obtain ⟨before, after, params, answer, prior, json, fresh, step, valid, later⟩ :=
    history.locate mem
  obtain ⟨checked, check, pre, post, known, passed, recorded⟩ :=
    Node.stateTransition_of_fresh_valid (by decide) json fresh step valid
  obtain ⟨lists, encoded, built, -⟩ := payloadBlock_of_checkNewPayload (by decide) json check
  obtain ⟨_, lists', encoded', built'⟩ := paid.1
  rw [encoded, Except.ok.injEq] at encoded'
  subst lists'
  -- Both configurations chose Amsterdam, the only configuration input to block construction.
  obtain ⟨any, payload, -, rest⟩ := payloadBlock_eq_some_iff.mp built'
  obtain ⟨_, -, active', -⟩ := payloadBlock_eq_some_iff.mp built
  rw [fork_of_payloadBlock_of_gloas (by decide) built] at active'
  have same : payloadBlock before.config parent.signed.message.payload
      (fun _ => parent.signed.message.parentBeaconBlockRoot) lists = some ⟨.glamsterdam, block⟩ :=
    payloadBlock_eq_some_iff.mpr ⟨any, payload, active', rest⟩
  obtain ⟨parentHash, hash⟩ := header_of_payloadBlock same
  -- The node keeps the state and the recent blocks used for the transition.
  have suffix := (Node.after_call step).trans later
  change before.validPostState parent.signed.message.payload.parentHash = some pre at known
  refine ⟨parentHash, hash, pre, post, suffix.validPostState known, ?_,
    later.validPostState (Node.validPostState_eq_some_iff.mpr ⟨_, recorded, rfl⟩)⟩
  rw [Node.Reachable.chainAt_eq made prior suffix root known pre]
  have eq := Option.some.inj (built.symm.trans same)
  obtain ⟨fork, accepted, checkedBlock⟩ := checked
  cases eq
  exact passed

/-- The selected blocks run consecutively on the chains of one node.

An empty list preserves even an unknown opening state. -/
inductive Node.Consecutive (node : Node) :
    Hash32 → Option Execution.State.State →
    List (Block .glamsterdam Execution.Transactions.Transaction) →
    Hash32 → Option Execution.State.State → Prop where
  /-- An empty selection leaves the hash and state unchanged. -/
  | nil {hash state} : Consecutive node hash state [] hash state
  /-- A block runs on the preceding state and passes its result to the remaining blocks. -/
  | cons {parent pre block hash post rest last final}
      (known : node.validPostState parent = some pre)
      (extendsParent : block.header.parentHash = parent)
      (named : block.header.hash = .ok hash)
      (passed : stateTransition (node.chainAt parent pre) block false = .ok post)
      (recorded : node.validPostState hash = some post)
      (tail : Consecutive node hash (some post) rest last final) :
      Consecutive node parent (some pre) (block :: rest) last final

/-- The blocks of the withdrawal ledger run in order on the node that answered their requests. -/
theorem VerifiedParents.consecutive
    -- These are the parents selected by the signed run.
    (selected : VerifiedParents run post parents)
    -- These are the execution blocks of the same parents, in order.
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution node starts from one anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- Fresh valid answers occur in one reachable history.
    (history : Node.ValidRequests start requests node)
    -- The final node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- Each selected envelope has a matching call somewhere in the history.
    (observed : ∀ parent ∈ parents, parent.Observed requests) :
    -- Run from the opening execution hash and its state to the closing hash and its state.
    node.Consecutive (first.latestBlockHash (by decide))
      (node.validPostState (first.latestBlockHash (by decide))) blocks
      (last.latestBlockHash (by decide))
      (node.validPostState (last.latestBlockHash (by decide))) := by
  have links := selected.parent_hashes
  clear selected
  generalize first.latestBlockHash (by decide) = opening at links ⊢
  induction paid generalizing opening with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at links
    subst opening
    exact .nil
  | @cons parent block parents blocks head _ ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at links
    obtain ⟨rfl, links⟩ := links
    obtain ⟨extendsParent, named, pre, next, known, passed, recorded⟩ :=
      VerifiedParent.transition_of_observed made history root head (observed parent (by simp))
    have tail := ih (fun p mem => observed p (List.mem_cons_of_mem _ mem)) _ links
    -- The same lookup ends this transition and starts the next one.
    rw [recorded] at tail
    rw [known]
    exact .cons known extendsParent named passed recorded tail

end EthLib.Engine
