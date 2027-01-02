module

public import EthLib.Engine.Proofs.Node
public import EthLib.Engine.Proofs.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Engine.Proofs.Node.Ancestry
import EthLib.Engine.Proofs.Node.ConsensusStep

/-!
# Proofs: consecutive execution of the payloads a Gloas branch selects

The payloads that a Gloas branch selects run in order on the chains of one execution node.

Each selected payload names the one selected before it as parent, by the [state transition][epbs].

A fresh [valid answer][api] from the node gives the state after each payload.

[epbs]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#state-transition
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
private theorem VerifiedParents.latestBlockHash_and_bid_eq
    (selected : VerifiedParents run post parents) :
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
    rw [(VerifiedParents.slot (ok := ok) prior).latestBlockHash_and_bid_eq.1,
      ← prior.latestBlockHash_and_bid_eq.1]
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
      latestExecutionPayloadBid_processBlock g block.processedOk,
      full, prior.latestBlockHash_and_bid_eq.2, ← hash,
      List.map_append, List.map_append, List.append_assoc]
    simp only [List.map_singleton, parentHash,
      ← prior.latestBlockHash_and_bid_eq.1, ← List.append_assoc, ← List.cons_append, ← ih]

variable {start node : Node} {chainConfig : ChainConfig} {transition : TransitionConfiguration}
  {anchor : RecentBlock} {initial : Execution.State.State} {total : Nat}

/-- Between two nodes, a fresh `VALID` answer to the engine request of the envelope.

The request carries the versioned hashes of the bid at the parent's post-state.

The node runs Amsterdam at the payload, not a later fork of the execution layer. -/
def VerifiedParent.AnsweredFreshValid (parent : VerifiedParent preset config checks)
    (start node : Node) : Prop :=
  let envelope := parent.signed.message
  let bid := parent.post.latestExecutionPayloadBid (by decide)
  ∃ bound before after params answer,
    -- The node before the call is reached from the start.
    Node.Reachable start before ∧
    -- The method receives the parameters of the envelope's request.
    newPayloadRequestJson (envelope.newPayloadRequest bid.blobKzgCommitments.data bound) =
      some params ∧
    -- The node knows the payload at most as accepted, so the answer is not a stored one.
    (∀ b, before.blocks[envelope.payload.blockHash]? = some b → b.validity.isAccepted = true) ∧
    -- The node runs Amsterdam at the number and the timestamp of the payload.
    before.config.activeFork envelope.payload.blockNumber.toNat envelope.payload.timestamp.toNat =
      some .glamsterdam ∧
    -- The call gives this answer and the next node.
    before.newPayloadStep (newPayloadVersion .glamsterdam) params = (.ok answer, after) ∧
    -- The answer is valid.
    answer.payloadStatus.status = .valid ∧
    -- The given node is reached from the node after the call.
    Node.Reachable after node

/-- The node checks the same full block that the ledger pairs with the envelope. -/
private theorem VerifiedParent.checked_eq
    -- A selected parent and its execution block.
    {parent : VerifiedParent preset config checks}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    -- The ledger pairs the envelope with this block.
    (paid : parent.Executed block)
    -- The configuration and parameters of the call.
    {cfg : ChainConfig} {params : Lean.Json}
    -- The parameters encode the request with the commitments of the bid.
    (json : ∃ bound, newPayloadRequestJson (parent.signed.message.newPayloadRequest
      (parent.post.latestExecutionPayloadBid (by decide)).blobKzgCommitments.data bound) =
        some params)
    -- The configuration runs Amsterdam at the number and the timestamp of the payload.
    (amsterdam : cfg.activeFork parent.signed.message.payload.blockNumber.toNat
      parent.signed.message.payload.timestamp.toNat = some .glamsterdam)
    -- The result of the checks.
    {checked : CheckedBlock (newPayloadVersion .glamsterdam)}
    -- The node checks that request before execution.
    (check : checkNewPayload cfg (newPayloadVersion .glamsterdam) params = .ok (.ok checked)) :
    -- The two blocks agree at the same fork.
    (⟨checked.fork, checked.block⟩ : (f : Fork) × Block f Execution.Transactions.Transaction) =
      ⟨.glamsterdam, block⟩ := by
  obtain ⟨bound, json⟩ := json
  obtain ⟨lists, encoded, built, -⟩ := payloadBlock_of_checkNewPayload (by decide) json check
  obtain ⟨_, lists', encoded', built'⟩ := paid.1
  rw [encoded, Except.ok.injEq] at encoded'
  subst lists'
  -- Both configurations chose Amsterdam, the only configuration input to block construction.
  obtain ⟨any, payload, -, rest⟩ := payloadBlock_eq_some_iff.mp built'
  obtain ⟨_, -, active', -⟩ := payloadBlock_eq_some_iff.mp built
  rw [fork_of_payloadBlock_of_activeFork built amsterdam] at active'
  have same : payloadBlock cfg parent.signed.message.payload
      (fun _ => parent.signed.message.parentBeaconBlockRoot) lists = some ⟨.glamsterdam, block⟩ :=
    payloadBlock_eq_some_iff.mpr ⟨any, payload, active', rest⟩
  exact Option.some.inj (built.symm.trans same)

/-- The answered call ran the same block that the envelope's request builds. -/
private theorem VerifiedParent.transition_of_answered
    -- The execution node starts from one anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The final node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- A selected parent and its execution block.
    {parent : VerifiedParent preset config checks}
    {block : Block .glamsterdam Execution.Transactions.Transaction}
    (paid : parent.Executed block)
    -- The node answered the request of that envelope.
    (answered : parent.AnsweredFreshValid start node) :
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
  obtain ⟨bound, before, after, params, answer, prior, json, fresh, amsterdam, step, valid,
    later⟩ := answered
  obtain ⟨checked, check, pre, post, known, passed, recorded⟩ :=
    Node.stateTransition_of_fresh_valid (by decide) json fresh step valid
  have eq := VerifiedParent.checked_eq paid ⟨bound, json⟩ amsterdam check
  obtain ⟨_, _, -, built⟩ := paid.1
  obtain ⟨parentHash, hash⟩ := header_of_payloadBlock built
  -- The call itself is a step between the two nodes.
  have called : Node.Reachable before after := by
    have reached := Node.Reachable.newPayload (newPayloadVersion .glamsterdam) params
      (Node.Reachable.refl (start := before))
    rwa [step] at reached
  have suffix := called.trans later
  change before.validPostState parent.signed.message.payload.parentHash = some pre at known
  -- The node keeps the state and the recent blocks used for the transition.
  refine ⟨parentHash, hash, pre, post, suffix.validPostState known, ?_,
    later.validPostState (Node.validPostState_eq_some_iff.mpr ⟨_, recorded, rfl⟩)⟩
  rw [Node.Reachable.chainAt_eq made prior suffix root known pre]
  obtain ⟨fork, accepted, checkedBlock⟩ := checked
  cases eq
  exact passed

/-- The blocks run in order on the chains of one node, from one block hash to another.

Each block runs on the state that the node stores at its parent, and the node stores the result. -/
inductive Node.Consecutive (node : Node) :
    Hash32 → List (Block .glamsterdam Execution.Transactions.Transaction) → Hash32 → Prop where
  /-- An empty list of blocks starts and ends at the same hash. -/
  | nil {hash} : Consecutive node hash [] hash
  /-- A block runs on the state of its parent and becomes the parent of the remaining blocks. -/
  | cons {parent pre block hash post rest last}
      (known : node.validPostState parent = some pre)
      (extendsParent : block.header.parentHash = parent)
      (named : block.header.hash = .ok hash)
      (passed : stateTransition (node.chainAt parent pre) block false = .ok post)
      (recorded : node.validPostState hash = some post)
      (tail : Consecutive node hash rest last) :
      Consecutive node parent (block :: rest) last

/-- The blocks of the withdrawal ledger run in order on the node that answered their requests. -/
theorem VerifiedParents.consecutive
    -- These are the parents selected by the signed run.
    (selected : VerifiedParents run post parents)
    -- The execution blocks of the same parents, in order; only their construction is used.
    {blocks : List (Block .glamsterdam Execution.Transactions.Transaction)}
    (paid : List.Forall₂ VerifiedParent.Executed parents blocks)
    -- The execution node starts from one anchor.
    (made : Node.ofAnchor chainConfig transition anchor initial total = some start)
    -- The final node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- Between the start and the final node, a fresh valid answer to each selected envelope.
    (answered : ∀ parent ∈ parents, parent.AnsweredFreshValid start node) :
    -- Run from the opening execution hash to the closing one.
    node.Consecutive (first.latestBlockHash (by decide)) blocks
      (last.latestBlockHash (by decide)) := by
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
      VerifiedParent.transition_of_answered made root head (answered parent (by simp))
    exact .cons known extendsParent named passed recorded
      (ih (fun p mem => answered p (List.mem_cons_of_mem _ mem)) _ links)

end EthLib.Engine
