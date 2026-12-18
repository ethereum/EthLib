module

public import EthLib.Consensus.Proofs.Transition.Execution
public import EthLib.Engine.Proofs.ConsensusRoute
public import EthLib.Engine.Proofs.Node
import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: a payload that the beacon chain accepts on the chain of a node is valid on that node

The beacon chain's model of the execution layer is built from the chain of the node at its head.

From Bellatrix to Gloas, the node then answers valid to the JSON of the request.
-/

public section

namespace EthLib.Engine

open EthLib.Base

namespace Node

variable {preset : Consensus.Preset} {fork : Fork} {node : Node}

/-- The last block of the chain of a known valid block passes the terminal check if that block does.
-/
private theorem terminal_of_chainAt {parent : Hash32} {post : Execution.State.State}
    (hParent : node.validPostState parent = some post)
    -- Every parent from Paris on passes it, so only the first payload after the merge needs it.
    (hTerminal : ∀ b, node.blocks[parent]? = some b →
      passesTerminalCheck node.transition (node.totalDifficulty parent) b.toRecentBlock = true) :
    ∀ last, (node.chainAt parent post).recent.getLast? = some last →
      passesTerminalCheck node.transition (node.totalDifficulty parent) last = true := by
  obtain ⟨b, hb, -⟩ := validPostState_eq_some_iff.mp hParent
  intro last hLast
  rw [(chainAt_last post hb).1, Option.some.injEq] at hLast
  rw [← hLast]
  exact hTerminal b hb

/-- From Bellatrix to Gloas, a request that the model accepts on the chain of the head is valid. -/
theorem newPayloadStep_valid_of_accepts {r : Consensus.NewPayloadRequest preset fork}
    {post : Execution.State.State}
    -- The fork is Bellatrix or later, and before Hegotá.
    (hFork : .bellatrix ≤ fork ∧ fork < .hegota)
    -- The node knows the parent of the payload as valid, with the post-state `post`.
    (hParent : node.validPostState r.executionPayload.parentHash = some post)
    -- The parent of the payload is the head of the fork choice of the node.
    (hHead : r.executionPayload.parentHash = node.forkchoice.headBlockHash)
    -- The known parent passes the terminal check, as every parent from Paris on does.
    (hTerminal : ∀ b, node.blocks[r.executionPayload.parentHash]? = some b →
      passesTerminalCheck node.transition (node.totalDifficulty r.executionPayload.parentHash)
        b.toRecentBlock = true)
    -- The node does not know the payload as invalid.
    (hKnown : ∀ b, node.blocks[r.executionPayload.blockHash]? = some b →
      b.validity ≠ .invalid)
    -- The model of the execution layer on the chain of the parent accepts the request.
    (hAccept : Consensus.ExecutionEngine.verifyAndNotifyNewPayload
      (executionEngine (node.chainAt r.executionPayload.parentHash post)) r = .ok true) :
    -- The JSON parameters `params` of the request exist.
    ∃ params, newPayloadRequestJson r = some params ∧
      -- The node answers valid, with the payload's hash as latest valid hash and no payload error.
      (node.newPayloadStep (newPayloadVersion fork) params).1 =
        .ok
          { payloadStatus :=
              { status := .valid, latestValidHash := some r.executionPayload.blockHash }
            reason := none } := by
  have hTerminal' := terminal_of_chainAt hParent hTerminal
  -- The chain route gives the JSON of the request, and a valid answer of the method on the chain.
  obtain ⟨params, ⟨status, reason, next⟩, hJson, hRun, hValid⟩ :=
    (newPayloadOnChain_valid_iff_accepts hFork hTerminal').mpr hAccept
  refine ⟨params, hJson, ?_⟩
  obtain ⟨block, post', rfl⟩ := (valid_iff_of_newPayloadOnChain hRun).mp hValid
  obtain ⟨-, checked, hCheck, hRunBlock, -⟩ := of_newPayloadOnChain_some hRun
  -- The chain of the node has the configuration of the node, so the node's checks pass too.
  replace hCheck : checkNewPayload node.config (newPayloadVersion fork) params =
      .ok (.ok checked) := hCheck
  -- The block of the checks extends the parent of the payload and has its block hash.
  obtain ⟨hParentHash, hHash⟩ := header_of_checkNewPayload hFork hJson hCheck
  -- On the chain, the answer is valid with the hash of the block as the latest valid hash.
  obtain ⟨run, -⟩ := Execution.Blocks.stateTransition_steps hRunBlock
  obtain ⟨last, hLast, -, hLastHash⟩ := Execution.Blocks.checkBlock_link run.checksOk
  have hOn := newPayloadOnChain_of_stateTransition_ok hCheck hLast hLastHash
    (hTerminal' _ hLast) hRunBlock
  -- The node runs the payload on the head, its parent, or knows it as valid.
  exact newPayloadStep_valid_of_newPayloadOnChain hCheck hHash (by rw [hParentHash]; exact hParent)
    (by rw [hParentHash]; exact hHead) hKnown (by rw [hParentHash]; exact hOn)

/-- From Bellatrix to Gloas, a payload new to a node is valid exactly when the model accepts it. -/
theorem newPayloadStep_valid_iff_accepts {r : Consensus.NewPayloadRequest preset fork}
    {post : Execution.State.State}
    -- The fork is Bellatrix or later, and before Hegotá.
    (hFork : .bellatrix ≤ fork ∧ fork < .hegota)
    -- The node knows the parent of the payload as valid, with the post-state `post`.
    (hParent : node.validPostState r.executionPayload.parentHash = some post)
    -- The parent of the payload is the head of the fork choice of the node.
    (hHead : r.executionPayload.parentHash = node.forkchoice.headBlockHash)
    -- The known parent passes the terminal check, as every parent from Paris on does.
    (hTerminal : ∀ b, node.blocks[r.executionPayload.parentHash]? = some b →
      passesTerminalCheck node.transition (node.totalDifficulty r.executionPayload.parentHash)
        b.toRecentBlock = true)
    -- The node knows the payload at most as accepted, a block that has not run.
    (hNew : ∀ b, node.blocks[r.executionPayload.blockHash]? = some b →
      b.validity.isAccepted = true) :
    -- Some JSON parameters `params` of the request and an answer `answer` of the node exist.
    (∃ params answer,
        -- The JSON parameters of the request are `params`.
        newPayloadRequestJson r = some params ∧
        -- The node answers `answer` to them.
        (node.newPayloadStep (newPayloadVersion fork) params).1 = .ok answer ∧
        -- The status of that answer is valid.
        answer.payloadStatus.status = .valid) ↔
      -- The model of the execution layer on the chain of the parent accepts the request.
      Consensus.ExecutionEngine.verifyAndNotifyNewPayload
        (executionEngine (node.chainAt r.executionPayload.parentHash post)) r = .ok true := by
  constructor
  · rintro ⟨params, answer, hJson, hStep, hValid⟩
    cases hCheck : checkNewPayload node.config (newPayloadVersion fork) params with
    | error e =>
      rw [newPayloadStep_of_checkNewPayload_error hCheck] at hStep
      cases hStep
    | ok result =>
      cases result with
      | error failure =>
        obtain ⟨status, reason⟩ := failure
        rw [newPayloadStep_of_checkNewPayload_invalid hCheck] at hStep
        cases hStep
        -- A payload that fails the checks is invalid, or has an invalid block hash.
        rcases (status_of_checkNewPayload hCheck).2 with hs | ⟨hs, -⟩ <;> rw [hs] at hValid <;>
          cases hValid
      | ok checked =>
        -- The block of the checks extends the head, so the node answers as the method on its chain.
        obtain ⟨hParentHash, hHash⟩ := header_of_checkNewPayload hFork hJson hCheck
        rw [newPayloadStep_of_head hCheck hHash hNew (by rw [hParentHash]; exact hParent)
          (by rw [hParentHash]; exact hHead), hParentHash] at hStep
        cases hOn : newPayloadOnChain node.transition
            (node.totalDifficulty r.executionPayload.parentHash)
            (node.chainAt r.executionPayload.parentHash post) (newPayloadVersion fork) params with
        | error e => simp [hOn, Functor.map, Except.map] at hStep
        | ok a =>
          simp only [hOn, Functor.map, Except.map, Except.ok.injEq] at hStep
          subst hStep
          exact (newPayloadOnChain_valid_iff_accepts hFork
            (terminal_of_chainAt hParent hTerminal)).mp ⟨params, a, hJson, hOn, hValid⟩
  · intro hAccept
    -- A payload that the node keeps at most as accepted is not known as invalid.
    have hKnown : ∀ b, node.blocks[r.executionPayload.blockHash]? = some b →
        b.validity ≠ .invalid := fun b e hInvalid => by
      have accepted := hNew b e
      rw [hInvalid] at accepted
      cases accepted
    obtain ⟨params, hJson, hStep⟩ :=
      newPayloadStep_valid_of_accepts hFork hParent hHead hTerminal hKnown hAccept
    exact ⟨params, _, hJson, hStep, rfl⟩

/-- From Bellatrix, before Gloas, a payload step that passes on the chain of the head is valid. -/
theorem newPayloadStep_valid_of_processExecutionPayload {config : Consensus.Config}
    {state after : Consensus.BeaconState preset fork}
    {body : Consensus.BeaconBlockBody preset fork}
    -- The fork is Bellatrix or later, and before Gloas.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {post : Execution.State.State}
    -- The node knows the parent of the payload as valid, with the post-state `post`.
    (hParent : node.validPostState (body.executionPayload bellatrix).parentHash = some post)
    -- The parent of the payload is the head of the fork choice of the node.
    (hHead : (body.executionPayload bellatrix).parentHash = node.forkchoice.headBlockHash)
    -- The known parent passes the terminal check, as every parent from Paris on does.
    (hTerminal : ∀ b, node.blocks[(body.executionPayload bellatrix).parentHash]? = some b →
      passesTerminalCheck node.transition
        (node.totalDifficulty (body.executionPayload bellatrix).parentHash) b.toRecentBlock = true)
    -- The node does not know the payload as invalid.
    (hKnown : ∀ b, node.blocks[(body.executionPayload bellatrix).blockHash]? = some b →
      b.validity ≠ .invalid)
    -- The payload step on the model of the chain of the parent passes, with the state `after`.
    (computed : Consensus.processExecutionPayload config
      (executionEngine (node.chainAt (body.executionPayload bellatrix).parentHash post))
      state body bellatrix = .ok after) :
    -- The JSON parameters `params` of the payload request of the block exist.
    ∃ params, newPayloadRequestJson (body.newPayloadRequest state bellatrix) = some params ∧
      -- The node answers valid, with the payload's hash as latest valid hash and no payload error.
      (node.newPayloadStep (newPayloadVersion fork) params).1 =
        .ok
          { payloadStatus :=
              { status := .valid
                latestValidHash := some (body.executionPayload bellatrix).blockHash }
            reason := none } :=
  -- A passing step means that the model on the chain of the head accepts the payload request.
  newPayloadStep_valid_of_accepts ⟨bellatrix.1, Nat.lt_trans bellatrix.2 (by decide)⟩ hParent
    hHead hTerminal hKnown (Consensus.processExecutionPayload_ok computed).1

end Node

end EthLib.Engine
