module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Engine.PreparePayload
public import EthLib.Engine.Proofs.ConsensusRoute
public import EthLib.Engine.Proofs.Node
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ReqResp.EnvelopeServingReachable
import EthLib.Consensus.Proofs.ReqResp.ResponseReads
import EthLib.Engine.Proofs.ForkchoiceUpdated
import EthLib.Engine.Proofs.PreparePayload

/-!
# Proofs: from Capella, the forkchoice update of a proposer passes the state checks

A proposer takes the safe and the finalized hash of its update from its own fork choice store.

Step 5 of [`engine_forkchoiceUpdatedV1`][fcu] requires both on the chain of the head.

From Capella to Fulu, payloads link the chains when the execution layer records their parents.

From Gloas, the bids link the chains when the execution layer holds the verified payloads.

Neither block may be the anchor block, and the execution layer holds no block at the zero hash.

[fcu]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

@[expose] public section

namespace EthLib.Engine.Node

open EthLib.Base

variable {preset : Consensus.Preset} {fork : Fork}

/-- A node is reached after a request with the payload, answered `VALID`.

The node before the step did not know the payload as valid or invalid, so the step ran it.

An answer from an earlier record, or from a forkchoice update that ran the payload, does not count.
-/
def AnsweredValid (node : Node) (payload : Consensus.ExecutionPayload preset fork) : Prop :=
  ∃ (before after : Node) (request : Consensus.NewPayloadRequest preset fork) (params : Lean.Json)
    (answer : NewPayloadAnswer),
    -- The request carries the payload, in the version of the fork.
    request.executionPayload = payload ∧ newPayloadRequestJson request = some params ∧
    -- The node before the step may know the payload as accepted, which it has not run.
    (∀ b, before.blocks[payload.blockHash]? = some b → b.validity.isAccepted = true) ∧
    -- The step answers `VALID`.
    before.newPayloadStep (newPayloadVersion fork) params = (.ok answer, after) ∧
    answer.payloadStatus.status = .valid ∧
    -- The node is reached from the node after the step.
    Reachable after node

/-- A fresh valid answer records the checked block and the result of running it on its parent. -/
theorem stateTransition_of_fresh_valid
    -- A request and the nodes on either side of its call.
    {earlier later : Node} {request : Consensus.NewPayloadRequest preset fork}
    {params : Lean.Json} {answer : NewPayloadAnswer}
    -- The fork has execution payloads.
    (bellatrix : .bellatrix ≤ fork)
    -- The parameters encode the whole request.
    (json : newPayloadRequestJson request = some params)
    -- The node knows the payload at most as accepted.
    (new : ∀ b, earlier.blocks[request.executionPayload.blockHash]? = some b →
      b.validity.isAccepted = true)
    -- The call gives this answer and the next node.
    (step : earlier.newPayloadStep (newPayloadVersion fork) params = (.ok answer, later))
    -- The answer is valid.
    (valid : answer.payloadStatus.status = .valid) :
    -- The checks give the block of this request.
    ∃ checked, checkNewPayload earlier.config (newPayloadVersion fork) params = .ok (.ok checked) ∧
      -- The node knows the parent as valid with this state.
      ∃ pre post, earlier.validPostState request.executionPayload.parentHash = some pre ∧
        -- The transition on that state gives the state after the payload.
        Execution.Blocks.stateTransition
          (earlier.chainAt request.executionPayload.parentHash pre) checked.block false = .ok post ∧
        -- The step stores that block with that state.
        later.blocks[request.executionPayload.blockHash]? =
          some { full := ⟨checked.fork, checked.block⟩, powTotalDifficulty := none,
                 validity := .valid post } := by
  cases check : checkNewPayload earlier.config (newPayloadVersion fork) params with
  | error e =>
    rw [newPayloadStep_of_checkNewPayload_error check] at step
    cases step
  | ok result =>
  cases result with
  | error failure =>
    obtain ⟨status, reason⟩ := failure
    rw [newPayloadStep_of_checkNewPayload_invalid check] at step
    cases step
    rcases (status_of_checkNewPayload check).2 with hs | ⟨hs, -⟩ <;> rw [hs] at valid <;>
      cases valid
  | ok checked =>
  obtain ⟨parentEq, hash⟩ := header_of_checkNewPayload bellatrix json check
  refine ⟨checked, rfl, ?_⟩
  rw [newPayloadStep_of_fresh check hash new] at step
  -- Only a valid parent at the head can give a fresh valid answer.
  cases found : earlier.blocks[checked.block.header.parentHash]? with
  | none =>
    simp only [newPayloadOnParent, found, Prod.mk.injEq, Except.ok.injEq] at step
    obtain ⟨rfl, -⟩ := step
    cases valid
  | some b =>
  obtain ⟨full, pow, v⟩ := b
  cases v with
  | invalid | accepted =>
    simp only [newPayloadOnParent, found, Prod.mk.injEq, Except.ok.injEq] at step
    obtain ⟨rfl, -⟩ := step
    cases valid
  | valid pre =>
  by_cases head : checked.block.header.parentHash = earlier.forkchoice.headBlockHash
  · simp only [newPayloadOnParent, found, ite_eq_left_of_eq_true _ _ (eq_true head),
      executeOn] at step
    split at step
    · cases step
    · rename_i onChain ran
      obtain ⟨status, reason, imported⟩ := onChain
      simp only [Prod.mk.injEq, Except.ok.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      -- The imported state came from the same checked block.
      obtain ⟨_, post, rfl⟩ := (valid_iff_of_newPayloadOnChain ran).mp valid
      obtain ⟨-, other, checkedAgain, passed, -⟩ := of_newPayloadOnChain_some ran
      change checkNewPayload earlier.config _ _ = _ at checkedAgain
      rw [check, Except.ok.injEq, Except.ok.injEq] at checkedAgain
      subst other
      rw [← parentEq]
      refine ⟨pre, post, validPostState_eq_some_iff.mpr ⟨_, found, rfl⟩, passed, ?_⟩
      simp [recordExecution, recordBlock]
  · simp only [newPayloadOnParent, found, head, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at step
    obtain ⟨rfl, -⟩ := step
    cases valid

/-- A node holds each payload with a `VALID` answer before it, on the parent that it names. -/
theorem AnsweredValid.holds_payload_and_parent (bellatrix : .bellatrix ≤ fork) {node : Node}
    {payload : Consensus.ExecutionPayload preset fork}
    -- The node comes after a `VALID` answer to the payload.
    (answered : AnsweredValid node payload) :
    -- The node holds the payload, with its parent hash.
    (node.payloadTree[payload.blockHash]?).map (·.parentHash) = some payload.parentHash ∧
      -- It holds the parent too.
      (node.payloadTree[payload.parentHash]?).isSome := by
  obtain ⟨earlier, later, request, params, answer, rfl, json, new, stepped, valid, reached⟩ :=
    answered
  obtain ⟨checked, check, pre, post, parent, -, recorded⟩ :=
    stateTransition_of_fresh_valid bellatrix json new stepped valid
  obtain ⟨p, found, validity⟩ := validPostState_eq_some_iff.mp parent
  have settled : p.validity.isAccepted = false := by simp [validity, Validity.isAccepted]
  have parentLater := newPayloadStep_lookup (version := newPayloadVersion fork) (params := params)
    found settled
  rw [stepped] at parentLater
  refine ⟨?_, ?_⟩
  · rw [payloadTree_lookup, reached.lookup recorded rfl]
    exact congrArg some (header_of_checkNewPayload bellatrix json check).1
  · rw [payloadTree_lookup, reached.lookup parentLater settled]
    rfl

end EthLib.Engine.Node

namespace EthLib.Engine

open EthLib.Base
open EthLib.Consensus

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- From Gloas, a verified payload has the two hashes of the bid of its block. -/
private theorem hashes_of_verified (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} {envelope : ExecutionPayloadEnvelope preset fork}
    -- The store holds the block.
    (found : store.blocks[root]? = some block)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The store verified the payload of the block.
    (verified : (store.payloads gloas)[root]? = some envelope) :
    -- The payload has the block hash of the bid.
    envelope.payload.blockHash = (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- It has the parent hash of the bid.
      envelope.payload.parentHash =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  obtain ⟨-, held, heldFound, agrees⟩ := reachable.ofBlock_eq_ok_of_payload gloas verified
  rw [found, Option.some.injEq] at heldFound
  subst heldFound
  obtain ⟨_, -, same⟩ := ResponseEnvelope.ofBlock_eq_ok_iff.mp (agrees other)
  exact ⟨congrArg ResponseEnvelope.blockHash same, congrArg ResponseEnvelope.parentHash same⟩

/-- The anchor block has no held parent at an earlier slot. -/
private theorem ne_anchor_of_parent (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some parent)
    (low : parent.slot < block.slot) : block ≠ anchorBlock := by
  rintro rfl
  exact UInt64.not_le.mpr low (reachable.anchorSlot_le anchorSlot found)

/-- A held block at or above a block other than the anchor block is not the anchor block. -/
private theorem ne_anchor_of_isAncestor (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {top root : Root}
    {topBlock block : BeaconBlock preset fork} (topFound : store.blocks[top]? = some topBlock)
    (found : store.blocks[root]? = some block) (other : block ≠ anchorBlock)
    (descends : store.isAncestor { root := top } { root } = .ok true) : topBlock ≠ anchorBlock := by
  rintro rfl
  by_cases same : top = root
  · rw [same, found, Option.some.injEq] at topFound
    exact other topFound
  · obtain ⟨_, held, lowest, -⟩ := Store.isAncestor_parentRoot_of_ne topFound descends same
    exact ne_anchor_of_parent anchorSlot reachable held lowest rfl

/-- A finalized block other than the anchor lies on the branch of the selected head. -/
private theorem isAncestor_finalized_of_getHead_of_ne_anchor
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store) {head : ForkChoiceNode}
    -- The fork choice selects the head.
    (selected : store.getHead config = .ok head)
    -- Some leaf is viable.
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The finalized block is not the anchor.
    (other : store.blocks[store.finalizedCheckpoint.root]? ≠ some anchorBlock) :
    -- The head block is the finalized block or descends from it.
    store.isAncestor { root := head.root } { root := store.finalizedCheckpoint.root } =
      .ok true := by
  refine Store.isAncestor_finalized_of_getHead selected viable fun genesis => ?_
  -- Finality at the genesis epoch is the anchor checkpoint.
  obtain ⟨-, hashed⟩ := reachable.finalized_eq_anchor_of_epoch_le (by
    rw [genesis]
    exact UInt64.zero_le)
  obtain ⟨root, hashed', known⟩ := reachable.anchor_known
  rw [hashed, Except.ok.injEq] at hashed'
  exact other (hashed' ▸ known)

/-- Two hashes on the chain pass both state checks when the tree holds no block at zero. -/
private theorem forkchoiceUpdated_ne_error_of_mem_chainOf
    {tree : PayloadTree} {update : ForkchoiceState}
    -- No held block has the zero hash.
    (zeroFree : tree[ZERO_HASH]? = none)
    -- Whenever the tree holds the head, both hashes are on its chain.
    (both : (tree[update.headBlockHash]?).isSome →
      update.safeBlockHash ∈ chainOf tree update.headBlockHash ∧
        update.finalizedBlockHash ∈ chainOf tree update.headBlockHash)
    {transition : TransitionConfiguration} {finalized : Option Hash32} (error : EngineError) :
    -- The state checks give no error.
    forkchoiceUpdated transition tree finalized update ≠ .error error := by
  intro failed
  obtain ⟨-, _, known, -, -, -, zero | off⟩ := forkchoiceUpdated_eq_error_iff.mp failed
  all_goals obtain ⟨safeOn, finalOn⟩ := both (by simp [known])
  · -- A zero hash on the chain of the head would be a block that the tree holds.
    have heldAt {hash : Hash32} (on : hash ∈ chainOf tree update.headBlockHash) :
        hash ≠ ZERO_HASH := by
      rintro rfl
      obtain ⟨_, found⟩ := lookup_of_mem_ancestors on
      rw [zeroFree] at found
      cases found
    simp [zeroAfterTransition, heldAt safeOn, heldAt finalOn] at zero
  · exact off ⟨by simp [zeroOrOnChainOf, onChainOf_eq, safeOn],
      by simp [zeroOrOnChainOf, onChainOf_eq, finalOn]⟩

/-- From Capella to Fulu, a beacon ancestor supplies a payload on the execution chain. -/
private theorem payloadHash_mem_chainOf
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {tree : PayloadTree} {root : Root} {block : BeaconBlock preset fork}
    -- The store holds the ancestor.
    (found : store.blocks[root]? = some block)
    -- The ancestor is not the anchor.
    (other : block ≠ anchorBlock) {top : Root} {post : BeaconState preset fork}
    -- The store holds the state at the top of the branch.
    (stored : store.blockStates[top]? = some post)
    -- The block at the top is the ancestor itself or descends from it.
    (descends : store.isAncestor { root := top } { root } = .ok true)
    -- The execution layer records the parent hash of each payload above the anchor.
    (held : ∀ (ancestor : Root) (b : BeaconBlock preset fork),
      store.isAncestor { root := top } { root := ancestor } = .ok true →
      store.blocks[ancestor]? = some b → b ≠ anchorBlock →
      (tree[(b.body.executionPayload range).blockHash]?).map (·.parentHash) =
        some (b.body.executionPayload range).parentHash) :
    -- The execution chain from the latest header at the top contains the ancestor's payload.
    (block.body.executionPayload range).blockHash ∈
      chainOf tree (post.latestExecutionPayloadHeader range).blockHash := by
  obtain ⟨topBlock, topFound⟩ := reachable.known_of_blockState stored
  induction rank : topBlock.slot.toNat using Nat.strong_induction_on
      generalizing top topBlock post with
  | _ rank ih =>
  have topOther := ne_anchor_of_isAncestor anchorSlot reachable topFound found other descends
  obtain ⟨latest, parentState, parentStored, extendsParent⟩ :=
    reachable.blockState_payloadHashes capella topFound stored topOther
  rw [latest]
  obtain ⟨known, knownFound, names⟩ := Option.map_eq_some_iff.mp
    (held top topBlock (Store.isAncestor_self topFound) topFound topOther)
  by_cases same : top = root
  · subst top
    rw [topFound, Option.some.injEq] at found
    subst block
    exact mem_chainOf_self knownFound
  obtain ⟨parent, parentFound, low, below⟩ :=
    Store.isAncestor_parentRoot_of_ne topFound descends same
  refine mem_chainOf_of_parent knownFound ?_
  rw [names, extendsParent]
  exact ih parent.slot.toNat (rank ▸ UInt64.lt_iff_toNat_lt.mp low) parentStored below
    (fun ancestor b d => held ancestor b (Store.isAncestor_of_parent topFound parentFound low d))
    parent parentFound rfl

/-- From Capella to Fulu, the state checks give no error to the update of a proposer.

The checks can still answer `SYNCING` or `INVALID`, or skip an update below the finalized block. -/
theorem forkchoiceUpdated_ne_error_of_prepareExecutionPayload
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The proposer advances it to the slot of the proposal.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The safe and the finalized block are the head block or ancestors of it.
    (below : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.isAncestor { root := head.root } { root } = .ok true)
    -- Neither the safe nor the finalized block is the anchor.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The store supplies the safe hash.
    (safeRead : store.executionBlockHashAt safeRoot range.1 = .ok safe)
    -- The store supplies the finalized hash.
    (finalRead : store.getFinalizedExecutionBlockHash range.1 = .ok final)
    {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares the update with those hashes.
    (prepared : prepareExecutionPayload config state range safe final feeRecipient powChain =
      .ok (some (update, attributes)))
    {tree : PayloadTree}
    -- If it holds the head, the execution layer records each payload above the anchor on its path.
    --
    -- Each record gives the parent hash of the payload.
    (held : (tree[update.headBlockHash]?).isSome →
      ∀ (root : Root) (b : BeaconBlock preset fork),
      store.isAncestor { root := head.root } { root } = .ok true →
      store.blocks[root]? = some b → b ≠ anchorBlock →
      (tree[(b.body.executionPayload range).blockHash]?).map (·.parentHash) =
        some (b.body.executionPayload range).parentHash)
    -- The execution layer holds no block at the zero hash, a Keccak-256 preimage of zero.
    (zeroFree : tree[ZERO_HASH]? = none)
    {transition : TransitionConfiguration} {finalized : Option Hash32} (error : EngineError) :
    -- The state checks give no error.
    forkchoiceUpdated transition tree finalized update ≠ .error error := by
  have headed := headBlockHash_of_prepareExecutionPayload (.inl capella) advanced prepared
  obtain ⟨-, rfl, rfl, -⟩ := prepareExecutionPayload_eq_ok_some prepared
  refine forkchoiceUpdated_ne_error_of_mem_chainOf zeroFree (fun known => ?_) error
  have one {root : Root} {hash : Hash32}
      (among : root ∈ [safeRoot, store.finalizedCheckpoint.root])
      (read : store.executionBlockHashAt root range.1 = .ok hash) :
      hash ∈ chainOf tree update.headBlockHash := by
    obtain ⟨block, found⟩ := Store.held_of_isAncestor (below root among)
    have before : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt range.2
    simp only [Store.executionBlockHashAt, Store.block_ok_iff.mpr found, before, bind, Except.bind,
      pure, Except.pure, ↓reduceDIte, Except.ok.injEq] at read
    rw [← read, headed]
    exact payloadHash_mem_chainOf capella reachable anchorSlot found
      (fun same => pastAnchor root among (same ▸ found)) stored (below root among) (held known)
  exact ⟨one (by simp) safeRead, one (by simp) finalRead⟩

/-- From Capella to Fulu, the state checks give no error to a proposer on its selected head.

The fork choice gives the ancestry of the finalized block; that of the safe block is assumed. -/
theorem forkchoiceUpdated_ne_error_of_getHead_of_lt_gloas
    -- The fork is Capella or later, and before Gloas.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    -- The fork choice selects the head.
    (selected : store.getHead config = .ok head)
    -- Some leaf is viable.
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The proposer advances it to the slot of the proposal.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The safe block is the head block or an ancestor of it.
    (safeBelow : store.isAncestor { root := head.root } { root := safeRoot } = .ok true)
    -- Neither the safe nor the finalized block is the anchor.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The store supplies the safe hash.
    (safeRead : store.executionBlockHashAt safeRoot range.1 = .ok safe)
    -- The store supplies the finalized hash.
    (finalRead : store.getFinalizedExecutionBlockHash range.1 = .ok final)
    {feeRecipient : ExecutionAddress} {powChain : List PowBlock}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares the update with those hashes.
    (prepared : prepareExecutionPayload config state range safe final feeRecipient powChain =
      .ok (some (update, attributes)))
    {tree : PayloadTree}
    -- If it holds the head, the execution layer records each payload above the anchor on its path.
    --
    -- Each record gives the parent hash of the payload.
    (held : (tree[update.headBlockHash]?).isSome →
      ∀ (root : Root) (b : BeaconBlock preset fork),
      store.isAncestor { root := head.root } { root } = .ok true →
      store.blocks[root]? = some b → b ≠ anchorBlock →
      (tree[(b.body.executionPayload range).blockHash]?).map (·.parentHash) =
        some (b.body.executionPayload range).parentHash)
    -- The execution layer holds no block at the zero hash, a Keccak-256 preimage of zero.
    (zeroFree : tree[ZERO_HASH]? = none)
    {transition : TransitionConfiguration} {finalized : Option Hash32} (error : EngineError) :
    -- The state checks give no error.
    forkchoiceUpdated transition tree finalized update ≠ .error error := by
  refine forkchoiceUpdated_ne_error_of_prepareExecutionPayload capella reachable anchorSlot stored
    advanced (fun root among => ?_) pastAnchor safeRead finalRead prepared held zeroFree error
  rcases List.mem_pair.mp among with rfl | rfl
  · exact safeBelow
  exact isAncestor_finalized_of_getHead_of_ne_anchor reachable selected viable (pastAnchor _ among)

/-- From Gloas, the payload that a block builds on is on the chain of what a descendant builds on.

The two may also be one payload, which the tree need not hold. -/
private theorem parentBlockHash_mem_chainOf (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {tree : PayloadTree} {root : Root} {block : BeaconBlock preset fork}
    -- The store holds the block at `root`.
    (found : store.blocks[root]? = some block)
    -- It is not the anchor block.
    (other : block ≠ anchorBlock) {top : Root} {topBlock : BeaconBlock preset fork}
    -- The store holds the block at `top`.
    (topFound : store.blocks[top]? = some topBlock)
    -- That block is the block at `root` or descends from it.
    (descends : store.isAncestor { root := top } { root } = .ok true)
    -- The tree holds each verified payload of that block or its ancestors, on its parent.
    (held : ∀ (ancestor : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      store.isAncestor { root := top } { root := ancestor } = .ok true →
      (store.payloads gloas)[ancestor]? = some envelope →
        (tree[envelope.payload.blockHash]?).map (·.parentHash) = some envelope.payload.parentHash ∧
          (tree[envelope.payload.parentHash]?).isSome) :
    -- Both blocks build on one payload.
    (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (topBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∨
      -- Or what the block at `root` builds on is on the chain of what the block at `top` builds on.
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
        chainOf tree (topBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  induction rank : topBlock.slot.toNat using Nat.strong_induction_on generalizing top topBlock with
  | _ rank ih =>
  by_cases same : top = root
  · subst same
    rw [topFound, Option.some.injEq] at found
    exact .inl (by rw [found])
  obtain ⟨parent, parentFound, low, below⟩ :=
    Store.isAncestor_parentRoot_of_ne topFound descends same
  -- The anchor block has no held parent, so neither block is the anchor block.
  have topOther := ne_anchor_of_parent anchorSlot reachable parentFound low
  have parentOther := ne_anchor_of_isAncestor anchorSlot reachable parentFound found other below
  -- The ancestors of the parent are ancestors of the block.
  have up {ancestor : Root} (lowerDescends : store.isAncestor { root := topBlock.parentRoot }
      { root := ancestor } = .ok true) : store.isAncestor { root := top } { root := ancestor } =
      .ok true :=
    Store.isAncestor_of_parent topFound parentFound low lowerDescends
  have lower := ih parent.slot.toNat (rank ▸ UInt64.lt_iff_toNat_lt.mp low) parentFound below
    (fun ancestor envelope d => held ancestor envelope (up d)) rfl
  -- The bid builds on one of the two hashes of the bid of the parent.
  obtain ⟨_, -, -, produced⟩ := reachable.blockStatesFromParents topFound
  obtain ⟨pre, _, _, _, -, message, preFound, transitioned⟩ := produced topOther
  have builds := Store.bidParentHash_of_stateTransition gloas
    ⟨.inr (reachable.blockState_latestBlockHash parentFound preFound parentOther gloas),
      .inl (congrArg (·.blockHash) (reachable.blockState_latestBid parentFound preFound parentOther
        gloas))⟩
    transitioned
  rw [message] at builds
  rcases builds with full | empty
  · -- On a full parent, the store verified the payload of the parent, so the tree holds it.
    obtain known | ⟨parent', parentFound', verified⟩ :=
      reachable.anchor_or_parentVerified gloas top topBlock topFound
    · exact absurd known topOther
    rw [parentFound, Option.some.injEq] at parentFound'
    subst parentFound'
    have verified := verified ((Store.parentPayloadStatus_eq_full_iff gloas).mpr full)
    rw [Store.isPayloadVerified, Std.TreeMap.contains_eq_isSome_getElem?,
      Option.isSome_iff_exists] at verified
    obtain ⟨envelope, envelopeFound⟩ := verified
    obtain ⟨hash, parentHash⟩ := hashes_of_verified gloas reachable parentFound parentOther
      envelopeFound
    obtain ⟨names, baseFound⟩ :=
      held _ _ (up (Store.isAncestor_self (node := { root := _ }) parentFound)) envelopeFound
    obtain ⟨known, knownFound, names⟩ := Option.map_eq_some_iff.mp names
    obtain ⟨base, baseFound⟩ := Option.isSome_iff_exists.mp baseFound
    rw [hash] at knownFound
    rw [parentHash] at names baseFound
    refine .inr ?_
    rw [full]
    refine mem_chainOf_of_parent knownFound ?_
    rw [names]
    rcases lower with same | mem
    · rw [same]
      exact mem_chainOf_self baseFound
    · exact mem
  · rw [empty]
    exact lower

/-- From Gloas, the state checks of a forkchoice update give no error to the update of a proposer.

The execution layer holds the verified payloads of the branch, and no block at the zero hash.

The checks can still answer `SYNCING` or `INVALID`, or skip an update below the finalized block. -/
theorem forkchoiceUpdated_ne_error_of_prepareExecutionPayloadGloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    {tree : PayloadTree}
    -- The execution layer holds each verified payload of the head block or its ancestors.
    --
    -- It also holds the parent of each, which a `VALID` answer to the payload gives.
    (held : ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      store.isAncestor { root := head.root } { root } = .ok true →
      (store.payloads gloas)[root]? = some envelope →
        (tree[envelope.payload.blockHash]?).map (·.parentHash) = some envelope.payload.parentHash ∧
          (tree[envelope.payload.parentHash]?).isSome)
    -- The execution layer holds no block at the zero hash, a Keccak-256 preimage of zero.
    (zeroFree : tree[ZERO_HASH]? = none)
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The state of the proposer is that state after the empty slots up to its slot.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The safe and the finalized block are the head block or ancestors of it.
    (below : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.isAncestor { root := head.root } { root } = .ok true)
    -- Neither block is the anchor block.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The safe hash is the one that the store reads for the safe block.
    (safeRead : store.executionBlockHashAt safeRoot (Nat.le_trans (by decide) gloas) = .ok safe)
    -- The finalized hash is that of the finalized block of the store.
    (finalRead : store.getFinalizedExecutionBlockHash (Nat.le_trans (by decide) gloas) = .ok final)
    {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares `update`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe final
      feeRecipient targetGasLimit = .ok (update, attributes))
    {transition : TransitionConfiguration} {finalized : Option Hash32} (error : EngineError) :
    -- The checks of the update give no error.
    forkchoiceUpdated transition tree finalized update ≠ .error error := by
  obtain ⟨headBlock, headFound⟩ := reachable.known_of_blockState stored
  obtain ⟨base, withdrawals, parented, rfl, rfl, -⟩ := prepareExecutionPayloadGloas_eq_ok prepared
  have kept := processSlots_latestBid advanced
  -- A block below the head, other than the anchor block, builds on the chain of the head.
  have onChain {root : Root} {block : BeaconBlock preset fork}
      (descends : store.isAncestor { root := head.root } { root } = .ok true)
      (found : store.blocks[root]? = some block) (other : block ≠ anchorBlock) :
      (tree[update.headBlockHash]?).isSome →
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
          chainOf tree update.headBlockHash := by
    intro headHeld
    -- A held anchor block has no held parent, so the head block is another block.
    have headOther := ne_anchor_of_isAncestor anchorSlot reachable headFound found other descends
    have bid := reachable.blockState_latestBid headFound stored headOther gloas
    have chain := parentBlockHash_mem_chainOf gloas reachable anchorSlot found other headFound
      descends held
    have whole {hash : Hash32} (heldHash : (tree[hash]?).isSome)
        (is : hash = (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∈
          chainOf tree hash := by
      subst is
      rcases chain with same | mem
      · obtain ⟨p, known⟩ := Option.isSome_iff_exists.mp heldHash
        rw [same]
        exact mem_chainOf_self known
      · exact mem
    rcases payloadParentGloas_eq_ok parented with
      ⟨-, headIs, envelope, envelopeFound, -⟩ | ⟨-, headIs, -⟩
    · obtain ⟨hash, parentHash⟩ := hashes_of_verified gloas reachable headFound headOther
        envelopeFound
      obtain ⟨names, parentFound⟩ :=
        held _ _ (Store.isAncestor_self (node := { root := head.root }) headFound) envelopeFound
      obtain ⟨known, knownFound, names⟩ := Option.map_eq_some_iff.mp names
      rw [headIs, kept.2, bid, ← hash]
      refine mem_chainOf_of_parent knownFound ?_
      rw [names]
      exact whole parentFound parentHash
    · refine whole headHeld ?_
      rw [headIs, kept.2, bid]
  have both : (tree[update.headBlockHash]?).isSome →
      update.safeBlockHash ∈ chainOf tree update.headBlockHash ∧
        update.finalizedBlockHash ∈ chainOf tree update.headBlockHash := by
    intro headHeld
    have one {root : Root} {hash : Hash32}
        (among : root ∈ [safeRoot, store.finalizedCheckpoint.root])
        (read : store.executionBlockHashAt root (Nat.le_trans (by decide) gloas) = .ok hash) :
        hash ∈ chainOf tree update.headBlockHash := by
      obtain ⟨block, found⟩ := Store.held_of_isAncestor (below root among)
      simp only [Store.executionBlockHashAt, Store.block_ok_iff.mpr found, gloas, bind, Except.bind,
        pure, Except.pure, ↓reduceDIte, Except.ok.injEq] at read
      subst read
      exact onChain (below root among) found
        (fun same => pastAnchor root among (same ▸ found)) headHeld
    exact ⟨one (by simp) safeRead, one (by simp) finalRead⟩
  exact forkchoiceUpdated_ne_error_of_mem_chainOf zeroFree both error

/-- From Gloas, the state checks give no error to the update of a proposer on the head it selects.

The fork choice gives the ancestry of the finalized block; that of the safe block is assumed. -/
theorem forkchoiceUpdated_ne_error_of_getHead
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {head : ForkChoiceNode} {post state : BeaconState preset fork} {slot : Slot}
    {tree : PayloadTree}
    -- The execution layer holds each verified payload of the head block or its ancestors.
    --
    -- It also holds the parent of each, which a `VALID` answer to the payload gives.
    (held : ∀ (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
      store.isAncestor { root := head.root } { root } = .ok true →
      (store.payloads gloas)[root]? = some envelope →
        (tree[envelope.payload.blockHash]?).map (·.parentHash) = some envelope.payload.parentHash ∧
          (tree[envelope.payload.parentHash]?).isSome)
    -- The execution layer holds no block at the zero hash, a Keccak-256 preimage of zero.
    (zeroFree : tree[ZERO_HASH]? = none)
    -- The store holds the state of the head block.
    (stored : store.blockStates[head.root]? = some post)
    -- The state of the proposer is that state after the empty slots up to its slot.
    (advanced : processSlots config checks post slot = .ok state)
    {safeRoot : Root} {safe final : Hash32}
    -- The fork choice selects the head.
    (selected : store.getHead config = .ok head)
    -- Some leaf is viable.
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The safe block is the head block or an ancestor of it.
    (safeBelow : store.isAncestor { root := head.root } { root := safeRoot } = .ok true)
    -- Neither block is the anchor block.
    (pastAnchor : ∀ root ∈ [safeRoot, store.finalizedCheckpoint.root],
      store.blocks[root]? ≠ some anchorBlock)
    -- The safe hash is the one that the store reads for the safe block.
    (safeRead : store.executionBlockHashAt safeRoot (Nat.le_trans (by decide) gloas) = .ok safe)
    -- The finalized hash is that of the finalized block of the store.
    (finalRead : store.getFinalizedExecutionBlockHash (Nat.le_trans (by decide) gloas) = .ok final)
    {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The proposer prepares `update`.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe final
      feeRecipient targetGasLimit = .ok (update, attributes))
    {transition : TransitionConfiguration} {finalized : Option Hash32} (error : EngineError) :
    -- The checks of the update give no error.
    forkchoiceUpdated transition tree finalized update ≠ .error error := by
  refine forkchoiceUpdated_ne_error_of_prepareExecutionPayloadGloas gloas reachable anchorSlot held
    zeroFree stored advanced (fun root among => ?_) pastAnchor safeRead finalRead prepared error
  rcases List.mem_pair.mp among with rfl | rfl
  · exact safeBelow
  exact isAncestor_finalized_of_getHead_of_ne_anchor reachable selected viable (pastAnchor _ among)

end EthLib.Engine
