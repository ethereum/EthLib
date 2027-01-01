module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Gossip.Payload

/-!
# Proofs: delivery of a Gloas payload envelope from gossip

A store imports an envelope that gossip accepted against the same non-anchor block and state.

The payload data must be available and the execution engine must accept the payload.

So an up-to-date honest peer, a delay after an honest peer accepted it, stores the message.

Or else a search names a root where the stores of the two peers hold different blocks.

Source: [EIP-7732, p2p changes][p2p] (the envelope topic) and [fork choice changes][fc].

[p2p]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#p2p-changes
[fc]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {gloas : .glamsterdam ≤ fork}

/-- From Gloas, a store imports an envelope that gossip accepted against the same block and state.

The data check and the execution engine must pass, and the block must not be the anchor block. -/
theorem Store.Reachable.onExecutionPayloadEnvelope_of_accept {store gossipStore : Store preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reached : Store.Reachable config anchorState anchorBlock store)
    {signed : SignedExecutionPayloadEnvelope preset fork} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork}
    -- The store holds `block` at the block root of the envelope.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds `state` at that root.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- That block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The store that ran the gossip checks holds the same block at that root.
    (gossipKnown : gossipStore.blocks[signed.message.beaconBlockRoot]? = some block)
    -- It holds the same state at that root.
    (gossipHeld : gossipStore.blockStates[signed.message.beaconBlockRoot]? = some state)
    {seen : Seen} {blockHashOf : BlockHashOf preset fork}
    -- Its gossip checks accept the envelope, with any seen keys and block hash check.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen gossipStore gloas
      signed = .ok .accept)
    -- The data of the payload is available against the bid of the block.
    (data : Store.validatePayloadData config sources signed.message.beaconBlockRoot
      (block.body.signedExecutionPayloadBid gloas).message = .ok ())
    -- The execution engine accepts the payload with the commitments of that bid.
    (engine : sources.engine.verifyAndNotifyNewPayload
      (signed.message.newPayloadRequest
        (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data
        (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.size_le_limit)
      = .ok true) :
    -- The handler keeps the message of the envelope at its root, and changes nothing else.
    store.onExecutionPayloadEnvelope config checks sources gloas signed =
      .ok { store with payloads := fun _ =>
        (store.payloads gloas).insert signed.message.beaconBlockRoot signed.message } := by
  have bid := reached.blockState_latestBid known held other gloas
  -- The gossip checks match the import against the block and its bid.
  obtain ⟨gossipBlock, gossipState, gossipBlockOk, gossipStateOk, signature, parent, builder, mix,
    gas, hash, requests, atSlot, prev, time, withdrawals⟩ :=
    validateExecutionPayloadEnvelope_checks_of_accept accepted
  rw [gossipKnown, Option.some.injEq] at gossipBlockOk
  rw [gossipHeld, Option.some.injEq] at gossipStateOk
  subst gossipBlock gossipState
  -- The state holds the header of the block, which gives the remaining checks.
  obtain ⟨slot, rooted, bodyRoot, body, header⟩ := reached.blockState_header known held other
  have verified : verifyExecutionPayloadEnvelope config checks sources.engine state gloas signed =
      .ok () := by
    apply verifyExecutionPayloadEnvelope_ok_iff.mpr
    dsimp only
    rw [bid]
    refine ⟨signature, ⟨_, rooted, ?_⟩, ?_, builder, mix, gas, hash, requests,
      atSlot.trans slot.symm, prev, by rwa [slot], withdrawals, _, engine⟩
    · rw [header]
      exact (BeaconBlock.hashTreeRoot_header body).trans (reached.root known)
    · rwa [header]
  exact Store.onExecutionPayloadEnvelope_of_ok held (by rwa [bid]) verified

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open EthLib.Base EthLib.Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {gloas : .glamsterdam ≤ fork} {anchor : Store preset fork}

/-- From Gloas, an up-to-date honest peer stores an envelope that an honest peer accepted.

The receiver is at least one delay past the sender's event and past stabilization.

It holds the envelope's block, other than the anchor block, and data and engine pass.

Then it stores the message, or the sender's and receiver's stores hold different blocks at a root.
-/
theorem Execution.payloads_getElem?_of_partiallySynchronous {GST Δ : ℕ}
    -- The execution is synchronous from `GST` on, with delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- The anchor state and block build the common starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The sender is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The receiver is honest.
    (receiver : u ∈ J)
    -- The sender starts from the anchor store.
    (startSender : e.start v = anchor)
    -- The receiver starts from it too.
    (startReceiver : e.start u = anchor)
    {i k : ℕ} {signed : SignedExecutionPayloadEnvelope preset fork}
    -- The sender observes the signed envelope after `i` events, so synchrony delivers it.
    (seenAt : .envelope gloas signed ∈ (e.world i).view v)
    {seen : Seen} {blockHashOf : BlockHashOf preset fork}
    -- The sender's gossip checks accept it, which supplies the checks of the import.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen
      ((e.world i).state v) gloas signed = .ok .accept)
    -- The receiver's event comes at least `Δ` after both the sender's event and `GST`.
    (late : max (e.world i).time GST + Δ ≤ (e.world k).time)
    -- The receiver's store is up to date with its view.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    {block : BeaconBlock preset fork}
    -- The receiver holds the block that the envelope names.
    (known : ((e.world k).state u).blocks[signed.message.beaconBlockRoot]? = some block)
    -- That block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- The data of the payload is available against the bid of the block.
    (data : Store.validatePayloadData config sources signed.message.beaconBlockRoot
      (block.body.signedExecutionPayloadBid gloas).message = .ok ())
    -- The execution engine accepts the payload with the commitments of that bid.
    (engine : sources.engine.verifyAndNotifyNewPayload
      (signed.message.newPayloadRequest
        (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data
        (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.size_le_limit)
      = .ok true) :
    -- The receiver stores the message of the envelope at the root of its block.
    (((e.world k).state u).payloads gloas)[signed.message.beaconBlockRoot]? =
        some signed.message ∨
      -- Or a search over one root names different blocks in the stores of the two peers.
      ∃ root collision, Store.findBlockCollision ((e.world i).state v) ((e.world k).state u)
        [root] = some collision := by
  by_cases oneBlock : ∀ (r : Root) left right, ((e.world i).state v).blocks[r]? = some left →
      ((e.world k).state u).blocks[r]? = some right → left = right
  swap
  · -- Otherwise a search over a shared root finds two different blocks.
    push Not at oneBlock
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := oneBlock
    exact .inr ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩
  left
  have reached := e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) k
  obtain ⟨post, stored, -⟩ := reached.blockStatesFromParents known
  -- The sender holds the same block and the same state as the receiver.
  obtain ⟨senderBlock, senderState, atSender, heldOk, -⟩ :=
    validateExecutionPayloadEnvelope_checks_of_accept accepted
  obtain rfl := oneBlock _ _ _ atSender known
  obtain rfl := e.blockStates_eq anchored startSender startReceiver oneBlock heldOk stored
  -- The receiver's handler then accepts the envelope.
  have handled := reached.onExecutionPayloadEnvelope_of_accept known stored other atSender heldOk
    accepted data engine
  have ordered : i ≤ k := by
    by_contra! after
    have time := e.monotone_time after.le
    change (e.world k).time ≤ (e.world i).time at time
    have positive := sync.1
    omega
  -- Synchrony puts the envelope in the receiver's view, and its store is up to date.
  have delivered := sync.2.2 i k ordered v honest u receiver _ seenAt late
  have stable := ready.2 _ (.envelope delivered handled)
  have lookup := congrArg (fun s : Store preset fork =>
    (s.payloads gloas)[signed.message.beaconBlockRoot]?) stable
  simpa only [getElem?_insert_root, ite_true] using lookup.symm

end EthLib.Consensus.Models.Network
