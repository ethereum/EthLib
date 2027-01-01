module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Gossip.Payload

/-!
# Proofs: delivery of a Gloas payload envelope from gossip

An honest peer accepts an envelope on its topic.

At least one delay after that and after stabilization, an up-to-date peer holds its block.

That peer stores the envelope when the payload data is available and the engine accepts it.

Unless the stores of the two peers hold different blocks at one root, as a search names.

Source: [EIP-7732][e7732] (the envelope topic and the fork choice handler of envelopes).

[e7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md
-/

public section

namespace EthLib.Consensus.Models.Network

open EthLib.Base EthLib.Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {gloas : .glamsterdam ≤ fork} {anchor : Store preset fork}

/-- A peer that holds a block other than the anchor block is honest, since others never move. -/
private theorem honest_of_non_anchor {w : ValidatorIndex} {m : ℕ} {root : Root}
    {block : BeaconBlock preset fork}
    -- The anchor state and block build the starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The peer starts at that anchor store.
    (start : e.start w = anchor)
    -- The peer holds the block after `m` events.
    (found : ((e.world m).state w).blocks[root]? = some block)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock) : w ∈ J := by
  induction m with
  | zero =>
    obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps anchored
    have initial : (e.world 0).state w = anchor := start
    rw [initial, blocks, getElem?_insert_root] at found
    split at found <;> simp [Ne.symm other] at found
  | succ m ih =>
    rcases e.state_succ m w with same | ⟨honest, -⟩
    · exact ih (same ▸ found)
    · exact honest

/-- From Gloas, a late up-to-date peer stores a gossip-accepted envelope when data and engine pass.

The peer holds the block of the envelope, other than the anchor block.

Otherwise a search names a root where the stores of the two peers hold different blocks. -/
theorem Execution.payloads_getElem?_of_partiallySynchronous {GST Δ : ℕ}
    -- The execution is synchronous from `GST` on, with delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- The anchor state and block build the common starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The sender is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- The sender starts from the anchor store.
    (startSender : e.start v = anchor)
    -- The receiver starts from it too.
    (startReceiver : e.start u = anchor)
    {i k : ℕ} {signed : SignedExecutionPayloadEnvelope preset fork}
    -- The sender observes the signed envelope after `i` events.
    (seenAt : .envelope gloas signed ∈ (e.world i).view v)
    {seen : Seen} {blockHashOf : BlockHashOf preset fork}
    -- The sender's gossip checks accept the envelope, with any seen keys and block hash check.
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
  have receiver : u ∈ J := honest_of_non_anchor anchored startReceiver known other
  have reached := e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) k
  obtain ⟨post, stored, -⟩ := reached.blockStatesFromParents known
  have bid := reached.blockState_latestBid known stored other gloas
  -- The sender holds a block and its state, and its gossip checks cover the import but the engine.
  obtain ⟨senderBlock, held, atSender, heldOk, signature, parent, builder, mix, gas, hash, requests,
    atSlot, prev, time, withdrawals⟩ := validateExecutionPayloadEnvelope_checks_of_accept accepted
  -- Both stores hold the same block and state at the root.
  obtain rfl := oneBlock _ _ _ atSender known
  obtain rfl := e.blockStates_eq anchored startSender startReceiver oneBlock heldOk stored
  obtain ⟨slot, rooted, bodyRoot, body, header⟩ := reached.blockState_header known stored other
  have verified : verifyExecutionPayloadEnvelope config checks sources.engine held gloas signed =
      .ok () := by
    apply verifyExecutionPayloadEnvelope_ok_iff.mpr
    dsimp only
    rw [bid]
    refine ⟨signature, ⟨_, rooted, ?_⟩, ?_, builder, mix, gas, hash, requests,
      atSlot.trans slot.symm, prev, by rwa [slot], withdrawals, _, engine⟩
    · rw [header]
      exact (BeaconBlock.hashTreeRoot_header body).trans (reached.root known)
    · rwa [header]
  have handled := Store.onExecutionPayloadEnvelope_of_ok stored (by rwa [bid]) verified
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
