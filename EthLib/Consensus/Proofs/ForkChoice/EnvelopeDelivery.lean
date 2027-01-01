module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Gossip.Payload
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# Proofs: when an up-to-date peer stores a Gloas payload envelope from gossip

An honest peer accepts an envelope on its topic, and one delay past stabilization later an
up-to-date peer holds the block of the envelope.

That peer stores the message of the envelope exactly when the data of the payload is available and
the execution engine accepts the payload, or two honest stores collide.

Source: [EIP-7732][e7732] (the envelope topic and the fork choice handler of envelopes).

[e7732]: https://eips.ethereum.org/EIPS/eip-7732
-/

public section

namespace EthLib.Consensus.Models.Network

open EthLib.Base EthLib.Networking.Gossip EthLib.Networking.Gossip.ValidationResult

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

/-- A stored payload message was kept by an earlier step of the envelope handler. -/
private theorem imported_message {u : ValidatorIndex} {k : ℕ}
    {message : ExecutionPayloadEnvelope preset fork}
    -- The anchor state and block build the starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The peer starts at that anchor store.
    (start : e.start u = anchor)
    -- The peer stores the message after `k` events.
    (kept : (((e.world k).state u).payloads gloas)[message.beaconBlockRoot]? = some message) :
    -- At an earlier event `j`, the handler accepted a signed envelope carrying that message.
    ∃ j < k, ∃ signed : SignedExecutionPayloadEnvelope preset fork, ∃ after,
      signed.message = message ∧
      ((e.world j).state u).onExecutionPayloadEnvelope config checks sources gloas signed =
        .ok after := by
  induction k with
  | zero =>
    change ((e.start u).payloads gloas)[message.beaconBlockRoot]? = some message at kept
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields anchored
    simp [start, (fields gloas).2.1] at kept
  | succ k ih =>
    by_cases old : (((e.world k).state u).payloads gloas)[message.beaconBlockRoot]? = some message
    · obtain ⟨j, lt, rest⟩ := ih old
      exact ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    -- A step that keeps the payloads cannot store a new message.
    have unchanged {s t : Store preset fork} (same : t.payloads gloas = s.payloads gloas)
        (before : s = (e.world k).state u) (now : t = (e.world (k + 1)).state u) : False := by
      subst s t
      exact old (same ▸ kept)
    rcases e.state_succ k u with same | ⟨_, moved⟩
    · exact (old (same ▸ kept)).elim
    cases moved with
    | tick _ _ h => exact (unchanged (Store.onTick_payloads h gloas) rfl rfl).elim
    | block _ h => exact (unchanged (Store.onBlock_payloads h gloas) rfl rfl).elim
    | blockAttestation _ _ _ _ h =>
      exact (unchanged (Store.onAttestation_payloads h gloas) rfl rfl).elim
    | blockAttesterSlashing _ _ _ _ h =>
      exact (unchanged (Store.onAttesterSlashing_payloads h gloas) rfl rfl).elim
    | attestation _ h => exact (unchanged (Store.onAttestation_payloads h gloas) rfl rfl).elim
    | attesterSlashing _ h =>
      exact (unchanged (Store.onAttesterSlashing_payloads h gloas) rfl rfl).elim
    | payloadAttestation _ h =>
      obtain ⟨_, _, same⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes h
      exact (unchanged (by rw [same]) rfl rfl).elim
    | @envelope _ signed _ h =>
      obtain ⟨_, -, -, -, eq⟩ := Store.onExecutionPayloadEnvelope_ok h
      rw [eq] at kept
      simp only [getElem?_insert_root] at kept
      split at kept
      · exact ⟨k, Nat.lt_succ_self _, signed, _, by simpa using kept, h⟩
      · exact (old kept).elim

/-- Gossip acceptance of an envelope gives the checks of its import other than the engine. -/
private theorem gossip_checks {seen : Seen} {blockHashOf : BlockHashOf preset fork}
    {store : Store preset fork} {signed : SignedExecutionPayloadEnvelope preset fork}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block that the envelope names.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds the state after that block.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The gossip checks accept the envelope.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      .ok .accept) :
    -- The name `bid` stands for the bid of the block.
    let bid := (block.body.signedExecutionPayloadBid gloas).message
    -- The signature is valid in the state, and the envelope names the parent of the block.
    verifyExecutionPayloadEnvelopeSignature config checks state gloas signed = .ok true ∧
      signed.message.parentBeaconBlockRoot = block.parentRoot ∧
      -- The envelope agrees with the bid on the builder, the RANDAO mix and the gas limit.
      signed.message.builderIndex = bid.builderIndex ∧
      signed.message.payload.prevRandao = bid.prevRandao ∧
      signed.message.payload.gasLimit = bid.gasLimit ∧
      -- It also agrees on the block hash and the root of the requests.
      signed.message.payload.blockHash = bid.blockHash ∧
      Serialization.Ssz.SszType.hashTreeRoot signed.message.executionRequests =
        .ok bid.executionRequestsRoot ∧
      -- The payload is for the slot of the block and extends the latest block hash of the state.
      signed.message.payload.slotNumber gloas = block.slot ∧
      signed.message.payload.parentHash = state.latestBlockHash gloas ∧
      -- The payload has the time of the slot of the block.
      computeTimeAtSlot config state.genesisTime block.slot = .ok signed.message.payload.timestamp ∧
      -- Its withdrawals have the root of those that the state expects.
      ∃ root, Serialization.Ssz.SszType.hashTreeRoot
          (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok root ∧
        Serialization.Ssz.SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) =
          .ok root := by
  unfold validateExecutionPayloadEnvelope at accepted
  simp only [known, held, andThenM_eq_ok_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    beq_iff_eq, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨-, -, -, -, slot, parent, builder, mix, gas, hash, _, rooted, rfl, -, -, -, -, -, prev,
    _, timed, rfl, -, _, withdrawn, _, expected, rfl, -, _, signature, rfl⟩ := accepted
  exact ⟨signature, parent, builder, mix, gas, hash, rooted, slot.symm, prev, timed, _, withdrawn,
    expected⟩

/-- From Gloas, an up-to-date peer stores a gossip-accepted envelope exactly when data and engine
pass, or two honest stores collide. -/
theorem Execution.payloads_getElem?_of_gossip_iff {GST Δ : ℕ}
    -- The execution is synchronous from `GST` on, with delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- The anchor state and block build the common starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The sender is honest.
    {v u : ValidatorIndex} (honest : v ∈ J)
    -- Both peers start from the anchor store.
    (startSender : e.start v = anchor) (startReceiver : e.start u = anchor)
    {i k : ℕ} {signed : SignedExecutionPayloadEnvelope preset fork}
    -- The sender observes the signed envelope after `i` events.
    (seenAt : .envelope gloas signed ∈ (e.world i).view v)
    -- The sender's gossip checks accept the envelope, with any seen keys and block hash check.
    {seen : Seen} {blockHashOf : BlockHashOf preset fork}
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
    (other : block ≠ anchorBlock) :
    -- The receiver stores the message of the envelope at the root of its block exactly when ...
    ((((e.world k).state u).payloads gloas)[signed.message.beaconBlockRoot]? =
        some signed.message ↔
      -- ... the data of the payload is available against the bid of the block ...
      Store.validatePayloadData config sources signed.message.beaconBlockRoot
          (block.body.signedExecutionPayloadBid gloas).message = .ok () ∧
        -- ... and the execution engine accepts the payload with the commitments of that bid.
        sources.engine.verifyAndNotifyNewPayload
          (signed.message.newPayloadRequest
            (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data
            (block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.size_le_limit)
          = .ok true) ∨
      -- Or two honest stores collide on one root, by the receiver's event.
      HonestCollision (e := e) (e.world k).time := by
  rcases e.blocksAgree_or_collision (e.world k).time with agree | collision
  swap
  · exact .inr collision
  left
  have receiver : u ∈ J := honest_of_non_anchor anchored startReceiver known other
  have reached := e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) k
  obtain ⟨post, stored, -⟩ := reached.blockStatesFromParents known
  have bid := reached.blockState_latestBid known stored other gloas
  constructor
  · intro kept
    obtain ⟨j, lt, envelope, after, message, handled⟩ := imported_message anchored startReceiver kept
    obtain ⟨state, found, data, verified, -⟩ := Store.onExecutionPayloadEnvelope_ok handled
    rw [message] at found data
    -- The receiver's own earlier state for the block is the one it holds now.
    have same : state = post := e.blockStates_eq anchored startReceiver startReceiver
      (fun _ _ _ earlier now => Option.some.inj ((e.blocks_of_le lt.le earlier).symm.trans now))
      found stored
    subst state
    rw [bid] at data
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, engine⟩ :=
      verifyExecutionPayloadEnvelope_ok_iff.mp verified
    exact ⟨data, by simpa only [message, bid] using engine⟩
  · rintro ⟨data, engine⟩
    have ordered : i ≤ k := by
      by_contra! after
      have time := e.monotone_time after.le
      change (e.world k).time ≤ (e.world i).time at time
      have positive := sync.1
      omega
    have iBound : (e.world i).time ≤ (e.world k).time := e.monotone_time ordered
    have oneBlock := agree v honest u receiver i k iBound le_rfl
    -- The sender holds the same block, since gossip ignores an envelope of an unknown block.
    have atSender : ((e.world i).state v).blocks[signed.message.beaconBlockRoot]? = some block := by
      cases found : ((e.world i).state v).blocks[signed.message.beaconBlockRoot]? with
      | some b => exact congrArg some (oneBlock _ _ _ found known)
      | none =>
        unfold validateExecutionPayloadEnvelope at accepted
        simp only [andThenM_eq_ok_accept, found, pure, Except.pure, Except.ok.injEq,
          reduceCtorEq, and_false] at accepted
    have peer := e.reachable_of_start (startSender ▸ Store.Reachable.anchor anchored) i
    obtain ⟨held, heldOk, -⟩ := peer.blockStatesFromParents atSender
    have same := e.blockStates_eq anchored startSender startReceiver oneBlock heldOk stored
    subst held
    obtain ⟨signature, parent, builder, mix, gas, hash, requests, atSlot, prev, time, withdrawals⟩ :=
      gossip_checks atSender heldOk accepted
    obtain ⟨slot, rooted, bodyRoot, body, header⟩ := reached.blockState_header known stored other
    have verified : verifyExecutionPayloadEnvelope config checks sources.engine post gloas signed =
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
    -- Synchrony puts the envelope in the receiver's view, and its store is up to date.
    have delivered := sync.2.2 i k ordered v honest u receiver _ seenAt late
    have stable := ready.2 _ (.envelope delivered handled)
    have lookup := congrArg (fun s : Store preset fork =>
      (s.payloads gloas)[signed.message.beaconBlockRoot]?) stable
    simpa only [getElem?_insert_root, ite_true] using lookup.symm

end EthLib.Consensus.Models.Network
