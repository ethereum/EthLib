-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Gossip.Sidecar
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# Proofs: when an up-to-date peer stores a Gloas payload envelope from gossip

After one delay past stabilization, an up-to-date peer holding the block stores the envelope.

This holds iff its column source covers the sampled columns and the execution engine accepts.

Source: [EIP-7732][e7732] (execution payload envelope gossip and fork-choice import).

[e7732]: https://eips.ethereum.org/EIPS/eip-7732
-/

public section

namespace EthLib.Consensus.Models.Network

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network
open EthLib.Networking.Gossip EthLib.Networking.Gossip.ValidationResult
open EthLib.Serialization.Ssz.SszType EthLib.Cryptography.Kzg

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
  {env : SignedExecutionPayloadEnvelope preset fork} {block : BeaconBlock preset fork}
  {store : Store preset} {state : BeaconState preset fork} {seen : Seen}
  {blockHashOf : BlockHashOf preset fork}

/-- Unpack the signature, bid, and header checks from an accepted payload envelope gossip check. -/
private theorem gossip_checks
    -- The store holds the block named by the envelope.
    (known : store.blocks[env.message.beaconBlockRoot]? = some { fork, value := block })
    -- It also holds the post-block state.
    (held : store.blockStates[env.message.beaconBlockRoot]? = some { fork, state })
    -- The signed envelope passes gossip validation.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas env =
      .ok .accept) :
    -- The bid comes from the block body.
    let bid := (block.body.signedExecutionPayloadBid gloas).message
    -- The signature, bid fields, header fields, and expected withdrawals root all match.
    verifyExecutionPayloadEnvelopeSignature config checks state gloas env = .ok true ∧
    env.message.parentBeaconBlockRoot = block.parentRoot ∧
    env.message.builderIndex = bid.builderIndex ∧ env.message.payload.prevRandao = bid.prevRandao ∧
    env.message.payload.gasLimit = bid.gasLimit ∧ env.message.payload.blockHash = bid.blockHash ∧
    hashTreeRoot env.message.executionRequests = .ok bid.executionRequestsRoot ∧
    env.message.payload.slotNumber gloas = block.slot ∧
    env.message.payload.parentHash = state.latestBlockHash gloas ∧
    computeTimeAtSlot config state.genesisTime block.slot = .ok env.message.payload.timestamp ∧
    ∃ root, hashTreeRoot (env.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) =
      .ok root ∧ hashTreeRoot (state.payloadExpectedWithdrawals gloas) = .ok root := by
  unfold validateExecutionPayloadEnvelope at accepted
  simp only [known, Forked.get?_self, held, Store.blockState_ok_iff.mpr held,
    andThenM_eq_ok_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept, beq_iff_eq,
    ok_bind, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨-, _, -, -, slot, parent, builder, mix, gas, hash, _, rooted, same,
    _, -, _, -, -, prev, _, timed, time, -, _, wd, _, expected, eq, -, _, sigOk, sig⟩ := accepted
  subst same time eq sig
  exact ⟨sigOk, parent, builder, mix, gas, hash, rooted, slot.symm, prev, timed, _, wd, expected⟩

/-- Unpack the block lookup and KZG checks from an accepted Gloas data column sidecar. -/
private theorem sidecar_checks {setup : TrustedSetup} {sc : DataColumnSidecar preset fork}
    {time subnet : UInt64}
    -- Gossip accepts the data column sidecar.
    (accepted : validateGloasDataColumnSidecar config setup seen store gloas sc time subnet =
      .ok .accept) :
    -- Both column and KZG checks pass against a block held in the store.
    ∃ b : BeaconBlock preset fork,
      store.blocks[sc.beaconBlockRoot gloas]? = some { fork, value := b } ∧
      verifyDataColumnSidecar preset config sc b.bidCommitments = true ∧
      verifyDataColumnSidecarKzgProofs setup sc b.bidCommitments = true := by
  unfold validateGloasDataColumnSidecar at accepted
  simp only [andThenM_eq_ok_accept, bind_ok_iff] at accepted
  obtain ⟨-, _, -, -, _, -, -, h⟩ := accepted
  cases found : store.blocks[sc.beaconBlockRoot gloas]? with
  | none => simp [found, pure, Except.pure] at h
  | some b =>
    cases same : b.get? fork with
    | none => simp [found, same, pure, Except.pure] at h
    | some block =>
      cases state : store.blockStates[sc.beaconBlockRoot gloas]? with
      | none => simp [found, same, state, pure, Except.pure] at h
      | some post =>
        simp only [found, same, state, andThenM_eq_ok_accept, rejectUnless_eq_accept,
          pure, Except.pure, Except.ok.injEq] at h
        exact ⟨block, congrArg some (Forked.get?_eq_some_iff.mp same), h.2⟩

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J} {u v : ValidatorIndex} {i k : ℕ} {anchor : Store preset}

/-- Any peer holding a non-anchor block in its store must be honest. -/
private theorem honest_of_non_anchor {w : ValidatorIndex} {m : ℕ} {root : Root}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : e.start w = anchor)
    (found : ((e.world m).state w).blocks[root]? = some { fork, value := block })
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

/-- Any stored payload envelope message was imported by an earlier envelope handler step. -/
private theorem imported_message {msg : ExecutionPayloadEnvelope preset fork}
    -- The anchor state and block build the starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The receiver starts at that anchor store.
    (start : e.start u = anchor)
    -- The receiver holds the message after k events.
    (kept : ((e.world k).state u).payloads[msg.beaconBlockRoot]? = some { fork, value := msg }) :
    -- An earlier step accepted a signed envelope carrying that message.
    ∃ j < k, ∃ signed : SignedExecutionPayloadEnvelope preset fork, ∃ after,
      signed.message = msg ∧
      ((e.world j).state u).onExecutionPayloadEnvelope config checks sources gloas signed =
        .ok after := by
  induction k with
  | zero =>
    change (e.start u).payloads[msg.beaconBlockRoot]? = some { fork, value := msg } at kept
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields anchored
    simp [start, fields.2.1] at kept
  | succ k ih =>
    by_cases old : ((e.world k).state u).payloads[msg.beaconBlockRoot]? =
        some { fork, value := msg }
    · obtain ⟨j, lt, rest⟩ := ih old
      exact ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    have changed : ((e.world (k + 1)).state u).payloads ≠ ((e.world k).state u).payloads := by
      intro eq
      rw [eq] at kept
      exact old kept
    rcases e.state_succ k u with eq | ⟨_, step⟩
    · exact (changed (congrArg Store.payloads eq)).elim
    cases step with
    | tick _ _ h => exact (changed (Store.onTick_payloads h)).elim
    | block _ h => exact (changed (Store.onBlock_payloads h)).elim
    | blockAttestation _ _ _ _ h => exact (changed (Store.onAttestation_payloads h)).elim
    | blockAttesterSlashing _ _ _ _ h => exact (changed (Store.onAttesterSlashing_payloads h)).elim
    | attestation _ h => exact (changed (Store.onAttestation_payloads h)).elim
    | attesterSlashing _ h => exact (changed (Store.onAttesterSlashing_payloads h)).elim
    | payloadAttestation _ h =>
      obtain ⟨_, _, eq⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes h
      exact (changed (by rw [eq])).elim
    | @envelope _ signed _ h =>
      obtain ⟨_, -, -, -, eq⟩ := Store.onExecutionPayloadEnvelope_ok h
      rw [eq] at kept
      simp only [getElem?_insert_root] at kept
      split at kept
      · exact ⟨k, Nat.lt_succ_self _, signed, _, by simpa using kept, h⟩
      · exact (old kept).elim

/-- Under block agreement, an accepted envelope forces the sender to hold the receiver's block. -/
private theorem same_block
    -- Both stores agree wherever both hold a block.
    (agree : ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state v).blocks[r]? = some left →
      ((e.world k).state u).blocks[r]? = some right → left = right)
    -- The receiver holds the block named by the envelope.
    (known : ((e.world k).state u).blocks[env.message.beaconBlockRoot]? =
      some { fork, value := block })
    -- The envelope passes gossip validation at the sender.
    (valid : validateExecutionPayloadEnvelope config checks blockHashOf seen
      ((e.world i).state v) gloas env = .ok .accept) :
    -- The sender holds that same block.
    ((e.world i).state v).blocks[env.message.beaconBlockRoot]? = some { fork, value := block } := by
  cases found : ((e.world i).state v).blocks[env.message.beaconBlockRoot]? with
  | some b => exact congrArg some (agree _ _ _ found known)
  | none =>
    unfold validateExecutionPayloadEnvelope at valid
    simp only [andThenM_eq_ok_accept, found, pure, Except.pure, Except.ok.injEq,
      reduceCtorEq, and_false] at valid

/-- An up-to-date peer stores a gossip-accepted Gloas envelope exactly when data and engine pass.

The column source must return an array covering sampled columns and the engine must accept. -/
theorem Execution.payloads_getElem?_of_gossip_iff (gloas : .glamsterdam ≤ fork)
    -- The honest validators run fork choice in a partially synchronous network.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) {GST Δ : ℕ} (sync : e.PartiallySynchronous GST Δ)
    -- The anchor state and block build the common starting store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Both peers start from that anchor store.
    (first : e.start v = anchor) (second : e.start u = anchor)
    -- The sender observes the signed envelope at step i.
    (seenAt : .envelope gloas env ∈ (e.world i).view v)
    -- The envelope passes gossip validation at the sender.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen
      ((e.world i).state v) gloas env = .ok .accept)
    -- At least one network delay has passed since both observation and stabilization.
    (late : max (e.world i).time GST + Δ ≤ (e.world k).time)
    -- The receiver has processed every acceptable message in its view at step k.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- The two stores agree wherever both hold a block.
    (agree : ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state v).blocks[r]? = some left →
      ((e.world k).state u).blocks[r]? = some right → left = right)
    -- The receiver holds the named block.
    (known : ((e.world k).state u).blocks[env.message.beaconBlockRoot]? =
      some { fork, value := block })
    -- That block is not the anchor block.
    (other : block ≠ anchorBlock)
    -- Every returned sampled column names this root and passed gossip at the receiver by step k.
    (columns : ∀ cols, sources.columns env.message.beaconBlockRoot = some cols →
      ∀ sc ∈ cols, sc.index ∈ sources.sampled env.message.beaconBlockRoot →
        sc.beaconBlockRoot gloas = env.message.beaconBlockRoot ∧
          ∃ j ≤ k, ∃ prior subnet, validateGloasDataColumnSidecar config sources.setup prior
            ((e.world j).state u) gloas sc (e.world j).time.toUInt64 subnet = .ok .accept) :
    -- The receiver stores the envelope's exact message at the block root.
    ((e.world k).state u).payloads[env.message.beaconBlockRoot]? =
        some { fork, value := env.message } ↔
      -- The column source returns an array covering all sampled columns when blobs are committed.
      (∃ cols, sources.columns env.message.beaconBlockRoot = some cols ∧
        ((block.bidCommitments gloas).data.size = 0 ∨
          ∀ col ∈ sources.sampled env.message.beaconBlockRoot, ∃ sc ∈ cols, sc.index = col)) ∧
      -- The execution engine accepts the payload request with the bid's commitments.
      sources.engine.verifyAndNotifyNewPayload
        (env.message.newPayloadRequest (block.bidCommitments gloas).data
          (block.bidCommitments gloas).size_le_limit) = .ok true := by
  have reached := e.reachable_of_start (second ▸ Store.ReachableAt.anchor anchored) k
  obtain ⟨post, stored, -⟩ := reached.blockStatesFromParents known
  have bid := reached.blockState_latestBid known stored other gloas
  constructor
  · intro kept
    obtain ⟨j, lt, signed, after, msg, ok⟩ := imported_message (gloas := gloas) anchored second kept
    obtain ⟨value, found, data, verified, -⟩ := Store.onExecutionPayloadEnvelope_ok ok
    rw [msg] at found data
    have same : value = post := e.blockStates_eq anchored second second
      (fun _ _ _ l r => Option.some.inj ((e.blocks_of_le lt.le l).symm.trans r)) found stored
    subst value
    rw [bid] at data
    obtain ⟨cols, got, coverage, -⟩ := Store.validatePayloadData_ok_iff.mp data
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, engine⟩ :=
      verifyExecutionPayloadEnvelope_ok_iff.mp verified
    exact ⟨⟨cols, got, coverage⟩, by simpa only [msg, bid, BeaconBlock.bidCommitments] using engine⟩
  · rintro ⟨⟨cols, got, coverage⟩, engine⟩
    have atSender := same_block agree known accepted
    have sender : v ∈ J := honest_of_non_anchor anchored first atSender other
    have receiver : u ∈ J := honest_of_non_anchor anchored second known other
    have peer := e.reachable_of_start (first ▸ Store.ReachableAt.anchor anchored) i
    obtain ⟨initial, held, -⟩ := peer.blockStatesFromParents atSender
    have same := e.blockStates_eq anchored first second agree held stored
    subst initial
    obtain ⟨sig, parent, builder, mix, gas, hash, requests, atSlot, prev, time, withdrawals⟩ :=
      gossip_checks atSender held accepted
    obtain ⟨slot, rooted, bodyRoot, body, header⟩ := reached.blockState_header known stored other
    have checked : verifyExecutionPayloadEnvelope config checks sources.engine post gloas env =
        .ok () := by
      apply verifyExecutionPayloadEnvelope_ok_iff.mpr
      dsimp only
      rw [bid]
      refine ⟨sig, ⟨_, rooted, ?_⟩, ?_, builder, mix, gas, hash, requests, atSlot.trans slot.symm,
        prev, by rwa [slot], withdrawals, (block.bidCommitments gloas).size_le_limit, engine⟩
      · rw [header]
        exact (BeaconBlock.hashTreeRoot_header body).trans (reached.root known)
      · rwa [header]
    have data : Store.validatePayloadData config sources env.message.beaconBlockRoot
        (post.latestExecutionPayloadBid gloas) = .ok () := by
      rw [bid]
      refine Store.validatePayloadData_ok_iff.mpr ⟨cols, got, coverage, ?_⟩
      intro sc member wanted
      obtain ⟨key, j, le, prior, subnet, valid⟩ := columns cols got sc member wanted
      obtain ⟨b, found, checksOk⟩ := sidecar_checks valid
      rw [key] at found
      have eq : b = block := by
        have h := e.blocks_of_le le found
        rw [known] at h
        simpa using h.symm
      subst b
      exact ⟨Store.isDataColumnSidecarOfBlock_of_gloas gloas, checksOk⟩
    have handled := Store.onExecutionPayloadEnvelope_of_ok stored data checked
    have ordered : i ≤ k := by
      by_contra! h
      have before := e.monotone_time h.le
      change (e.world k).time ≤ (e.world i).time at before
      have pos := sync.1
      omega
    have delivered := sync.2.2 i k ordered v sender u receiver _ seenAt late
    have stable := ready.2 _ (.envelope delivered handled)
    have lookup := congrArg (fun s : Store preset =>
      s.payloads[env.message.beaconBlockRoot]?) stable
    simpa only [getElem?_insert_root, ite_true] using lookup.symm

end EthLib.Consensus.Models.Network
