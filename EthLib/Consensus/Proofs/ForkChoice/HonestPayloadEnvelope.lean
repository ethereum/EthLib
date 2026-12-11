module

public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.HonestBuilder

/-!
# Proofs: admission of an honest PQ payload envelope

A builder reveals a payload after the block that carries its bid, as EIP-7732 specifies.

The envelope handler uses the state that the store holds after that block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss Serialization.Ssz.SszType

namespace Store

-- Begin adapted material from using-system's Blueprints #720.
--
-- https://github.com/MuncleUscles/pq-evm-blueprints/blob/5a9e1abd6017fb34fb7ce74755dd67e77a06d113/research/artifacts/pq-honest-payload-reveal.json
--
-- SPDX-SnippetBegin
--
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
--
-- EthLib uses the CC0-1.0 option for this passage.

/-- An honest envelope for a fresh PQ block is admitted exactly when five checks pass.

The reveal may come to any store that holds the state stored after the block.

The theorem does not show that the data check passes or that the execution layer accepts.

The slot, the time and the withdrawals of the payload are the builder's to get right. -/
theorem onExecutionPayloadEnvelope_ok_iff_of_honest_pq
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {blockSources sources : BlockSources preset fork} {store imported later : Store preset}
    {builderState post : BeaconState preset fork} {block : SignedBeaconBlock preset fork}
    {root : Root} {payload : ExecutionPayload preset fork}
    {requests : ExecutionRequests preset fork} {blobs : BlobKZGCommitments preset fork}
    {feeRecipient : ExecutionAddress} {builderIndex : BuilderIndex} {value : Gwei}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    {prover : XMSSProver} {key : Bytes32} {leaf : UInt64}
    {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    -- The block is new to the store.
    (rooted : hashTreeRoot block.message = .ok root)
    (fresh : ¬ store.blocks.contains root)
    -- The block handler accepted the block and stored the state after it.
    (added : store.onBlock config checks blockSources block = .ok imported)
    (stored : imported.blockState fork root = .ok post)
    -- The store that gets the reveal holds that state.
    (kept : later.blockStates[root]? = some ⟨fork, post⟩)
    -- The bid and the envelope come from one payload and one list of requests.
    (built : getExecutionPayloadBid builderState payload requests blobs block.message.slot
      feeRecipient builderIndex value =
        .ok (block.message.body.signedExecutionPayloadBid gloas).message)
    (enveloped :
      getExecutionPayloadEnvelope block.message gloas payload requests = .ok signed.message)
    -- The stored state gives the keys of the signer of the envelope.
    (owned : envelopeSignerKey post gloas signed.message.builderIndex = .ok (pubkey, xmssPubkey))
    -- The supplied leanXMSS check accepts the signatures of the chosen secret key and leaf.
    (keyPair : ∀ message,
      checks.xmss.verify xmssPubkey message (prover.sign key leaf message) = true)
    -- The envelope is signed with leanXMSS from the stored state.
    (signedBy :
      getExecutionPayloadEnvelopeXmssSignature config post prover signed.message key leaf =
        .ok (signed.xmssSignature pq)) :
    let bid := (block.message.body.signedExecutionPayloadBid gloas).message
    later.onExecutionPayloadEnvelope config checks sources gloas signed =
        .ok { later with payloads := later.payloads.insert root ⟨fork, signed.message⟩ } ↔
      validatePayloadData config sources root bid = .ok () ∧
        payload.slotNumber gloas = block.message.slot ∧
        computeTimeAtSlot config post.genesisTime block.message.slot = .ok payload.timestamp ∧
        (∃ commitment,
          hashTreeRoot (payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok commitment ∧
          hashTreeRoot (post.payloadExpectedWithdrawals gloas) = .ok commitment) ∧
        sources.engine.verifyAndNotifyNewPayload (signed.message.newPayloadRequest
          bid.blobKzgCommitments.data bid.blobKzgCommitments.size_le_limit) = .ok true := by
  dsimp only
  obtain ⟨-, -, _, computed, -, transitioned, computedHeld⟩ :=
    onBlock_new rooted fresh added
  have same := Except.ok.inj ((blockState_ok_iff.mpr computedHeld).symm.trans stored)
  subst computed
  -- The stored state comes from the signed block with its state root checked.
  obtain ⟨advanced, -, applied⟩ := stateTransitionAcross_ok transitioned
  obtain ⟨run, resultEq⟩ := applySignedBlock_steps applied
  have processed :
      processBlock config checks blockSources.engine advanced block.message = .ok post :=
    run.processedOk.trans (congrArg Except.ok resultEq.symm)
  have committed : hashTreeRoot post = .ok block.message.stateRoot := by
    rw [resultEq]
    exact run.rootOk rfl
  have latest := latestExecutionPayloadBid_processBlock gloas processed
  obtain ⟨envelopeRooted, samePayload, -, -, -⟩ :=
    getExecutionPayloadEnvelope_eq_ok_iff.mp enveloped
  have envelopeRoot : signed.message.beaconBlockRoot = root :=
    Except.ok.inj (envelopeRooted.symm.trans rooted)
  have found : later.blockStates[signed.message.beaconBlockRoot]? = some ⟨fork, post⟩ := by
    rw [envelopeRoot]
    exact kept
  have signature := verifyExecutionPayloadEnvelopeSignature_of_xmssSign gloas pq owned keyPair
    signedBy
  obtain ⟨header, parent, builder, randao, gas, hash, requestsRoot, slot, parentHash⟩ :=
    getExecutionPayloadEnvelope_checks gloas built processed committed enveloped
  rw [← envelopeRoot]
  constructor
  · intro accepted
    obtain ⟨seen, seenAt, data, verified, -⟩ := onExecutionPayloadEnvelope_ok accepted
    have same := Except.ok.inj
      ((blockState_ok_iff.mpr seenAt).symm.trans (blockState_ok_iff.mpr found))
    subst seen
    obtain ⟨-, -, -, -, -, -, -, -, payloadSlot, -, timestamp, withdrawals, _, engine⟩ :=
      verifyExecutionPayloadEnvelope_ok_iff.mp verified
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [latest] using data
    · simpa only [samePayload, ← slot] using payloadSlot
    · simpa only [samePayload, ← slot] using timestamp
    · simpa only [samePayload] using withdrawals
    · simpa only [latest] using engine
  · rintro ⟨data, payloadSlot, timestamp, withdrawals, engine⟩
    have available : validatePayloadData config sources signed.message.beaconBlockRoot
        (post.latestExecutionPayloadBid gloas) = .ok () := by
      simpa only [latest] using data
    have verified : verifyExecutionPayloadEnvelope config checks sources.engine post gloas signed =
        .ok () := by
      apply verifyExecutionPayloadEnvelope_ok_iff.mpr
      refine ⟨signature, header, parent, builder, randao, gas, hash, requestsRoot, ?_, parentHash,
        ?_, ?_, (post.latestExecutionPayloadBid gloas).blobKzgCommitments.size_le_limit, ?_⟩
      · simpa only [samePayload, ← slot] using payloadSlot
      · simpa only [samePayload, ← slot] using timestamp
      · simpa only [samePayload] using withdrawals
      · simpa only [latest] using engine
    exact onExecutionPayloadEnvelope_of_ok found available verified

-- SPDX-SnippetEnd
--
-- End adapted material from Blueprints #720.

end Store

end EthLib.Consensus
