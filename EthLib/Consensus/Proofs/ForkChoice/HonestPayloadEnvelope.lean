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

/-- An envelope built and signed for a fresh PQ block has five remaining checks.

The block handler must have accepted the block and stored the state that the signer reads.

An accepted reveal keeps the envelope and lets a child pass the parent payload check. -/
theorem onExecutionPayloadEnvelope_ok_iff_of_honest_pq
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {store imported : Store preset}
    {builderState post : BeaconState preset fork} {block : SignedBeaconBlock preset fork}
    {root : Root} {payload : ExecutionPayload preset fork}
    {requests : ExecutionRequests preset fork} {blobs : BlobKZGCommitments preset fork}
    {feeRecipient : ExecutionAddress} {builderIndex : BuilderIndex} {value : Gwei}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    {prover : XMSSProver} {key : Bytes32} {leaf : UInt64}
    {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    (rooted : hashTreeRoot block.message = .ok root)
    (fresh : ¬ store.blocks.contains root)
    (added : store.onBlock config checks sources block = .ok imported)
    (stored : imported.blockState fork root = .ok post)
    (built : getExecutionPayloadBid builderState payload requests blobs block.message.slot
      feeRecipient builderIndex value =
        .ok (block.message.body.signedExecutionPayloadBid gloas).message)
    (enveloped :
      getExecutionPayloadEnvelope block.message gloas payload requests = .ok signed.message)
    (owned : envelopeSignerKey post gloas signed.message.builderIndex = .ok (pubkey, xmssPubkey))
    (keyPair : ∀ message,
      checks.xmss.verify xmssPubkey message (prover.sign key leaf message) = true)
    (signedBy :
      getExecutionPayloadEnvelopeXmssSignature config post prover signed.message key leaf =
        .ok (signed.xmssSignature pq)) :
    let bid := (block.message.body.signedExecutionPayloadBid gloas).message
    (∃ next, imported.onExecutionPayloadEnvelope config checks sources gloas signed = .ok next ∧
      next.payloads[root]? = some ⟨fork, signed.message⟩ ∧
      next.isPayloadVerified root = true ∧
      ∀ child : BeaconBlock preset fork, child.parentRoot = root →
        next.validateParentPayload child = .ok ()) ↔
      validatePayloadData config sources root bid = .ok () ∧
        payload.slotNumber gloas = block.message.slot ∧
        computeTimeAtSlot config post.genesisTime block.message.slot = .ok payload.timestamp ∧
        (∃ commitment,
          hashTreeRoot (payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok commitment ∧
          hashTreeRoot (post.payloadExpectedWithdrawals gloas) = .ok commitment) ∧
        ∃ bound, sources.engine.verifyAndNotifyNewPayload
          (signed.message.newPayloadRequest bid.blobKzgCommitments.data bound) = .ok true := by
  dsimp only
  obtain ⟨-, blockHeld, _, computed, -, transitioned, computedHeld⟩ :=
    onBlock_new rooted fresh added
  have same := Except.ok.inj ((blockState_ok_iff.mpr computedHeld).symm.trans stored)
  subst computed
  -- The stored state comes from the signed block with its state root checked.
  obtain ⟨advanced, -, applied⟩ := stateTransitionAcross_ok transitioned
  obtain ⟨run, resultEq⟩ := applySignedBlock_steps applied
  have processed : processBlock config checks sources.engine advanced block.message = .ok post :=
    run.processedOk.trans (congrArg Except.ok resultEq.symm)
  have committed : hashTreeRoot post = .ok block.message.stateRoot := by
    rw [resultEq]
    exact run.rootOk rfl
  have latest := latestExecutionPayloadBid_processBlock gloas processed
  obtain ⟨envelopeRooted, samePayload, -, -, -⟩ :=
    getExecutionPayloadEnvelope_eq_ok_iff.mp enveloped
  have envelopeRoot : signed.message.beaconBlockRoot = root :=
    Except.ok.inj (envelopeRooted.symm.trans rooted)
  have found : imported.blockStates[signed.message.beaconBlockRoot]? = some ⟨fork, post⟩ := by
    rw [envelopeRoot]
    exact blockState_ok_iff.mp stored
  have signature := verifyExecutionPayloadEnvelopeSignature_of_xmssSign gloas pq owned keyPair
    signedBy
  obtain ⟨header, parent, builder, randao, gas, hash, requestsRoot, slot, parentHash⟩ :=
    getExecutionPayloadEnvelope_checks gloas built processed committed enveloped
  constructor
  · rintro ⟨next, accepted, -, -, -⟩
    obtain ⟨seen, seenAt, data, verified, -⟩ := onExecutionPayloadEnvelope_ok accepted
    have same := Except.ok.inj
      ((blockState_ok_iff.mpr seenAt).symm.trans (blockState_ok_iff.mpr found))
    subst seen
    obtain ⟨-, -, -, -, -, -, -, -, payloadSlot, -, timestamp, withdrawals, engine⟩ :=
      verifyExecutionPayloadEnvelope_ok_iff.mp verified
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [envelopeRoot, latest] using data
    · simpa only [samePayload, ← slot] using payloadSlot
    · simpa only [samePayload, ← slot] using timestamp
    · simpa only [samePayload] using withdrawals
    · simpa only [latest] using engine
  · rintro ⟨data, payloadSlot, timestamp, withdrawals, engine⟩
    have available : validatePayloadData config sources signed.message.beaconBlockRoot
        (post.latestExecutionPayloadBid gloas) = .ok () := by
      simpa only [envelopeRoot, latest] using data
    have verified : verifyExecutionPayloadEnvelope config checks sources.engine post gloas signed =
        .ok () := by
      apply verifyExecutionPayloadEnvelope_ok_iff.mpr
      refine ⟨signature, header, parent, builder, randao, gas, hash, requestsRoot, ?_, parentHash,
        ?_, ?_, ?_⟩
      · simpa only [samePayload, ← slot] using payloadSlot
      · simpa only [samePayload, ← slot] using timestamp
      · simpa only [samePayload] using withdrawals
      · simpa only [latest] using engine
    have accepted := onExecutionPayloadEnvelope_of_ok found available verified
    have marked := onExecutionPayloadEnvelope_verified accepted
    refine ⟨_, accepted, ?_, ?_, ?_⟩
    · simp [← envelopeRoot]
    · simpa only [envelopeRoot] using marked
    · intro child sameParent
      apply (validateParentPayload_ok_iff gloas).mpr
      refine ⟨⟨fork, block.message⟩, ?_, fun _ => ?_⟩
      · rw [(onExecutionPayloadEnvelope_frame accepted).2.1, sameParent]
        exact blockHeld
      · simpa only [sameParent, envelopeRoot] using marked

-- SPDX-SnippetEnd
--
-- End adapted material from Blueprints #720.

end Store

end EthLib.Consensus
