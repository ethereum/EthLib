module

public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.ReqResp.EnvelopeBackfill

/-!
# `Consensus.Proofs.ReqResp.EnvelopeBackfill`

A backfilled envelope passes its checks exactly when each check of the specification holds.

A builder held its index at a slot exactly when it is in the registry with an earlier deposit.

An envelope whose signer the state does not know passes the signature check.

When the state knows the signer, the check passes exactly when the signature verifies.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.EnvelopeBackfill

open EthLib.Consensus EthLib.Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- A backfilled envelope passes its checks exactly when each of them holds. -/
theorem verifyBackfilledEnvelope_ok_iff {blockFork nextFork : Base.Fork}
    {gloas : .glamsterdam ≤ blockFork} {nextGloas : .glamsterdam ≤ nextFork}
    {block : BeaconBlock preset blockFork} {nextBlock : BeaconBlock preset nextFork}
    {envelope : ExecutionPayloadEnvelope preset blockFork}
    {engine : ExecutionEngine preset blockFork} :
    verifyBackfilledEnvelope gloas nextGloas block nextBlock envelope engine = .ok () ↔
      let bid := (block.body.signedExecutionPayloadBid gloas).message
      -- The bid of the next block builds on the payload.
      (nextBlock.body.signedExecutionPayloadBid nextGloas).message.parentBlockHash =
        envelope.payload.blockHash ∧
      -- The envelope matches the block, its parent, and its bid.
      (∃ blockRoot, Serialization.Ssz.SszType.hashTreeRoot block = .ok blockRoot ∧
        checkEnvelopeMatchesBlock gloas envelope blockRoot block.slot block.parentRoot
          bid.parentBlockHash bid = .ok ()) ∧
      -- The execution layer finds the block hash right.
      ∃ lists, getExecutionRequestsList envelope.executionRequests = .ok lists ∧
        engine.isValidBlockHash envelope.payload (fun _ => envelope.parentBeaconBlockRoot)
          (fun _ => lists) = true := by
  unfold verifyBackfilledEnvelope
  by_cases next : (nextBlock.body.signedExecutionPayloadBid nextGloas).message.parentBlockHash =
    envelope.payload.blockHash
  · cases rooted : Serialization.Ssz.SszType.hashTreeRoot block with
    | error e => simp [next, Except.mapError, bind, Except.bind]
    | ok blockRoot =>
      cases matched : checkEnvelopeMatchesBlock gloas envelope blockRoot block.slot block.parentRoot
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
          (block.body.signedExecutionPayloadBid gloas).message with
      | error e => simp [next, matched, Except.mapError, bind, Except.bind]
      | ok u =>
        cases listed : getExecutionRequestsList envelope.executionRequests with
        | error e =>
          simp [next, matched, Except.mapError, bind, Except.bind]
        | ok lists =>
          by_cases valid : engine.isValidBlockHash envelope.payload
              (fun _ => envelope.parentBeaconBlockRoot) (fun _ => lists) = true
          · simp [next, matched, valid, Except.mapError, bind, Except.bind, pure, Except.pure]
          · simp [next, matched, valid, Except.mapError, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw]
  · simp [next, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A builder held its index at a slot exactly when the registry holds it with an earlier deposit.

The deposit is in an epoch before that of the slot. -/
theorem isOriginalBuilder_iff {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {builderIndex : BuilderIndex} {slot : Slot} :
    isOriginalBuilder state gloas builderIndex slot = true ↔
      ∃ builder, (state.builders gloas).data[builderIndex.toNat]? = some builder ∧
        builder.depositEpoch < computeEpochAtSlot preset slot := by
  unfold isOriginalBuilder
  split <;> simp_all

/-- The signer of a self-built envelope is the proposer of its block. -/
theorem backfilledEnvelopeSignerKey_of_self {blockFork : Base.Fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset blockFork} {proposer : Validator}
    (found : getValidator state block.proposerIndex = .ok proposer) :
    backfilledEnvelopeSignerKey state gloas block BUILDER_INDEX_SELF_BUILD =
      .ok (some (proposer.pubkey, proposer.xmssPubkey)) := by
  simp [backfilledEnvelopeSignerKey, found, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The signer of an envelope of a builder that held its index at the slot is that builder. -/
theorem backfilledEnvelopeSignerKey_of_original {blockFork : Base.Fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset blockFork} {builderIndex : BuilderIndex} {builder : Builder}
    (notSelf : builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    (found : (state.builders gloas).data[builderIndex.toNat]? = some builder)
    (earlier : builder.depositEpoch < computeEpochAtSlot preset block.slot) :
    backfilledEnvelopeSignerKey state gloas block builderIndex =
      .ok (some (builder.pubkey, builder.xmssPubkey)) := by
  have original : isOriginalBuilder state gloas builderIndex block.slot = true :=
    isOriginalBuilder_iff.mpr ⟨builder, found, earlier⟩
  simp [backfilledEnvelopeSignerKey, notSelf, original, found, pure, Except.pure]

/-- The signer of another envelope is unknown: it is no self-build, and no original builder. -/
theorem backfilledEnvelopeSignerKey_of_not_original {blockFork : Base.Fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset blockFork} {builderIndex : BuilderIndex}
    (notSelf : builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    (notOriginal : isOriginalBuilder state gloas builderIndex block.slot = false) :
    backfilledEnvelopeSignerKey state gloas block builderIndex = .ok none := by
  simp [backfilledEnvelopeSignerKey, notSelf, notOriginal, pure, Except.pure]

/-- The signature of an envelope whose signer the state does not know is not checked. -/
theorem verifyBackfilledEnvelopeSignature_of_unknown {blockFork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset blockFork}
    {signed : SignedExecutionPayloadEnvelope preset blockFork}
    (unknown : backfilledEnvelopeSignerKey state gloas block signed.message.builderIndex =
      .ok none) :
    verifyBackfilledEnvelopeSignature config checks state gloas block signed = .ok () := by
  simp [verifyBackfilledEnvelopeSignature, unknown, bind, Except.bind, pure, Except.pure]

/-- When the state knows the signer, the check passes exactly when the signature verifies.

The domain is that of builders at the fork version of the epoch of the block. -/
theorem verifyBackfilledEnvelopeSignature_ok_iff {blockFork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset blockFork}
    {signed : SignedExecutionPayloadEnvelope preset blockFork}
    {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    (known : backfilledEnvelopeSignerKey state gloas block signed.message.builderIndex =
      .ok (some (pubkey, xmssPubkey))) :
    verifyBackfilledEnvelopeSignature config checks state gloas block signed = .ok () ↔
      ∃ domain signingRoot,
        computeDomain config DOMAIN_BEACON_BUILDER
          (config.computeForkVersion (computeEpochAtSlot preset block.slot))
          state.genesisValidatorsRoot = .ok domain ∧
        computeSigningRoot signed.message domain = .ok signingRoot ∧
        checks.verifyAt pubkey xmssPubkey signingRoot signed.signature signed.xmssSignature =
          true := by
  unfold verifyBackfilledEnvelopeSignature
  simp only [known, bind, Except.bind]
  cases domained : computeDomain config DOMAIN_BEACON_BUILDER
      (config.computeForkVersion (computeEpochAtSlot preset block.slot))
      state.genesisValidatorsRoot with
  | error e => simp [Except.mapError]
  | ok domain =>
    cases rooted : computeSigningRoot signed.message domain with
    | error e => simp [rooted, Except.mapError]
    | ok signingRoot =>
      by_cases valid : checks.verifyAt pubkey xmssPubkey signingRoot signed.signature
          signed.xmssSignature = true
      · simp [rooted, valid, Except.mapError, pure, Except.pure]
      · simp [rooted, valid, Except.mapError, throw, throwThe, MonadExceptOf.throw]

end EthLib.Consensus.Proofs.ReqResp.EnvelopeBackfill
