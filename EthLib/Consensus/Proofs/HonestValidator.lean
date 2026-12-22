module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Gossip.Seen
public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.HonestVrf
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Transition.Block
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect
import EthLib.Consensus.Proofs.PayloadTimeliness

/-!
# Proofs: the duties of an honest validator

Each signature of an honest validator passes the check of its receivers.

They check it under the same domain type and epoch, against the public key of the secret key.

The module also covers the committee assignment, the proposer check and the sync committee duties.

From Gloas, the module covers payload timeliness and proposer preferences.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Cryptography.Xmss Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- Two errors with one code come from one constructor. -/
theorem ValidatorDutyError.code_injective (e₁ e₂ : ValidatorDutyError)
    (h : e₁.code = e₂.code) : e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code is one more than the index of its constructor.
  have back : ∀ e : ValidatorDutyError, e.code.toNat - 1 = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

/-! ## Signatures -/

/-- A signature at an epoch is a signature of the signing root of the object at that epoch. -/
theorem signAtEpoch_verifies {α : Type} [SszType α] {config : Config}
    {state : BeaconState preset fork} {domainType : DomainType} {epoch : Epoch} {object : α}
    {key : Signatures.SecretKey} {signature : BLSSignature}
    -- The signature of the object at the epoch, with the secret key, is `signature`.
    (signed : signAtEpoch config state domainType epoch object key = .ok signature) :
    -- The domain of the domain type at the epoch is some `domain`.
    ∃ domain root, getDomain config state domainType (some epoch) = .ok domain ∧
      -- The signing root of the object under that domain is some `root`.
      computeSigningRoot object domain = .ok root ∧
      -- The signature of that root verifies under the public key of the secret key.
      Signatures.verify (Signatures.skToPk key) (bytesOfVector root)
        signature = true := by
  unfold signAtEpoch at signed
  -- Split the binds with lemmas, so the kernel never evaluates the signature.
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at domained rooted signs
  obtain ⟨signature', signs', verifies⟩ := Signatures.verify_sign key (bytesOfVector root)
  rw [signs', Except.ok.injEq] at signs
  subst signs
  exact ⟨domain, root, domained, rooted, verifies⟩

/-- A signature at an epoch is the same in two states that read one domain at that epoch. -/
theorem signAtEpoch_eq_of_versionAt {α : Type} [SszType α] {post : Base.Fork} {config : Config}
    {state : BeaconState preset fork} {other : BeaconState preset post}
    {domainType : DomainType} {epoch : Epoch} {object : α} {key : Signatures.SecretKey}
    -- Assume the two states read one fork version at the epoch.
    (version : other.forkVersions.versionAt epoch = state.forkVersions.versionAt epoch)
    -- Assume they have one genesis validators root.
    (root : other.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    -- The signature at the epoch in `other` is the one in `state`.
    signAtEpoch config other domainType epoch object key =
      signAtEpoch config state domainType epoch object key := by
  -- The domain reads the fork version of the epoch and the genesis validators root.
  have domain : getDomain config other domainType (some epoch) =
      getDomain config state domainType (some epoch) := by
    simp only [getDomain, Option.getD_some, version, root]
  simp only [signAtEpoch, domain]

/-- A leanXMSS signature at an epoch is the same in two states with one domain there. -/
theorem xmssSignAtEpoch_eq_of_versionAt {α : Type} [SszType α] {post : Base.Fork}
    {state : BeaconState preset fork} {other : BeaconState preset post} {prover : XMSSProver}
    {domainType : DomainType} {epoch : Epoch} {object : α} {leafIndex : UInt64} {key : Bytes32}
    -- The two states read one fork version at the epoch.
    (version : other.forkVersions.versionAt epoch = state.forkVersions.versionAt epoch)
    -- They have one genesis validators root.
    (root : other.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    -- The signature at the epoch in `other` is the one in `state`.
    xmssSignAtEpoch config other prover domainType epoch object leafIndex key =
      xmssSignAtEpoch config state prover domainType epoch object leafIndex key := by
  -- The domain reads the fork version of the epoch and the genesis validators root.
  have domain : getDomain config other domainType (some epoch) =
      getDomain config state domainType (some epoch) := by
    simp only [getDomain, Option.getD_some, version, root]
  simp only [xmssSignAtEpoch, domain]

/-- A signature at an epoch passes the check of a signature at that epoch, under its public key. -/
theorem isValidSignatureAtEpoch_of_signAtEpoch {α : Type} [SszType α]
    {config : Config} {state : BeaconState preset fork} {domainType : DomainType}
    {epoch : Epoch} {object : α} {key : Signatures.SecretKey} {signature : BLSSignature}
    (signed : signAtEpoch config state domainType epoch object key = .ok signature) :
    isValidSignatureAtEpoch config .bls state domainType epoch object (Signatures.skToPk key)
      signature = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signAtEpoch_verifies signed
  unfold isValidSignatureAtEpoch signingRootAtEpoch
  simp only [domained, rooted, bind, Except.bind, Except.mapError, pure, Except.pure]
  exact congrArg Except.ok verifies

/-- From PQ a leanXMSS signature at an epoch is the signature of the signing root there.

It is made at the leaf given, and fails only when the domain or the root does.

The message is that root padded to 40 bytes. -/
theorem xmssSignAtEpoch_eq_ok_iff {α : Type} [SszType α] {state : BeaconState preset fork}
    {prover : XMSSProver} {domainType : DomainType} {epoch : Epoch} {object : α}
    {leafIndex : UInt64} {key : Bytes32} {signature : XMSSSignature} :
    xmssSignAtEpoch config state prover domainType epoch object leafIndex key = .ok signature ↔
      ∃ domain root, getDomain config state domainType (some epoch) = .ok domain ∧
        computeSigningRoot object domain = .ok root ∧
        signature = prover.sign key leafIndex (padToMessage root) := by
  unfold xmssSignAtEpoch
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨domain, domained, root, rooted, signed⟩
    exact ⟨domain, root, domained, rooted, signed.symm⟩
  · rintro ⟨domain, root, domained, rooted, rfl⟩
    exact ⟨domain, domained, root, rooted, rfl⟩

/-- From PQ a leanXMSS signature at an epoch signs the signing root there, at the leaf given.

The message is that root padded to 40 bytes. -/
theorem xmssSignAtEpoch_ok {α : Type} [SszType α] {state : BeaconState preset fork}
    {prover : XMSSProver} {domainType : DomainType} {epoch : Epoch} {object : α}
    {leafIndex : UInt64} {key : Bytes32} {signature : XMSSSignature}
    (signed : xmssSignAtEpoch config state prover domainType epoch object leafIndex key =
      .ok signature) :
    ∃ domain root, getDomain config state domainType (some epoch) = .ok domain ∧
      computeSigningRoot object domain = .ok root ∧
        signature = prover.sign key leafIndex (padToMessage root) :=
  xmssSignAtEpoch_eq_ok_iff.mp signed

/-- From PQ a leanXMSS signature at an epoch passes the check of a signature of the fork there.

The leanXMSS key must accept the signatures of the secret key at the leaf used. -/
theorem isValidForkSignatureAtEpoch_of_xmssSignAtEpoch {α : Type} [SszType α]
    {state : BeaconState preset fork} {checks : SignatureChecks} {prover : XMSSProver}
    {domainType : DomainType} {epoch : Epoch} {object : α}
    {leafIndex : UInt64} {key : Bytes32} {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    {signature : Until .pq fork BLSSignature} {xmssSignature : Since .pq fork XMSSSignature}
    (pq : .pq ≤ fork)
    (keyPair : ∀ root, checks.xmss.verify xmssPubkey root (prover.sign key leafIndex root) = true)
    (signed : xmssSignAtEpoch config state prover domainType epoch object leafIndex key =
      .ok (xmssSignature pq)) :
    isValidForkSignatureAtEpoch config checks state domainType epoch object pubkey xmssPubkey
      signature xmssSignature = .ok true := by
  obtain ⟨domain, root, domained, rooted, signs⟩ := xmssSignAtEpoch_ok signed
  simp only [isValidForkSignatureAtEpoch, signingRootAtEpoch, domained, rooted, bind,
    Except.bind, Except.mapError, pure, Except.pure]
  rw [checks.verifyAt_of_pq_le pq, signs]
  exact congrArg Except.ok (keyPair (padToMessage root))

/-- A block signed by its proposer passes the check of the block's signature. -/
theorem verifyBlockSignature_of_getBlockSignature {config : Config}
    {state : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {key : Signatures.SecretKey} {proposer : Validator} (before : fork < .pq)
    -- The proposer of the block is a validator of the registry.
    (registered : getValidator state signed.message.proposerIndex = .ok proposer)
    -- The proposer has the public key of the secret key.
    (owned : proposer.pubkey = Signatures.skToPk key)
    -- The block is for a slot of the current epoch.
    (current : computeEpochAtSlot preset signed.message.slot = getCurrentEpoch state)
    -- The signature is the one the proposer makes for the block.
    (signedBy :
      getBlockSignature config state signed.message key = .ok (signed.signature before)) :
    -- The check of the signature passes.
    verifyBlockSignature config .bls state signed = .ok true := by
  unfold getBlockSignature at signedBy
  rw [current] at signedBy
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signAtEpoch_verifies signedBy
  unfold verifyBlockSignature
  -- The domain of the current epoch is the default domain of the state.
  have domainDefault : getDomain config state DOMAIN_BEACON_PROPOSER = .ok domain := domained
  simp only [liftAccessor, liftSsz, registered, domainDefault, rooted, Except.mapError, bind,
    Except.bind, pure, Except.pure, owned, SignatureChecks.verifyAt_of_lt_pq _ before,
    SignatureChecks.bls, verifies]

/-- From PQ, a block signed by its proposer passes the check of the block's signature.

The block must be for a slot of the current epoch.

The proposer's leanXMSS key must accept the signatures of the secret key at the leaf used. -/
theorem verifyBlockSignature_of_getBlockXmssSignature {state : BeaconState preset fork}
    {checks : SignatureChecks} {prover : XMSSProver} {signed : SignedBeaconBlock preset fork}
    {key : Bytes32} {proposer : Validator} {leaf : UInt64} (pq : .pq ≤ fork)
    (registered : getValidator state signed.message.proposerIndex = .ok proposer)
    (keyPair : ∀ root,
      checks.xmss.verify proposer.xmssPubkey root (prover.sign key leaf root) = true)
    (current : computeEpochAtSlot preset signed.message.slot = getCurrentEpoch state)
    (signedBy : getBlockXmssSignature config state prover signed.message key leaf =
      .ok (signed.xmssSignature pq)) :
    verifyBlockSignature config checks state signed = .ok true := by
  unfold getBlockXmssSignature at signedBy
  rw [current] at signedBy
  obtain ⟨domain, root, domained, rooted, signs⟩ := xmssSignAtEpoch_ok signedBy
  -- The domain of the current epoch is the default domain of the state.
  have domainDefault : getDomain config state DOMAIN_BEACON_PROPOSER = .ok domain := domained
  unfold verifyBlockSignature
  simp only [liftAccessor, liftSsz, registered, domainDefault, rooted, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  rw [checks.verifyAt_of_pq_le pq, signs]
  exact congrArg Except.ok (keyPair (padToMessage root))

/-- The RANDAO reveal of the proposer passes the RANDAO check of its block. -/
theorem processRandao_ne_invalidRandaoReveal {config : Config} (before : fork < .pq)
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {key : Signatures.SecretKey} {proposerIndex : ValidatorIndex} {proposer : Validator}
    -- The proposer of the state is at index `proposerIndex`.
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    -- The registry holds a validator at that index.
    (registered : getValidator state proposerIndex = .ok proposer)
    -- The proposer has the public key of the secret key.
    (owned : proposer.pubkey = Signatures.skToPk key)
    -- The block is for a slot of the current epoch.
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    -- The reveal is the signature of the epoch with the secret key.
    (signedBy :
      getEpochSignature config state block key = .ok (block.body.randaoReveal before)) :
    -- The processing of the reveal may fail for another reason, never for an invalid reveal.
    ∀ index epoch,
      processRandao config .bls state block.body ≠ .error (.invalidRandaoReveal index epoch) := by
  intro index epoch
  unfold getEpochSignature at signedBy
  simp only [current] at signedBy
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signAtEpoch_verifies signedBy
  have domainDefault : getDomain config state DOMAIN_RANDAO = .ok domain := domained
  unfold processRandao randaoRevealValid
  simp only [before, liftAccessor, liftSsz, proposes, registered, domainDefault, rooted,
    Except.mapError, bind, Except.bind, pure, Except.pure, owned, SignatureChecks.bls, verifies,
    ensure, ↓reduceIte, ↓reduceDIte]
  -- What is left reads and writes the mix of the epoch, whose errors are accessor errors.
  cases getRandaoMix state (getCurrentEpoch state) with
  | error => simp
  | ok mix =>
    simp only
    cases writeCircularRooted state.randaoMixes (getCurrentEpoch state) _ <;> simp

/-- From PQ the VRF reveal of the slot, from the seed of the proposer's VRF root, is valid.

The slot of the state must be below `2^32`, the number of leaves of the tree. -/
theorem randaoRevealValid_computeVrfProof {config : Config} {checks : SignatureChecks}
    (pq : .pq ≤ fork) {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {proposer : Validator} {vrfSeed : Bytes32}
    (committed : proposer.vrfRoot = computeVrfRoot vrfSeed)
    (revealed : body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    randaoRevealValid config checks state body proposer = .ok true := by
  have notBefore : ¬fork < .pq := Nat.not_lt.mpr pq
  unfold randaoRevealValid
  simp only [notBefore, ↓reduceDIte]
  rw [revealed, committed, isValidVrfProof_computeVrfProof vrfSeed inTree]
  rfl

/-- From PQ an honest VRF reveal never fails the RANDAO step as an invalid reveal.

The reveal is that of the slot of the state, from the seed of the proposer's VRF root.

The slot must be below `2^32`, the number of leaves of the tree.

The processing of the reveal may still fail for another reason, never for an invalid reveal. -/
theorem processRandao_ne_invalidRandaoReveal_of_vrf {config : Config} {checks : SignatureChecks}
    (pq : .pq ≤ fork) {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {proposerIndex : ValidatorIndex} {proposer : Validator} {vrfSeed : Bytes32}
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    (registered : getValidator state proposerIndex = .ok proposer)
    (committed : proposer.vrfRoot = computeVrfRoot vrfSeed)
    (revealed : body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    ∀ index epoch,
      processRandao config checks state body ≠ .error (.invalidRandaoReveal index epoch) := by
  intro index epoch
  have valid := randaoRevealValid_computeVrfProof (config := config) (checks := checks) pq
    committed revealed inTree
  unfold processRandao
  simp only [liftAccessor, proposes, registered, valid, Except.mapError, bind, Except.bind, pure,
    Except.pure, ensure, ↓reduceIte]
  -- What is left reads and writes the mix of the epoch, whose errors are accessor errors.
  cases getRandaoMix state (getCurrentEpoch state) with
  | error => simp
  | ok mix =>
    simp only
    cases writeCircularRooted state.randaoMixes (getCurrentEpoch state) _ <;> simp

/-- A selection proof for the slot of an aggregate passes the gossip check of a selection proof.

The check reads the target epoch of the aggregate, which must be the epoch of its slot. -/
theorem isValidSignatureAtEpoch_getSlotSignature {config : Config}
    {state : BeaconState preset fork} {data : AttestationData} {key : Signatures.SecretKey}
    {proof : BLSSignature} (sameEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    (signed : getSlotSignature config state data.slot key = .ok proof) :
    isValidSignatureAtEpoch config .bls state DOMAIN_SELECTION_PROOF data.target.epoch data.slot
      (Signatures.skToPk key) proof = .ok true := by
  rw [sameEpoch]
  exact isValidSignatureAtEpoch_of_signAtEpoch signed

/-- An aggregate and proof signed by its aggregator passes the gossip check of its signature. -/
theorem isValidSignatureAtEpoch_getAggregateAndProofSignature
    {config : Config} {state : BeaconState preset fork} {proof : AggregateAndProof preset fork}
    {key : Signatures.SecretKey} {signature : BLSSignature}
    -- The target epoch of the aggregate, which the check reads, is the epoch of its slot.
    (sameEpoch : proof.aggregate.data.target.epoch =
      computeEpochAtSlot preset proof.aggregate.data.slot)
    -- The signature is the one the aggregator makes with the secret key.
    (signed : getAggregateAndProofSignature config state proof key = .ok signature) :
    -- The check at the target epoch, under the public key of the secret key, passes.
    isValidSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
      proof.aggregate.data.target.epoch proof (Signatures.skToPk key) signature = .ok true := by
  rw [sameEpoch]
  exact isValidSignatureAtEpoch_of_signAtEpoch signed

/-- From PQ an aggregate and proof that its aggregator signs passes the gossip signature check.

The leanXMSS key of the aggregator must accept the signatures of its secret key at the leaf used.

The check reads the target epoch of the aggregate, which must be the epoch of its slot. -/
theorem isValidForkSignatureAtEpoch_getSignedAggregateAndProof_of_pq_le
    {state : BeaconState preset fork} {checks : SignatureChecks} {prover : XMSSProver}
    {message : AggregateAndProof preset fork} {key : Until .pq fork Signatures.SecretKey}
    {xmssKey : Since .pq fork Bytes32} {signed : SignedAggregateAndProof preset fork}
    {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey} {leafIndex : Since .pq fork UInt64}
    (pq : .pq ≤ fork)
    (keyPair : ∀ root,
      checks.xmss.verify xmssPubkey root (prover.sign (xmssKey pq) (leafIndex pq) root) = true)
    (sameEpoch : message.aggregate.data.target.epoch =
      computeEpochAtSlot preset message.aggregate.data.slot)
    (made : getSignedAggregateAndProof config state prover message key xmssKey leafIndex =
      .ok signed) :
    signed.message = message ∧
      isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
        message.aggregate.data.target.epoch message pubkey xmssPubkey signed.signature
        signed.xmssSignature = .ok true := by
  have notBefore : ¬fork < .pq := Nat.not_lt_of_le pq
  simp only [getSignedAggregateAndProof, notBefore, ↓reduceDIte, bind_ok_iff] at made
  obtain ⟨xmssSignature, signs, made⟩ := made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  refine ⟨rfl, ?_⟩
  rw [sameEpoch]
  exact isValidForkSignatureAtEpoch_of_xmssSignAtEpoch (xmssSignature := fun _ => xmssSignature)
    pq keyPair signs

/-- Before PQ an aggregate and proof that its aggregator signs passes the BLS gossip check.

The checks are the BLS checks.

The check reads the target epoch of the aggregate, which must be the epoch of its slot. -/
theorem isValidForkSignatureAtEpoch_getSignedAggregateAndProof_of_lt_pq
    {state : BeaconState preset fork} {prover : XMSSProver}
    {message : AggregateAndProof preset fork} {key : Until .pq fork Signatures.SecretKey}
    {xmssKey : Since .pq fork Bytes32} {leafIndex : Since .pq fork UInt64}
    {signed : SignedAggregateAndProof preset fork} {xmssPubkey : XMSSPubkey} (before : fork < .pq)
    (sameEpoch : message.aggregate.data.target.epoch =
      computeEpochAtSlot preset message.aggregate.data.slot)
    (made : getSignedAggregateAndProof config state prover message key xmssKey leafIndex =
      .ok signed) :
    signed.message = message ∧
      isValidForkSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
        message.aggregate.data.target.epoch message (Signatures.skToPk (key before)) xmssPubkey
        signed.signature signed.xmssSignature = .ok true := by
  simp only [getSignedAggregateAndProof, before, ↓reduceDIte, bind_ok_iff] at made
  obtain ⟨signature, signs, made⟩ := made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  have valid := isValidSignatureAtEpoch_getAggregateAndProofSignature sameEpoch signs
  refine ⟨rfl, ?_⟩
  simp only [isValidSignatureAtEpoch, bind_ok_iff] at valid
  obtain ⟨root, rooted, verified⟩ := valid
  simp only [isValidForkSignatureAtEpoch, rooted, bind, Except.bind]
  exact (congrArg (fun valid => (pure valid : Except ForkChoiceError Bool))
    (SignatureChecks.bls.verifyAt_of_lt_pq before _ _ _ _ _)).trans verified

/-- A sync committee message passes the check of a signature at the epoch of its slot.

The message takes its slot from the state, so that epoch is the current epoch that it signs in. -/
theorem isValidSignatureAtSlot_getSyncCommitteeMessage {config : Config}
    {state : BeaconState preset fork} {blockRoot : Root} {validatorIndex : ValidatorIndex}
    {key : Signatures.SecretKey} {message : SyncCommitteeMessage}
    (signed : getSyncCommitteeMessage config state blockRoot validatorIndex key = .ok message) :
    isValidSignatureAtSlot config .bls state DOMAIN_SYNC_COMMITTEE message.slot
      message.beaconBlockRoot (Signatures.skToPk key) message.signature = .ok true := by
  unfold getSyncCommitteeMessage at signed
  obtain ⟨signature, signs, made⟩ := bind_ok_iff.mp signed
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact isValidSignatureAtEpoch_of_signAtEpoch signs

/-- A contribution and proof signed by its aggregator passes the check at the epoch of its slot. -/
theorem isValidSignatureAtSlot_getContributionAndProofSignature
    {config : Config} {state : BeaconState preset fork} {proof : ContributionAndProof preset}
    {key : Signatures.SecretKey} {signature : BLSSignature}
    (signed : getContributionAndProofSignature config state proof key = .ok signature) :
    isValidSignatureAtSlot config .bls state DOMAIN_CONTRIBUTION_AND_PROOF
      proof.contribution.slot proof (Signatures.skToPk key) signature = .ok true :=
  isValidSignatureAtEpoch_of_signAtEpoch signed

/-- A sync committee selection proof passes the check of a signature at the epoch of its slot.

The check reads the selection data of the same slot and subcommittee. -/
theorem isValidSignatureAtSlot_getSyncCommitteeSelectionProof {config : Config}
    {state : BeaconState preset fork} {slot : Slot} {subcommitteeIndex : UInt64}
    {key : Signatures.SecretKey} {proof : BLSSignature}
    (signed : getSyncCommitteeSelectionProof config state slot subcommitteeIndex key = .ok proof) :
    isValidSignatureAtSlot config .bls state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF slot
      (SyncAggregatorSelectionData.mk slot subcommitteeIndex) (Signatures.skToPk key) proof =
        .ok true :=
  isValidSignatureAtEpoch_of_signAtEpoch signed

/-- A contribution and proof keeps its aggregator and its contribution, with a valid proof. -/
theorem getContributionAndProof_spec {config : Config} {state : BeaconState preset fork}
    {aggregatorIndex : ValidatorIndex} {contribution : SyncCommitteeContribution preset}
    {key : Signatures.SecretKey} {proof : ContributionAndProof preset}
    -- The aggregator makes `proof` from the contribution with the secret key.
    (made : getContributionAndProof config state aggregatorIndex contribution key = .ok proof) :
    -- It keeps the aggregator.
    proof.aggregatorIndex = aggregatorIndex ∧
      -- It keeps the contribution.
      proof.contribution = contribution ∧
      -- Its selection proof passes the check for the slot and subcommittee of the contribution.
      isValidSignatureAtSlot config .bls state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF
        proof.contribution.slot
        (SyncAggregatorSelectionData.mk proof.contribution.slot
          proof.contribution.subcommitteeIndex)
        (Signatures.skToPk key) proof.selectionProof = .ok true := by
  unfold getContributionAndProof at made
  obtain ⟨selectionProof, signed, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact ⟨rfl, rfl, isValidSignatureAtSlot_getSyncCommitteeSelectionProof signed⟩

/-! ## Committee assignments -/

/-- A search over a list that returns a value found it at one element of the list. -/
theorem exists_of_findSomeM?_eq_ok_some {ε α β : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {b : β}, l.findSomeM? f = .ok (some b) → ∃ a ∈ l, f a = .ok (some b)
  | [], _, h => by simp [pure, Except.pure] at h
  | a :: l, b, h => by
    rw [List.findSomeM?_cons] at h
    cases found : f a with
    | error _ => simp [found, bind, Except.bind] at h
    | ok o =>
      cases o with
      | some _ =>
        simp only [found, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨a, List.mem_cons_self, h ▸ found⟩
      | none =>
        simp only [found, bind, Except.bind] at h
        obtain ⟨a', mem, found'⟩ := exists_of_findSomeM?_eq_ok_some h
        exact ⟨a', List.mem_cons_of_mem _ mem, found'⟩

/-- A search over a list that returns nothing found nothing at each element of the list. -/
theorem forall_of_findSomeM?_eq_ok_none {ε α β : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α}, l.findSomeM? f = .ok none → ∀ a ∈ l, f a = .ok none
  | [], _, _, mem => absurd mem List.not_mem_nil
  | a :: l, h, a', mem => by
    rw [List.findSomeM?_cons] at h
    cases found : f a with
    | error _ => simp [found, bind, Except.bind] at h
    | ok o =>
      cases o with
      | some _ => simp [found, bind, Except.bind, pure, Except.pure] at h
      | none =>
        simp only [found, bind, Except.bind] at h
        rcases List.mem_cons.mp mem with rfl | mem
        · exact found
        · exact forall_of_findSomeM?_eq_ok_none h a' mem

/-- No committee assignment exists for an epoch whose slots do not fit in 64 bits.

The search fails there, before it reads any committee. -/
theorem getCommitteeAssignment_eq_error_of_overflow {state : BeaconState preset fork}
    {epoch : Epoch} {validatorIndex : ValidatorIndex}
    (big : 2 ^ 64 ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat)
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1) :
    getCommitteeAssignment config state epoch validatorIndex = .error (.arith .overflow) := by
  unfold getCommitteeAssignment committeePositions
  cases next : addChecked (getCurrentEpoch state) 1 with
  | error e =>
    -- The next epoch overflows too, with the same error.
    have : e = .overflow := (addChecked_error_iff.mp next).1
    subst this
    simp [Except.mapError, bind, Except.bind]
  | ok nextEpoch =>
    have nextNat := (addChecked_ok_iff.mp next).2
    have within : epoch ≤ nextEpoch := UInt64.le_iff_toNat_le.mpr (by simp at nextNat; omega)
    simp [Except.mapError, bind, Except.bind, within, epochSlots_eq_error big]

/-- Each position of an epoch is a slot of the epoch and an index below the committees of a slot. -/
theorem mem_committeePositions {state : BeaconState preset fork} {epoch : Epoch}
    {positions : List (Slot × CommitteeIndex)}
    (h : committeePositions config state epoch =
      .ok positions) {slot : Slot} {index : CommitteeIndex}
    (mem : (slot, index) ∈ positions) :
    computeEpochAtSlot preset slot = epoch ∧ index <
      getCommitteeCountPerSlot config state epoch := by
  unfold committeePositions at h
  obtain ⟨slots, sloted, h⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at sloted
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at mem
  obtain ⟨slot', mem', index', indexLt, rfl, rfl⟩ := mem
  have perSmall := (getCommitteeCountPerSlot config state epoch).toNat_lt
  exact ⟨mem_epochSlots sloted mem', Base.Uint64.toUInt64_lt_of_lt indexLt⟩

/-- With a shuffle that has a value, the search over it computes each committee alone. -/
theorem findCommitteeOf_eq {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The shuffle of the epoch has a value.
    (shuffleOk : attesterShuffle state epoch = .ok (active, shuffled))
    -- A validator index and a list of positions, each a slot and a committee index.
    (validatorIndex : ValidatorIndex) {positions : List (Slot × CommitteeIndex)}
    -- The slot of each position is in the epoch.
    (inEpoch : ∀ position ∈ positions, computeEpochAtSlot preset position.1 = epoch) :
    findCommitteeOf preset validatorIndex
    -- The search that cuts each committee with the count of committees per slot of the epoch.
      (getCommitteeCountPerSlot config state epoch) active shuffled
        positions =
      -- It is the search that computes each committee alone, then checks the validator in it.
      positions.findSomeM? fun position => do
        let committee ← (getBeaconCommittee config state position.1 position.2).mapError .accessor
        -- A committee that holds the validator is returned with its index and slot, else none.
        return if validatorIndex ∈ committee then
            some { committee, committeeIndex := position.2, slot := position.1 }
          else none := by
  induction positions with
  | nil => rw [findCommitteeOf, List.findSomeM?_nil]
  | cons position rest ih =>
    obtain ⟨slot, index⟩ := position
    -- The first slot is in the epoch, so its committee alone is cut from the given shuffle.
    have slotEpoch : computeEpochAtSlot preset slot = epoch := inEpoch _ List.mem_cons_self
    rw [findCommitteeOf, List.findSomeM?_cons,
      getBeaconCommittee_eq_of_attesterShuffle (slotEpoch ▸ shuffleOk), slotEpoch,
      ih fun position mem => inEpoch position (List.mem_cons_of_mem _ mem)]
    cases cut : beaconCommitteeOf preset slot index
      (getCommitteeCountPerSlot config state epoch) active
        shuffled with
    | error _ => simp [Except.mapError, bind, Except.bind]
    | ok committee =>
      by_cases member : validatorIndex ∈ committee <;>
        simp [member, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A committee assignment searches the positions of its epoch, each committee computed alone. -/
theorem getCommitteeAssignment_eq (state : BeaconState preset fork) (epoch : Epoch)
    (validatorIndex : ValidatorIndex) :
    -- The assignment equals this search, which computes each committee alone.
    getCommitteeAssignment config state epoch validatorIndex = (do
      -- The next epoch must fit in 64 bits.
      let nextEpoch ← (addChecked (getCurrentEpoch state) 1).mapError .arith
      -- For an epoch at most the next one, the search computes each committee alone.
      if epoch ≤ nextEpoch then
        (← committeePositions config state epoch).findSomeM? fun position => do
          let committee ← (getBeaconCommittee config state position.1 position.2).mapError .accessor
          -- A committee that holds the validator is returned with its index and slot, else none.
          return if validatorIndex ∈ committee then
              some { committee, committeeIndex := position.2, slot := position.1 }
            else none
      -- A later epoch is too far.
      else throw (.epochTooFar epoch nextEpoch)) := by
  unfold getCommitteeAssignment
  cases addChecked (getCurrentEpoch state) 1 with
  | error _ => rfl
  | ok nextEpoch =>
    dsimp only [Except.mapError, bind, Except.bind]
    by_cases within : epoch ≤ nextEpoch
    · simp only [within, ↓reduceIte]
      cases positioned : committeePositions config state epoch with
      | error _ => rfl
      | ok positions =>
        dsimp only
        cases positions with
        | nil => exact List.findSomeM?_nil.symm
        | cons first rest =>
          have inEpoch : ∀ position ∈ first :: rest,
              computeEpochAtSlot preset position.1 = epoch :=
            fun _ mem => (mem_committeePositions positioned mem).1
          cases shuffleOk : attesterShuffle state epoch with
          -- Without the shuffle, each committee is computed alone.
          | error _ => rfl
          | ok pair =>
            obtain ⟨active, shuffled⟩ := pair
            exact findCommitteeOf_eq shuffleOk validatorIndex inEpoch
    · simp only [within, ↓reduceIte]

/-- A committee assignment is a committee of the epoch that holds the validator.

Its slot is in the epoch, and its index is below the committees of a slot. -/
theorem getCommitteeAssignment_sound {state : BeaconState preset fork} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    {slot : Slot}
    (h : getCommitteeAssignment config state epoch validatorIndex =
      .ok (some { committee, committeeIndex := index, slot })) :
    computeEpochAtSlot preset slot = epoch ∧ index < getCommitteeCountPerSlot config state epoch ∧
      getBeaconCommittee config state slot index = .ok committee ∧ validatorIndex ∈ committee := by
  rw [getCommitteeAssignment_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨positions, positioned, found⟩ := bind_ok_iff.mp h
    obtain ⟨⟨slot', index'⟩, mem, step⟩ := exists_of_findSomeM?_eq_ok_some found
    obtain ⟨committee', computed, step⟩ := bind_ok_iff.mp step
    rw [mapError_ok_iff] at computed
    by_cases member : validatorIndex ∈ committee'
    · simp only [member, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
        CommitteeAssignment.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      exact ⟨(mem_committeePositions positioned mem).1, (mem_committeePositions positioned mem).2,
        computed, member⟩
    · simp [member, pure, Except.pure] at step
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- An assignment is for an epoch at most one after the current epoch of its state. -/
theorem epoch_le_of_getCommitteeAssignment {state : BeaconState preset fork} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {assignment : CommitteeAssignment}
    (assigned : getCommitteeAssignment config state epoch validatorIndex = .ok (some assignment)) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  rw [getCommitteeAssignment_eq] at assigned
  obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp assigned
  obtain ⟨-, sum⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)
  split at rest
  · rename_i within
    have := UInt64.le_iff_toNat_le.mp within
    rw [UInt64.toNat_one] at sum
    omega
  · cases rest

/-- A committee assignment is the only committee of the epoch that holds the validator. -/
theorem getCommitteeAssignment_unique {state : BeaconState preset fork} {epoch : Epoch}
    -- The registry stays within its limit.
    (within : state.RegistryWithinLimit)
    -- The number of active validators times the number of committees of the epoch fits in 64 bits.
    (fits : (getActiveValidatorIndices state epoch).length *
      ((getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    {slot : Slot}
    -- The assignment of the validator is `committee`, at `index` and `slot`.
    (assigned :
      getCommitteeAssignment config state epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    {otherSlot : Slot} {otherIndex : CommitteeIndex} {otherCommittee : Array ValidatorIndex}
    -- The slot `otherSlot` is in the epoch.
    (otherEpoch : computeEpochAtSlot preset otherSlot = epoch)
    -- Any index below the count of committees per slot.
    (otherLt : otherIndex < getCommitteeCountPerSlot config state epoch)
    -- The committee at that slot and index.
    (otherComputed : getBeaconCommittee config state otherSlot otherIndex = .ok otherCommittee)
    -- That committee holds the validator.
    (otherMem : validatorIndex ∈ otherCommittee) :
    -- It has the slot and the index of the assignment.
    otherSlot = slot ∧ otherIndex = index := by
  obtain ⟨slotEpoch, indexLt, computed, member⟩ := getCommitteeAssignment_sound assigned
  subst otherEpoch
  exact eq_of_mem_getBeaconCommittee within (slotEpoch.symm) otherLt (slotEpoch ▸ indexLt) fits
    otherComputed computed otherMem member

/-- Each slot of an epoch, with an index below the committees of a slot, is a position of it.

An epoch must have at least one slot. -/
theorem mem_committeePositions_of_epoch {state : BeaconState preset fork} {epoch : Epoch}
    {positions : List (Slot × CommitteeIndex)} (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    (h : committeePositions config state epoch =
      .ok positions) {slot : Slot} {index : CommitteeIndex}
    (slotEpoch : computeEpochAtSlot preset slot = epoch)
    (indexLt : index < getCommitteeCountPerSlot config state epoch) :
    (slot, index) ∈ positions := by
  unfold committeePositions at h
  obtain ⟨slots, sloted, h⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at sloted
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨slot, mem_epochSlots_of_epoch positive sloted slotEpoch, index.toNat,
    UInt64.lt_iff_toNat_lt.mp indexLt, rfl, by simp⟩

/-- An epoch with slots has at least one committee position.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem committeePositions_ne_nil (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {epoch : Epoch}
    {positions : List (Slot × CommitteeIndex)} (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    (computed : committeePositions config state epoch = .ok positions) : positions ≠ [] := by
  unfold committeePositions at computed
  obtain ⟨slots, sloted, computed⟩ := bind_ok_iff.mp computed
  rw [mapError_ok_iff] at sloted
  obtain ⟨_, rfl⟩ := epochSlots_eq_ok_iff.mp sloted
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst positions
  have slotsPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have committeesPos : 0 < (getCommitteeCountPerSlot config state epoch).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot valid state epoch)
  intro empty
  have nil := List.flatMap_eq_nil_iff.mp empty
  have slotMem : epoch * preset.SLOTS_PER_EPOCH ∈
      (List.range preset.SLOTS_PER_EPOCH.toNat).map
        (fun offset => epoch * preset.SLOTS_PER_EPOCH + offset.toUInt64) := by
    apply List.mem_map.mpr
    exact ⟨0, List.mem_range.mpr slotsPos, by simp⟩
  have impossible := nil _ slotMem
  have size := congrArg List.length impossible
  simp only [List.length_map, List.length_range, List.length_nil] at size
  omega

/-- An active validator never gets the answer that it has no committee in its epoch.

The search may still fail, for an epoch too far ahead or a committee without a value.

It also fails for the epoch whose first slot plus the length of an epoch is `2^64`.

The seed of the epoch must have a value, and an epoch must have at least one slot.

The slots of the epoch must fit in 64 bits.

There must be at most `2^40` active validators.

Their number times the number of committees of the epoch must fit in 64 bits.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem getCommitteeAssignment_ne_none (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {epoch : Epoch}
    -- The seed of the epoch has a value.
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_BEACON_ATTESTER = .ok seed)
    -- An epoch has at least one slot.
    (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    -- Every slot of the epoch fits in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- There are at most `2^40` active validators.
    (small : (getActiveValidatorIndices state epoch).length ≤ 2 ^ 40)
    -- Their number times the number of committees of the epoch fits in 64 bits.
    (fits : (getActiveValidatorIndices state epoch).length *
      ((getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {validatorIndex : ValidatorIndex}
    -- The validator is active in the epoch.
    (active : validatorIndex ∈ getActiveValidatorIndices state epoch) :
    -- The search may fail, as when the next epoch starts at `2^64`, but never answers none.
    getCommitteeAssignment config state epoch validatorIndex ≠ .ok none := by
  intro h
  rw [getCommitteeAssignment_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨positions, positioned, found⟩ := bind_ok_iff.mp h
    have nonempty := committeePositions_ne_nil valid positive positioned
    obtain ⟨first, firstMem⟩ := List.exists_mem_of_ne_nil positions nonempty
    have firstStep := forall_of_findSomeM?_eq_ok_none found first firstMem
    obtain ⟨firstCommittee, firstOk, _⟩ := bind_ok_iff.mp firstStep
    rw [mapError_ok_iff] at firstOk
    have firstEpoch := (mem_committeePositions positioned firstMem).1
    -- The first committee read the active indices of the epoch with the check.
    have indicesFit := getActiveValidatorIndicesChecked_of_getBeaconCommittee firstOk
    rw [firstEpoch] at indicesFit
    by_cases rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256
    · obtain ⟨slot, index, committee, slotEpoch, indexLt, computed, mem⟩ :=
        exists_mem_getBeaconCommittee valid indicesFit seedOk positive slotsFit (.inr small) rounds
          fits active
      have step := forall_of_findSomeM?_eq_ok_none found (slot, index)
        (mem_committeePositions_of_epoch positive positioned slotEpoch indexLt)
      simp [computed, mem, Except.mapError, bind, Except.bind, pure, Except.pure] at step
    -- Above 256 rounds a nonempty committee has no value, yet the active validators fill one.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    have lengthPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
    have perPos : 0 < (getCommitteeCountPerSlot config state epoch).toNat :=
      UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot valid state epoch)
    have activePos := List.length_pos_of_mem active
    have countFits : (getCommitteeCountPerSlot config state epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ activePos) fits
    -- The sizes of the committees of the epoch add up to the active count, so one is nonempty.
    obtain ⟨position, positionLt, sized⟩ : ∃ position <
        (getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat,
        0 < Shuffle.committeeSize (getActiveValidatorIndices state epoch).length
          ((getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat)
          position := by
      apply Classical.byContradiction
      intro none
      have total := Shuffle.sum_committeeSize
        (size := (getActiveValidatorIndices state epoch).length) (Nat.mul_pos perPos lengthPos)
      rw [List.sum_eq_zero (fun size mem => by
        obtain ⟨position, inRange, rfl⟩ := List.mem_map.mp mem
        exact Nat.eq_zero_of_not_pos fun sized =>
          none ⟨position, List.mem_range.mp inRange, sized⟩)] at total
      omega
    obtain ⟨slot, index, slotEpoch, indexLt, committeeEq⟩ := exists_getBeaconCommittee_eq
      indicesFit seedOk slotsFit (Nat.lt_of_le_of_lt small (by decide)) countFits
      positionLt
    have step := forall_of_findSomeM?_eq_ok_none found (slot, index)
      (mem_committeePositions_of_epoch positive positioned slotEpoch indexLt)
    obtain ⟨committee, committeeOk, -⟩ := bind_ok_iff.mp step
    rw [mapError_ok_iff, committeeEq, mapError_ok_iff] at committeeOk
    have positionNat : (UInt64.ofNat position).toNat = position :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans positionLt countFits)
    have countNat : (getCommitteeCountPerSlot config state epoch * preset.SLOTS_PER_EPOCH).toNat =
        (getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt countFits]
    have size := size_of_computeCommittee committeeOk
    rw [positionNat, countNat] at size
    simp only [List.size_toArray] at size
    exact rounds (shuffleRoundCount_le_of_computeCommittee committeeOk (by omega))
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A search fails only with the error of one of its steps. -/
private theorem exists_of_findSomeM?_eq_error {ε α β : Type} {f : α → Except ε (Option β)}
    {fault : ε} : ∀ {l : List α}, l.findSomeM? f = .error fault → ∃ a ∈ l, f a = .error fault
  | [], failed => by simp [List.findSomeM?_nil, pure, Except.pure] at failed
  | a :: l, failed => by
    rw [List.findSomeM?_cons] at failed
    cases found : f a with
    | error _ =>
      simp only [found, bind, Except.bind, Except.error.injEq] at failed
      subst failed
      exact ⟨a, List.mem_cons_self, found⟩
    | ok result =>
      cases result with
      | some _ => simp [found, bind, Except.bind, pure, Except.pure] at failed
      | none =>
        simp only [found, bind, Except.bind] at failed
        obtain ⟨other, mem, otherFailed⟩ := exists_of_findSomeM?_eq_error failed
        exact ⟨other, List.mem_cons_of_mem _ mem, otherFailed⟩

/-- A search over committees fails only with the error of a committee that has no value. -/
private theorem findCommitteeOf_error {validatorIndex : ValidatorIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {fault : ValidatorDutyError} :
    ∀ {positions : List (Slot × CommitteeIndex)},
      findCommitteeOf preset validatorIndex perSlot active shuffled positions = .error fault →
      ∃ error, fault = .accessor error
  | [], failed => by simp [findCommitteeOf, pure, Except.pure] at failed
  | (slot, index) :: rest, failed => by
    rw [findCommitteeOf] at failed
    rcases bind_eq_error failed with refused | ⟨committee, -, failed⟩
    · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
      exact ⟨error, rfl⟩
    split at failed
    · cases failed
    · exact findCommitteeOf_error failed

/-- A search over committees succeeds when each committee that it may read has a value. -/
private theorem findCommitteeOf_exists {validatorIndex : ValidatorIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} :
    ∀ {positions : List (Slot × CommitteeIndex)},
      (∀ slot index, (slot, index) ∈ positions → ∃ committee,
        beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee) →
      ∃ found, findCommitteeOf preset validatorIndex perSlot active shuffled positions = .ok found
  | [], _ => ⟨none, rfl⟩
  | (slot, index) :: rest, cut => by
    obtain ⟨committee, committeeOk⟩ := cut slot index List.mem_cons_self
    rw [findCommitteeOf]
    simp only [committeeOk, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · exact findCommitteeOf_exists fun slot index mem =>
        cut slot index (List.mem_cons_of_mem _ mem)

/-- A committee assignment fails only in three ways.

The next epoch, the first slot or that slot plus an epoch overflows, with an arithmetic error.

A committee has no value, which gives the error of an accessor.

The epoch is after the next one, which gives the error that names both epochs. -/
theorem getCommitteeAssignment_error {state : BeaconState preset fork} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {fault : ValidatorDutyError}
    (failed : getCommitteeAssignment config state epoch validatorIndex = .error fault) :
    (∃ error, fault = .arith error) ∨ (∃ error, fault = .accessor error) ∨
      (getCurrentEpoch state).toNat + 1 < epoch.toNat ∧
        fault = .epochTooFar epoch (getCurrentEpoch state + 1) := by
  unfold getCommitteeAssignment at failed
  rcases bind_eq_error failed with refused | ⟨nextEpoch, nextOk, failed⟩
  · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
    exact .inl ⟨error, rfl⟩
  rw [mapError_ok_iff] at nextOk
  split at failed
  · rcases bind_eq_error failed with refused | ⟨positions, -, failed⟩
    · unfold committeePositions at refused
      rcases bind_eq_error refused with refused | ⟨_, -, refused⟩
      · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
        exact .inl ⟨error, rfl⟩
      · cases refused
    split at failed
    · cases failed
    split at failed
    · exact .inr (.inl (findCommitteeOf_error failed))
    -- Without the shuffle, the search fails with the error of one committee.
    · obtain ⟨_, -, failed⟩ := exists_of_findSomeM?_eq_error failed
      rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
      · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
        exact .inr (.inl ⟨error, rfl⟩)
      · cases failed
  · rename_i far
    cases failed
    obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp nextOk
    have next : nextEpoch = getCurrentEpoch state + 1 := by
      rw [addChecked_of_lt fits] at nextOk
      exact (Except.ok.inj nextOk).symm
    refine .inr (.inr ⟨?_, by rw [next]⟩)
    have farNat : ¬epoch.toNat ≤ nextEpoch.toNat := fun le => far (UInt64.le_iff_toNat_le.mpr le)
    simp at sum
    omega

/-- A committee assignment succeeds for an epoch at most the next one, under bounds.

It needs the next epoch, and the first slot after the epoch, to fit in 64 bits.

It needs the epoch plus the length of the history of mixes to fit as well.

It needs a seed lookahead shorter than that history, and at most `2^40` validators in the registry.

It needs one more than their number times a bound on the committees of an epoch to be below `2^64`.

The bound is one more than the most committees of a slot, times the slots of an epoch.

It needs at most 256 rounds of the shuffle.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem getCommitteeAssignment_exists (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {epoch : Epoch}
    -- The next epoch fits in 64 bits.
    {validatorIndex : ValidatorIndex} (next : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The epoch is at most the next one.
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    -- The first slot after the epoch fits in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch plus the length of the history of mixes fits in 64 bits.
    (seedRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- Their number times (most committees per slot + 1) times the slots of an epoch is below 2^64.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    -- The assignment has a value.
    ∃ assignment, getCommitteeAssignment config state epoch validatorIndex = .ok assignment := by
  have nextFits : (getCurrentEpoch state).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    simpa using next
  have within : epoch ≤ getCurrentEpoch state + 1 := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt nextFits]
    simpa using near
  have slotsEnd : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64 := by
    rw [Nat.succ_mul] at slotsFit
    exact slotsFit
  have slotsOk := epochSlots_eq_ok_iff.mpr ⟨slotsEnd, rfl⟩
  obtain ⟨shuffled, shuffleOk⟩ := attesterShuffle_ok_of_le (state := state) (epoch := epoch)
    seedRoom lookahead few rounds
  obtain ⟨countFits, activeFits⟩ := committeeCount_fits valid (state := state) epoch committeeRoom
  cases positioned : committeePositions config state epoch with
  | error fault =>
    simp [committeePositions, slotsOk, Except.mapError, bind, Except.bind, pure,
      Except.pure] at positioned
  | ok positions =>
    unfold getCommitteeAssignment
    rcases positions with _ | ⟨first, rest⟩ <;>
      simp only [addChecked_of_lt nextFits, positioned, shuffleOk, within, Except.mapError, bind,
        Except.bind, ↓reduceIte]
    · exact ⟨none, rfl⟩
    -- A listed position has a slot, so an epoch has at least one.
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
      refine Nat.pos_of_ne_zero fun zero => ?_
      have empty : committeePositions config state epoch = .ok [] := by
        simp [committeePositions, slotsOk, zero, Except.mapError, bind, Except.bind, pure,
          Except.pure]
      rw [positioned] at empty
      cases empty
    refine findCommitteeOf_exists fun slot index mem => ?_
    obtain ⟨-, indexLt⟩ := mem_committeePositions positioned mem
    exact beaconCommitteeOf_ok_of_lt positive countFits
      (by rw [List.size_toArray]; exact activeFits) indexLt
      (inBounds_of_attesterShuffle shuffleOk)

/-! ## Proposer and sync committee duties -/

/-- The check of a proposer succeeds exactly when the proposer index of the state exists.

It then returns whether that index is the validator. -/
theorem isProposer_ok_iff {state : BeaconState preset fork} {validatorIndex : ValidatorIndex}
    {b : Bool} :
    isProposer state validatorIndex = .ok b ↔
      ∃ proposer, getBeaconProposerIndex state = .ok proposer ∧
        (proposer == validatorIndex) = b := by
  unfold isProposer
  rw [bind_ok_iff]
  simp only [mapError_ok_iff, pure, Except.pure, Except.ok.injEq]

/-- A validator is the proposer exactly when it is the proposer index of the state. -/
theorem isProposer_eq_ok_true_iff {state : BeaconState preset fork}
    {validatorIndex : ValidatorIndex} :
    isProposer state validatorIndex = .ok true ↔
      getBeaconProposerIndex state = .ok validatorIndex := by
  rw [isProposer_ok_iff]
  constructor
  · rintro ⟨proposer, found, eq⟩
    rw [beq_iff_eq] at eq
    exact eq ▸ found
  · intro found
    exact ⟨validatorIndex, found, beq_self_eq_true _⟩

/-- A validator other than the proposer index of the state gets the answer that it does not propose.

The proposer index must exist. -/
theorem isProposer_eq_ok_false_of_ne {state : BeaconState preset fork}
    {validatorIndex proposer : ValidatorIndex}
    (found : getBeaconProposerIndex state = .ok proposer) (ne : proposer ≠ validatorIndex) :
    isProposer state validatorIndex = .ok false :=
  isProposer_ok_iff.mpr ⟨proposer, found, by simpa using ne⟩

/-- The check of a proposer fails exactly when the proposer index of the state fails.

It fails with the same error, as an accessor error. -/
theorem isProposer_eq_error_iff {state : BeaconState preset fork}
    {validatorIndex : ValidatorIndex} {e : ValidatorDutyError} :
    isProposer state validatorIndex = .error e ↔
      ∃ accessorError, getBeaconProposerIndex state = .error accessorError ∧
        e = .accessor accessorError := by
  unfold isProposer
  cases found : getBeaconProposerIndex state with
  | ok proposer => simp [bind, Except.bind, Except.mapError, pure, Except.pure]
  | error accessorError =>
    simp [bind, Except.bind, Except.mapError, eq_comm]

/-- The seat check succeeds exactly when the period is the current one or the next. -/
theorem isAssignedToSyncCommittee_ok_iff {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} (early : fork < .pq) {epoch : Epoch} {validatorIndex : ValidatorIndex}
    {b : Bool} :
    -- The seat check answers `b` exactly when these hold.
    isAssignedToSyncCommittee state altair epoch validatorIndex = .ok b ↔
      -- The next period does not overflow.
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1 < 2 ^ 64 ∧
      -- The validator exists.
      ∃ validator, getValidator state validatorIndex = .ok validator ∧
        -- The period is the current one, and `b` says whether its key is in the current committee.
        ((computeSyncCommitteePeriod preset epoch =
            computeSyncCommitteePeriod preset (getCurrentEpoch state) ∧
          (state.currentSyncCommittee ⟨altair, early⟩).value.pubkeys.contains validator.pubkey =
            b) ∨
        -- Or the period is the next one, and `b` says whether its key is in the next committee.
        (computeSyncCommitteePeriod preset epoch =
            computeSyncCommitteePeriod preset (getCurrentEpoch state) + 1 ∧
          (state.nextSyncCommittee ⟨altair, early⟩).value.pubkeys.contains validator.pubkey =
            b)) := by
  unfold isAssignedToSyncCommittee
  simp only [early, ↓reduceDIte, bind_ok_iff, mapError_ok_iff]
  generalize computeSyncCommitteePeriod preset epoch = p
  generalize computeSyncCommitteePeriod preset (getCurrentEpoch state) = c
  -- The next period of `c`, when it exists, is `c + 1`.
  have next : ∀ a : UInt64, addChecked c 1 = .ok a ↔ c.toNat + 1 < 2 ^ 64 ∧ a = c + 1 := by
    intro a
    rw [addChecked_ok_iff]
    constructor
    · rintro ⟨fits, sum⟩
      refine ⟨by simpa using fits, UInt64.toNat_inj.mp ?_⟩
      rw [toNat_add_of_lt (by simpa using fits), sum]
    · rintro ⟨fits, rfl⟩
      exact ⟨by simpa using fits, toNat_add_of_lt (by simpa using fits)⟩
  have ne : c + 1 ≠ c := by
    intro eq
    have := congrArg UInt64.toNat eq
    rw [UInt64.toNat_add] at this
    have := c.toNat_lt
    simp at *
  constructor
  · rintro ⟨a, added, h⟩
    obtain ⟨fits, rfl⟩ := (next a).mp added
    refine ⟨fits, ?_⟩
    by_cases hp : p = c ∨ p = c + 1
    · simp only [hp, ↓reduceIte] at h
      obtain ⟨validator, found, h⟩ := bind_ok_iff.mp h
      rw [mapError_ok_iff] at found
      refine ⟨validator, found, ?_⟩
      rcases hp with rfl | rfl
      · simp [pure, Except.pure] at h
        exact Or.inl ⟨rfl, h⟩
      · simp [ne, pure, Except.pure] at h
        exact Or.inr ⟨rfl, h⟩
    · simp only [hp, ↓reduceIte] at h
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · rintro ⟨fits, validator, found, h⟩
    refine ⟨c + 1, (next _).mpr ⟨fits, rfl⟩, ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simp only [true_or, ↓reduceIte]
      refine bind_ok_iff.mpr ⟨validator, (mapError_ok_iff).mpr found, ?_⟩
      simpa [pure, Except.pure] using h
    · simp only [or_true, ↓reduceIte]
      refine bind_ok_iff.mpr ⟨validator, (mapError_ok_iff).mpr found, ?_⟩
      simpa [ne, pure, Except.pure] using h

/-- From PQ no validator serves on a sync committee, at any epoch.

PQ removes the sync committees, so the answer needs neither the period nor the validator. -/
theorem isAssignedToSyncCommittee_of_pq {state : BeaconState preset fork}
    {altair : .altair ≤ fork} (pq : .pq ≤ fork) (epoch : Epoch) (validatorIndex : ValidatorIndex) :
    isAssignedToSyncCommittee state altair epoch validatorIndex = .ok false := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  simp [isAssignedToSyncCommittee, notBefore, pure, Except.pure]

/-- A period other than the current one and the next is out of range. -/
theorem isAssignedToSyncCommittee_eq_error_of_ne {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} (early : fork < .pq) {epoch : Epoch} {validatorIndex : ValidatorIndex}
    -- The next period does not overflow.
    (fits : (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1 < 2 ^ 64)
    -- The period of the epoch is not the current one.
    (notCurrent : computeSyncCommitteePeriod preset epoch ≠
      computeSyncCommitteePeriod preset (getCurrentEpoch state))
    -- The period of the epoch is not the next one.
    (notNext : computeSyncCommitteePeriod preset epoch ≠
      computeSyncCommitteePeriod preset (getCurrentEpoch state) + 1) :
    -- The seat check fails with the period out of range.
    isAssignedToSyncCommittee state altair epoch validatorIndex =
      .error (.periodOutOfRange (computeSyncCommitteePeriod preset epoch)
        (computeSyncCommitteePeriod preset (getCurrentEpoch state))) := by
  unfold isAssignedToSyncCommittee
  simp only [early, ↓reduceDIte]
  have : ¬(computeSyncCommitteePeriod preset epoch =
      computeSyncCommitteePeriod preset (getCurrentEpoch state) ∨
    computeSyncCommitteePeriod preset epoch =
      computeSyncCommitteePeriod preset (getCurrentEpoch state) + 1) := by
    rintro (h | h)
    exacts [notCurrent h, notNext h]
  have added := addChecked_of_lt (a := computeSyncCommitteePeriod preset (getCurrentEpoch state))
    (b := 1) (by simpa using fits)
  simp [this, added, Except.mapError, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-! ## Sync committee subnets -/

/-- The subnets of a key come once each. -/
theorem syncSubnetsOfPubkey_nodup (committee : SyncCommittee preset) (pubkey : BLSPubkey) :
    (syncSubnetsOfPubkey committee pubkey).Nodup :=
  Base.nodup_eraseDups _

/-- The subnets of a validator for a slot come from the committee that signs in that slot. -/
theorem computeSubnetsForSyncCommittee_ok {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {slot : Slot} {validatorIndex : ValidatorIndex}
    {subnets : List UInt64}
    -- The subnets of the validator for the slot are `subnets`.
    (h : computeSubnetsForSyncCommittee state altair slot validatorIndex = .ok subnets) :
    -- The committee that signs in the slot is some `committee`.
    ∃ committee validator, syncCommitteeAtSlot state altair slot = some committee ∧
      -- The validator exists.
      getValidator state validatorIndex = .ok validator ∧
      -- The subnets come once each, in strictly increasing order.
      subnets.Pairwise (· < ·) ∧
      -- A subnet is among them exactly when a seat of the key falls in its subcommittee.
      ∀ subnet, subnet ∈ subnets ↔
        ∃ position, committee.pubkeys.toList[position]? = some validator.pubkey ∧
          (position / syncSubcommitteeSize preset).toUInt64 = subnet := by
  unfold computeSubnetsForSyncCommittee at h
  obtain ⟨nextSlot, nextOk, h⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at nextOk
  cases seats : syncCommitteeOfPeriod state altair
      (computeSyncCommitteePeriodAtSlot preset nextSlot) with
  | none => simp [seats, throw, throwThe, MonadExceptOf.throw] at h
  | some committee =>
  simp only [seats] at h
  have committed : syncCommitteeAtSlot state altair slot = some committee := by
    simp [syncCommitteeAtSlot, nextOk, Except.toOption, seats]
  obtain ⟨validator, validated, h⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at validated
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨committee, validator, committed, validated, ?_, fun subnet => ?_⟩
  · -- Sorted and without repeats, so strictly increasing.
    have nodup : (List.mergeSort (syncSubnetsOfPubkey committee validator.pubkey)
        (· ≤ ·)).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr (syncSubnetsOfPubkey_nodup _ _)
    have sorted := List.pairwise_mergeSort (le := fun a b : UInt64 => decide (a ≤ b))
      (by intro a b c; simpa using UInt64.le_trans) (by intro a b; simpa using UInt64.le_total a b)
      (syncSubnetsOfPubkey committee validator.pubkey)
    exact (sorted.and nodup).imp fun ⟨hle, hne⟩ => UInt64.lt_of_le_of_ne (by simpa using hle) hne
  · rw [(List.mergeSort_perm _ _).mem_iff, mem_syncSubnetsOfPubkey]

/-- A validator of a state that holds the committee of a slot gets the subnets of its seats. -/
theorem computeSubnetsForSyncCommittee_of_seat {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {slot : Slot} {validatorIndex : ValidatorIndex}
    {committee : SyncCommittee preset} {validator : Validator}
    (seats : syncCommitteeAtSlot state altair slot = some committee)
    (found : getValidator state validatorIndex = .ok validator) :
    computeSubnetsForSyncCommittee state altair slot validatorIndex =
      .ok ((syncSubnetsOfPubkey committee validator.pubkey).mergeSort (· ≤ ·)) := by
  unfold syncCommitteeAtSlot at seats
  cases next : addChecked slot 1 with
  | error => simp [next, Except.toOption] at seats
  | ok nextSlot =>
    simp only [next, Except.toOption, Option.bind_eq_bind, Option.bind_some] at seats
    simp [computeSubnetsForSyncCommittee, next, seats, found, Except.mapError, bind, Except.bind,
      pure, Except.pure]

/-! ## Gloas duties -/

/-- A slot that the search returns is one of its slots, whose committee holds the validator. -/
theorem findPtcSlot_sound {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} :
    ∀ {slots : List Slot} {slot : Slot},
      findPtcSlot config state gloas validatorIndex slots = .ok (some slot) →
      slot ∈ slots ∧ ∃ committee, getPtc config state gloas slot = .ok committee ∧
        validatorIndex ∈ committee.toList
  | [], _, h => by simp [findPtcSlot, pure, Except.pure] at h
  | first :: rest, slot, h => by
    unfold findPtcSlot at h
    obtain ⟨committee, computed, h⟩ := bind_ok_iff.mp h
    rw [mapError_ok_iff] at computed
    split at h
    · rename_i mem
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, committee, computed, mem⟩
    · obtain ⟨mem, found⟩ := findPtcSlot_sound h
      exact ⟨List.mem_cons_of_mem _ mem, found⟩

/-- When the search finds no slot, the committee of each of its slots leaves the validator out. -/
theorem not_mem_of_findPtcSlot_none {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} :
    ∀ {slots : List Slot}, findPtcSlot config state gloas validatorIndex slots = .ok none →
      ∀ slot ∈ slots, ∀ committee, getPtc config state gloas slot = .ok committee →
        validatorIndex ∉ committee.toList
  | [], _, _, mem => by simp at mem
  | first :: rest, h, slot, mem => by
    unfold findPtcSlot at h
    obtain ⟨committee, computed, h⟩ := bind_ok_iff.mp h
    rw [mapError_ok_iff] at computed
    split at h
    · simp [pure, Except.pure] at h
    · rename_i notMem
      rcases List.mem_cons.mp mem with rfl | mem
      · intro other computed'
        rw [computed, Except.ok.injEq] at computed'
        exact computed' ▸ notMem
      · exact not_mem_of_findPtcSlot_none h slot mem

/-- Along increasing slots, no committee before the slot that the search finds has the validator. -/
theorem not_mem_of_findPtcSlot_lt {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} :
    ∀ {slots : List Slot} {slot : Slot}, slots.Pairwise (· < ·) →
      findPtcSlot config state gloas validatorIndex slots = .ok (some slot) →
      ∀ earlier ∈ slots, earlier < slot → ∀ committee,
        getPtc config state gloas earlier = .ok committee → validatorIndex ∉ committee.toList
  | [], _, _, _, _, mem => by simp at mem
  | first :: rest, slot, sorted, h, earlier, mem => by
    rw [List.pairwise_cons] at sorted
    unfold findPtcSlot at h
    obtain ⟨committee, computed, h⟩ := bind_ok_iff.mp h
    rw [mapError_ok_iff] at computed
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      intro before
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd before (UInt64.lt_irrefl _)
      · exact absurd (UInt64.lt_trans before (sorted.1 _ mem)) (UInt64.lt_irrefl _)
    · rename_i notMem
      rcases List.mem_cons.mp mem with rfl | mem
      · intro _ other computed'
        rw [computed, Except.ok.injEq] at computed'
        exact computed' ▸ notMem
      · exact not_mem_of_findPtcSlot_lt sorted.2 h earlier mem

/-- From Gloas: a payload timeliness assignment is the first slot of the epoch that seats it. -/
theorem getPtcAssignment_sound {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {validatorIndex : ValidatorIndex} {slot : Slot}
    -- The assignment of the validator in the epoch is `slot`.
    (h : getPtcAssignment config state gloas epoch validatorIndex = .ok (some slot)) :
    -- The slot is in the epoch.
    computeEpochAtSlot preset slot = epoch ∧
      -- Its committee holds the validator.
      (∃ committee, getPtc config state gloas slot = .ok committee ∧
        validatorIndex ∈ committee.toList) ∧
      -- No committee of an earlier slot of the epoch holds it.
      ∀ earlier, computeEpochAtSlot preset earlier = epoch → earlier < slot → ∀ committee,
        getPtc config state gloas earlier = .ok committee → validatorIndex ∉ committee.toList := by
  unfold getPtcAssignment at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨slots, sloted, found⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at sloted
  obtain ⟨mem, held⟩ := findPtcSlot_sound found
  -- An epoch with a slot has at least one slot, so each of its slots is among them.
  have positive : preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro zero
    obtain ⟨_, rfl⟩ := epochSlots_eq_ok_iff.mp sloted
    simp [zero] at mem
  refine ⟨mem_epochSlots sloted mem, held, fun earlier earlierEpoch before =>
    not_mem_of_findPtcSlot_lt (epochSlots_pairwise sloted) found earlier
      (mem_epochSlots_of_epoch positive sloted earlierEpoch) before⟩

/-- From Gloas: a payload timeliness assignment needs the last epoch of the lookahead in 64 bits. -/
theorem getPtcAssignment_fits {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {validatorIndex : ValidatorIndex}
    {assignment : Option Slot}
    (h : getPtcAssignment config state gloas epoch validatorIndex = .ok assignment) :
    (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
  unfold getPtcAssignment at h
  obtain ⟨_, lastOk, -⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at lastOk
  exact (addChecked_ok_iff.mp lastOk).1

/-- From Gloas: a validator with no payload timeliness assignment is in no committee that epoch. -/
theorem not_mem_of_getPtcAssignment_none {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {validatorIndex : ValidatorIndex}
    -- An epoch has at least one slot.
    (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The validator has no assignment in the epoch.
    (h : getPtcAssignment config state gloas epoch validatorIndex = .ok none) {slot : Slot}
    -- A slot of the epoch.
    (slotEpoch : computeEpochAtSlot preset slot = epoch)
    {committee : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot.
    (computed : getPtc config state gloas slot = .ok committee) :
    -- The committee does not hold the validator.
    validatorIndex ∉ committee.toList := by
  unfold getPtcAssignment at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨slots, sloted, found⟩ := bind_ok_iff.mp h
  rw [mapError_ok_iff] at sloted
  exact not_mem_of_findPtcSlot_none found slot (mem_epochSlots_of_epoch positive sloted slotEpoch)
    committee computed

/-- A search over payload timeliness committees fails only with the error of a committee. -/
private theorem findPtcSlot_error {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} {fault : ValidatorDutyError} :
    ∀ {slots : List Slot}, findPtcSlot config state gloas validatorIndex slots = .error fault →
      ∃ error, fault = .accessor error
  | [], failed => by simp [findPtcSlot, pure, Except.pure] at failed
  | first :: rest, failed => by
    unfold findPtcSlot at failed
    rcases bind_eq_error failed with refused | ⟨committee, -, failed⟩
    · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
      exact ⟨error, rfl⟩
    split at failed
    · cases failed
    · exact findPtcSlot_error failed

/-- A search over payload timeliness committees succeeds when each of them has a value. -/
private theorem findPtcSlot_exists {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} :
    ∀ {slots : List Slot},
      (∀ slot ∈ slots, ∃ committee, getPtc config state gloas slot = .ok committee) →
      ∃ found, findPtcSlot config state gloas validatorIndex slots = .ok found
  | [], _ => ⟨none, rfl⟩
  | first :: rest, read => by
    obtain ⟨committee, committeeOk⟩ := read first List.mem_cons_self
    rw [findPtcSlot]
    simp only [committeeOk, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · exact findPtcSlot_exists fun slot mem => read slot (List.mem_cons_of_mem _ mem)

/-- From Gloas, a payload timeliness assignment fails only in three ways.

The last epoch, the first slot or that slot plus an epoch overflows, with an arithmetic error.

The committee of a slot has no value, which gives the error of an accessor.

The epoch is past the seed lookahead, which gives the error that names it with the last epoch. -/
theorem getPtcAssignment_error {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {validatorIndex : ValidatorIndex}
    {fault : ValidatorDutyError}
    (failed : getPtcAssignment config state gloas epoch validatorIndex = .error fault) :
    (∃ error, fault = .arith error) ∨ (∃ error, fault = .accessor error) ∨
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat ∧
        fault = .epochTooFar epoch (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD) := by
  unfold getPtcAssignment at failed
  rcases bind_eq_error failed with refused | ⟨maxEpoch, maxOk, failed⟩
  · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
    exact .inl ⟨error, rfl⟩
  rw [mapError_ok_iff] at maxOk
  dsimp only at failed
  split at failed
  · rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · obtain ⟨error, -, rfl⟩ := mapError_eq_error refused
      exact .inl ⟨error, rfl⟩
    · exact .inr (.inl (findPtcSlot_error failed))
  · rename_i late
    cases failed
    obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp maxOk
    have last : maxEpoch = getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
      rw [addChecked_of_lt fits] at maxOk
      exact (Except.ok.inj maxOk).symm
    refine .inr (.inr ⟨?_, by rw [last]⟩)
    have lateNat : ¬epoch.toNat ≤ maxEpoch.toNat := fun le => late (UInt64.le_iff_toNat_le.mpr le)
    omega

/-- From Gloas, a payload timeliness assignment for an epoch past the seed lookahead fails.

The error names the epoch and the last epoch of the lookahead. -/
theorem getPtcAssignment_too_far {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {validatorIndex : ValidatorIndex}
    (late : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat) :
    getPtcAssignment config state gloas epoch validatorIndex =
      .error (.epochTooFar epoch (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD)) := by
  have fits := Nat.lt_trans late epoch.toNat_lt
  have beyond : ¬epoch ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    omega
  simp [getPtcAssignment, addChecked_of_lt fits, beyond, Except.mapError, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- From Gloas, a payload timeliness assignment succeeds for an epoch that the window covers. -/
theorem getPtcAssignment_exists {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {epoch : Epoch} {validatorIndex : ValidatorIndex}
    -- The epoch is at least the Gloas fork epoch.
    (forkLe : config.GLOAS_FORK_EPOCH ≤ epoch)
    -- The epoch is at least the one before the current epoch.
    (recent : (getCurrentEpoch state).toNat ≤ epoch.toNat + 1)
    -- The epoch is at most the last epoch of the seed lookahead.
    (lookahead : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- That last epoch fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The first slot after the epoch fits in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The assignment has a value.
    ∃ slot, getPtcAssignment config state gloas epoch validatorIndex = .ok slot := by
  have within : epoch ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    exact lookahead
  have slotsEnd : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64 := by
    rw [Nat.succ_mul] at slotsFit
    exact slotsFit
  obtain ⟨slots, slotsOk⟩ : ∃ slots, epochSlots preset epoch = .ok slots :=
    ⟨_, epochSlots_eq_ok_iff.mpr ⟨slotsEnd, rfl⟩⟩
  -- Each slot of the epoch is covered by the window, so its committee is read.
  obtain ⟨found, foundOk⟩ := findPtcSlot_exists (config := config) (gloas := gloas)
    (validatorIndex := validatorIndex) (slots := slots) fun slot mem => by
      have slotEpoch := mem_epochSlots slotsOk mem
      obtain ⟨-, listed⟩ := epochSlots_eq_ok_iff.mp slotsOk
      rw [listed, List.mem_map] at mem
      obtain ⟨offset, offsetLt, -⟩ := mem
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (List.mem_range.mp offsetLt)
      rw [← slotEpoch] at forkLe recent lookahead
      exact getPtc_exists gloas positive fits windowFits forkLe recent lookahead
  refine ⟨found, ?_⟩
  simp only [getPtcAssignment, addChecked_of_lt fits, within, slotsOk, foundOk, Except.mapError,
    bind, Except.bind, ↓reduceIte]

/-- From Gloas: the upcoming proposal slots are the later slots that the validator proposes. -/
theorem getUpcomingProposalSlots_spec {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {validatorIndex : ValidatorIndex} {slots : List Slot}
    -- The upcoming proposal slots of the validator are `slots`.
    (h : getUpcomingProposalSlots state gloas validatorIndex = .ok slots) {start : Slot}
    -- The first slot of the current epoch is `start`.
    (started : computeStartSlotAtEpoch preset (getCurrentEpoch state) = .ok start) :
    -- A slot is among them exactly when it is `start` plus an offset in the lookahead.
    (∀ slot, slot ∈ slots ↔ ∃ offset : Fin ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat), slot.toNat = start.toNat + offset.val ∧
        -- The slot is after the slot of the state.
        state.slot < slot ∧
        -- The proposer at that offset of the lookahead is the validator.
        (state.proposerLookahead (Nat.le_trans (by decide) gloas))[offset] = validatorIndex) ∧
      -- The slots strictly increase.
      slots.Pairwise (· < ·) := by
  unfold getUpcomingProposalSlots at h
  rw [started] at h
  simp only [Except.mapError, bind, Except.bind, -Nat.reducePow] at h
  generalize lookahead : state.proposerLookahead (Nat.le_trans (by decide) gloas) = proposers
    at h ⊢
  cases made : (List.finRange proposers.size).mapM fun offset =>
      (if start.toNat + offset.val < 2 ^ 64 then
        Except.ok (start + offset.val.toUInt64, proposers[offset])
      else Except.error (ValidatorDutyError.arith .overflow)) with
  | error e => simp only [made, reduceCtorEq] at h
  | ok pairs =>
    simp only [made, pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- Every offset gives a 64-bit slot, so the pairs are the slots with their proposers.
    have fits : ∀ offset ∈ List.finRange proposers.size, start.toNat + offset.val < 2 ^ 64 :=
      fun offset mem => by
        obtain ⟨pair, step⟩ := mapM_ok_of_mem made offset mem
        by_contra big
        simp only [big, ite_false, reduceCtorEq, -Nat.reducePow] at step
    have pairsEq : pairs = (List.finRange proposers.size).map fun offset =>
        (start + offset.val.toUInt64, proposers[offset]) := by
      have each : ∀ offset ∈ List.finRange proposers.size,
          (if start.toNat + offset.val < 2 ^ 64 then
            Except.ok (start + offset.val.toUInt64, proposers[offset])
          else Except.error (ValidatorDutyError.arith .overflow)) =
            Except.ok (start + offset.val.toUInt64, proposers[offset]) := fun offset mem =>
        by rw [ite_eq_left_iff]; exact fun big => absurd (fits offset mem) big
      have := mapM_eq_ok_map each
      exact Except.ok.inj (made.symm.trans this)
    subst pairsEq
    have toNat : ∀ offset : Fin proposers.size,
        (start + offset.val.toUInt64).toNat = start.toNat + offset.val := fun offset => by
      have small := fits offset (List.mem_finRange offset)
      have offsetSmall : offset.val < 2 ^ 64 := by omega
      rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt offsetSmall,
        Nat.mod_eq_of_lt small]
    refine ⟨fun slot => ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨pair, ⟨⟨offset, rfl⟩, later, named⟩, rfl⟩
        exact ⟨offset, toNat offset, later, named⟩
      · rintro ⟨offset, slotNat, later, named⟩
        have slotEq : slot = start + offset.val.toUInt64 :=
          UInt64.toNat_inj.mp (slotNat.trans (toNat offset).symm)
        subst slotEq
        exact ⟨_, ⟨⟨offset, rfl⟩, later, named⟩, rfl⟩
    · refine List.Pairwise.map _ (fun a b lt => lt) ?_
      refine List.Pairwise.sublist List.filter_sublist ?_
      rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {a b} lt => ?_
      show start + a.val.toUInt64 < start + b.val.toUInt64
      rw [UInt64.lt_iff_toNat_lt, toNat a, toNat b]
      exact Nat.add_lt_add_left lt _

/-- From Gloas: a signed payload attestation message passes the check at the epoch of its slot. -/
theorem isValidSignatureAtSlot_getPayloadAttestationMessageSignature
    {config : Config} {state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    {key : Signatures.SecretKey} {signature : BLSSignature}
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature) :
    isValidSignatureAtSlot config .bls state DOMAIN_PTC_ATTESTER message.data.slot message.data
      (Signatures.skToPk key) signature = .ok true :=
  isValidSignatureAtEpoch_of_signAtEpoch signed

/-- From Gloas: a signed payload attestation message passes the fork-choice signature check. -/
theorem isValidIndexedPayloadAttestation_getPayloadAttestationMessageSignature
    {config : Config} {state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The signature is the one the validator makes for the message with the secret key.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- The registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- That validator has the public key of the secret key.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The committee has at least one seat.
    (bound : 0 < preset.PTC_SIZE.toNat) :
    -- The check passes on the indexed vote whose one signer is the validator.
    isValidIndexedPayloadAttestation config .bls state
      ⟨⟨#[message.validatorIndex], by simpa using Nat.succ_le_of_lt bound⟩, message.data,
        signature⟩ = .ok true := by
  unfold getPayloadAttestationMessageSignature signAtEpoch at signed
  -- Split the binds with lemmas, so the kernel never evaluates the signature.
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at domained rooted signs
  have verifies := Signatures.fastAggregateVerify_sign key (bytesOfVector root) signs
  unfold isValidIndexedPayloadAttestation
  simp only [List.mergeSort_singleton, List.toArray, ne_eq, not_true_eq_false, or_false,
    reduceCtorEq, ite_false, liftAccessor, liftSsz, domained, rooted, Except.mapError, bind,
    Except.bind, pure, Except.pure, List.mapM_toArray]
  simp only [List.mapM_cons, List.mapM_nil, found, keyed, bind, Except.bind, pure, Except.pure,
    SignatureChecks.bls]
  exact congrArg Except.ok verifies

/-- From Gloas: a signed payload attestation message of the current slot passes the wire checks. -/
theorem validatePtcMessage_getPayloadAttestationMessageSignature
    {config : Config} {store : Store preset} {state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The signature is the one the validator makes for the message with the secret key.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- The registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- That validator has the public key of the secret key.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The committee has at least one seat.
    (bound : 0 < (ptcSize preset fork).toNat)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) (before : fork < .pq) :
    -- The checks, which read only the slot and the signature, pass; the handler needs more.
    store.validatePtcMessage config .bls state { message with signature := fun _ => signature }
      bound = .ok () := by
  have valid :=
    isValidIndexedPayloadAttestation_getPayloadAttestationMessageSignature signed found keyed
      (ptcSize_of_lt_pq (preset := preset) before ▸ bound)
  unfold Store.validatePtcMessage
  simp only [current, bind, Except.bind, ne_eq, not_true_eq_false, ite_false, before,
    ↓reduceDIte, valid, Except.mapError, pure, Except.pure]
  rfl

/-- From PQ: a signed payload attestation of the current slot passes the wire checks.

These checks of the fork choice read only the slot of the message and its signature.

The validator's leanXMSS key must accept the signatures of the secret key at the leaf used. -/
theorem validatePtcMessage_getPayloadAttestationMessageXmssSignature
    {store : Store preset} {state : BeaconState preset fork} {checks : SignatureChecks}
    {prover : XMSSProver} {message : PayloadAttestationMessage fork} {key : Bytes32}
    {leaf : UInt64} {signature : XMSSSignature} (pq : .pq ≤ fork)
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature)
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    (keyPair : ∀ root,
      checks.xmss.verify validator.xmssPubkey root (prover.sign key leaf root) = true)
    (bound : 0 < (ptcSize preset fork).toNat)
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    store.validatePtcMessage config checks state
      { message with xmssSignature := fun _ => signature } bound = .ok () := by
  unfold getPayloadAttestationMessageXmssSignature at signed
  obtain ⟨domain, root, domained, rooted, signs⟩ := xmssSignAtEpoch_ok signed
  have notBefore : ¬fork < .pq := Nat.not_lt_of_le pq
  unfold Store.validatePtcMessage
  simp only [current, bind, Except.bind, ne_eq, not_true_eq_false, ite_false, notBefore,
    ↓reduceDIte, found, domained, rooted, Except.mapError, pure, Except.pure]
  simp [SignatureChecks.verifyAt, notBefore, signs, keyPair]

/-- From Gloas: the handler records the votes of a member whose message passes the wire checks. -/
theorem onPayloadAttestationMessage_of_validatePtcMessage
    -- The fork is Gloas or later.
    {checks : SignatureChecks} {store : Store preset} {gloas : .glamsterdam ≤ fork}
    {state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    -- The message names a known block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot, as the state of the block reads it, is `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator holds a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- The checks of a message from the wire pass.
    (valid : ∀ bound, store.validatePtcMessage config checks state message bound = .ok ())
    -- The message came from the wire or from a block.
    (isFromBlock : Bool) :
    -- The handler records the votes of the message at each position of the validator.
    store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) := by
  -- The seat gives a first position.
  obtain ⟨index, inside, seat⟩ := List.getElem_of_mem member
  have position : (⟨index, by simpa using inside⟩ : Fin (ptcSize preset fork).toNat) ∈
      ptcPositions ptc message.validatorIndex := by
    simp [ptcPositions, ← seat]
  obtain ⟨first, rest, positions⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem position)
  have stateOk : store.forkedBlockState message.data.beaconBlockRoot = .ok ⟨fork, state⟩ := by
    simp [Store.forkedBlockState, known, pure, Except.pure]
  unfold Store.onPayloadAttestationMessage
  rw [atSlot] at seated
  simp only [stateOk, atSlot, gloas, seated, positions, valid, bind, Except.bind, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte, Except.mapError, List.head?_cons, Option.elim,
    pure, Except.pure, ite_self]

/-- From Gloas: the handler takes a signed payload attestation message of a committee member. -/
theorem onPayloadAttestationMessage_getPayloadAttestationMessageSignature
    -- The fork is Gloas or later.
    {config : Config} {store : Store preset} {gloas : .glamsterdam ≤ fork}
    {state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    {key : Signatures.SecretKey} {signature : BLSSignature}
    -- The message names a known block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot, as the state of the block reads it, is `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator holds a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- The validator signs the message under the state of the block.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- In that state, the registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- That validator has the public key of the secret key.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) (before : fork < .pq) :
    -- The handler records the votes of the message at each position of the validator.
    store.onPayloadAttestationMessage config .bls gloas
        { message with signature := fun _ => signature } false =
      store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) :=
  onPayloadAttestationMessage_of_validatePtcMessage
    (message := { message with signature := fun _ => signature }) known atSlot seated member
    (fun bound => validatePtcMessage_getPayloadAttestationMessageSignature signed found keyed bound
      current before) false

/-- From PQ: the handler takes a leanXMSS-signed payload attestation message of a member. -/
theorem onPayloadAttestationMessage_getPayloadAttestationMessageXmssSignature
    {config : Config} {checks : SignatureChecks} {store : Store preset}
    -- The fork is PQ or later.
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    {prover : Cryptography.Xmss.XMSSProver} {key : Bytes32} {leaf : UInt64}
    {signature : Cryptography.Xmss.XMSSSignature}
    -- The message names a known block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot, as the state of the block reads it, is `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator holds a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- The validator signs the message under the state of the block.
    (signed : getPayloadAttestationMessageXmssSignature config state prover message key leaf =
      .ok signature)
    -- In that state, the registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Under the validator's leanXMSS key, the verifier accepts what the prover signs at the leaf.
    (keyPair : ∀ root,
      checks.xmss.verify validator.xmssPubkey root (prover.sign key leaf root) = true)
    -- The message is for the current slot, from the wire or from a block.
    (current : store.getCurrentSlot config = .ok message.data.slot) (isFromBlock : Bool) :
    -- The handler records the votes of the message at each position of the validator.
    store.onPayloadAttestationMessage config checks gloas
        { message with xmssSignature := fun _ => signature } isFromBlock =
      store.recordPtcVotes message.data (ptcPositions ptc message.validatorIndex) :=
  onPayloadAttestationMessage_of_validatePtcMessage
    (message := { message with xmssSignature := fun _ => signature }) known atSlot seated member
    (fun bound => validatePtcMessage_getPayloadAttestationMessageXmssSignature pq signed found
      keyPair bound current) isFromBlock

/-- From Gloas: the handler refuses a validator without a seat in the committee of its block. -/
theorem onPayloadAttestationMessage_notInPtc
    {config : Config} {checks : SignatureChecks} {store : Store preset}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork}
    -- The message names a known block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot, as the state of the block reads it, is `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator holds no seat in it.
    (absent : message.validatorIndex ∉ ptc.toList) (isFromBlock : Bool) :
    -- The handler refuses the message as not in the committee.
    store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .error (.notInPtc message.validatorIndex) := by
  have empty : ptcPositions ptc message.validatorIndex = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro position mem
    simp only [ptcPositions, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at mem
    exact absent (by rw [← mem]; simp)
  have stateOk : store.forkedBlockState message.data.beaconBlockRoot = .ok ⟨fork, state⟩ := by
    simp [Store.forkedBlockState, known, pure, Except.pure]
  unfold Store.onPayloadAttestationMessage
  rw [atSlot] at seated
  simp only [stateOk, atSlot, gloas, seated, empty, bind, Except.bind, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte, Except.mapError, List.head?_nil, Option.elim,
    pure, throw, throwThe, MonadExceptOf.throw]

/-- The root of preferences reads only the root of the genesis validators of the state. -/
theorem proposerPreferencesSigningRoot_of_genesisValidatorsRoot {config : Config}
    {state other : BeaconState preset fork} {preferences : ProposerPreferences}
    (sameChain : other.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    proposerPreferencesSigningRoot config other preferences =
      proposerPreferencesSigningRoot config state preferences := by
  unfold proposerPreferencesSigningRoot
  rw [sameChain]

/-- From Gloas: preferences signed by their validator pass the check of their signature. -/
theorem isValidProposerPreferencesSignature_of_sign {config : Config}
    {state signer : BeaconState preset fork} {signed : SignedProposerPreferences fork}
    {key : Signatures.SecretKey} {validator : Validator} (before : fork < .pq)
    -- In the state of the check, the registry holds the validator of the preferences.
    (registered : getValidator state signed.message.validatorIndex = .ok validator)
    -- That validator has the public key of the secret key.
    (owned : validator.pubkey = Signatures.skToPk key)
    -- The signer holds a state of the same chain, with the same genesis validators root.
    (sameChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The signature is the one the validator makes from the state of the signer.
    (signedBy : getProposerPreferencesSignature config signer signed.message key =
      .ok (signed.signature before)) :
    -- The check of the signature passes.
    isValidProposerPreferencesSignature config .bls state signed = .ok true := by
  unfold getProposerPreferencesSignature at signedBy
  rw [proposerPreferencesSigningRoot_of_genesisValidatorsRoot sameChain] at signedBy
  -- Split the bind with lemmas, so the kernel never evaluates the signature.
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at rooted signs
  obtain ⟨signature, signs', verifies⟩ := Signatures.verify_sign key (bytesOfVector root)
  rw [signs', Except.ok.injEq] at signs
  subst signs
  unfold isValidProposerPreferencesSignature
  simp only [registered, rooted, Except.mapError, bind, Except.bind, pure, Except.pure,
    SignatureChecks.verifyAt, dite_eq_left before, owned, SignatureChecks.bls]
  exact congrArg Except.ok verifies

/-- From Gloas to Heze: signed preferences name the dependent root of the head and the values.

The dependent root is the ancestor of the head at the dependent slot of the proposal epoch.

The preferences pass the check of their signature.

The state of the check must be of the same chain, and give the validator the key's public key.

The signer is BLS, so the theorem holds before PQ. -/
theorem getSignedProposerPreferences_ok_of_lt_pq {config : Config}
    {store : Store preset} {signer state : BeaconState preset fork} {prover : XMSSProver}
    {headRoot : Root} {proposalSlot : Slot} {validatorIndex : ValidatorIndex}
    {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64} {signed : SignedProposerPreferences fork}
    (before : fork < .pq)
    (made : getSignedProposerPreferences config store signer prover headRoot proposalSlot
      validatorIndex feeRecipient targetGasLimit key xmssKey leafIndex = .ok signed)
    {validator : Validator} (registered : getValidator state validatorIndex = .ok validator)
    (owned : validator.pubkey = Signatures.skToPk (key before))
    (sameChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    store.getShufflingDependentRoot fork headRoot (computeEpochAtSlot preset proposalSlot) =
        .ok signed.message.dependentRoot ∧
      signed.message.proposalSlot = proposalSlot ∧
      signed.message.validatorIndex = validatorIndex ∧
      signed.message.feeRecipient = feeRecipient ∧
      signed.message.targetGasLimit = targetGasLimit ∧
      isValidProposerPreferencesSignature config .bls state signed = .ok true := by
  unfold getSignedProposerPreferences at made
  obtain ⟨dependentRoot, rooted, made⟩ := bind_ok_iff.mp made
  rw [mapError_ok_iff] at rooted
  rw [dite_eq_left before] at made
  obtain ⟨signature, signedBy, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact ⟨rooted, rfl, rfl, rfl, rfl,
    isValidProposerPreferencesSignature_of_sign before registered owned sameChain signedBy⟩

/-- From PQ: signed preferences name the dependent root of the head and the given values.

The dependent root is the ancestor of the head at the dependent slot of the proposal epoch.

The preferences pass the check of their signature.

The state of the check must be of the same chain.

The validator's leanXMSS key there must accept the signatures of the secret key at the leaf used.
-/
theorem getSignedProposerPreferences_ok_of_pq_le {config : Config}
    {store : Store preset} {signer state : BeaconState preset fork} {checks : SignatureChecks}
    {prover : XMSSProver} {headRoot : Root} {proposalSlot : Slot}
    {validatorIndex : ValidatorIndex} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64} {signed : SignedProposerPreferences fork}
    (pq : .pq ≤ fork)
    (made : getSignedProposerPreferences config store signer prover headRoot proposalSlot
      validatorIndex feeRecipient targetGasLimit key xmssKey leafIndex = .ok signed)
    {validator : Validator} (registered : getValidator state validatorIndex = .ok validator)
    (keyPair : ∀ root, checks.xmss.verify validator.xmssPubkey root
      (prover.sign (xmssKey pq) (leafIndex pq) root) = true)
    (sameChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    store.getShufflingDependentRoot fork headRoot (computeEpochAtSlot preset proposalSlot) =
        .ok signed.message.dependentRoot ∧
      signed.message.proposalSlot = proposalSlot ∧
      signed.message.validatorIndex = validatorIndex ∧
      signed.message.feeRecipient = feeRecipient ∧
      signed.message.targetGasLimit = targetGasLimit ∧
      isValidProposerPreferencesSignature config checks state signed = .ok true := by
  unfold getSignedProposerPreferences at made
  obtain ⟨dependentRoot, rooted, made⟩ := bind_ok_iff.mp made
  rw [mapError_ok_iff] at rooted
  have notBefore : ¬fork < .pq := Nat.not_lt_of_le pq
  rw [dite_eq_right notBefore] at made
  obtain ⟨xmssSignature, signedBy, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  refine ⟨rooted, rfl, rfl, rfl, rfl, ?_⟩
  unfold getProposerPreferencesXmssSignature at signedBy
  rw [proposerPreferencesSigningRoot_of_genesisValidatorsRoot sameChain] at signedBy
  obtain ⟨root, signingRooted, signedBy⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at signingRooted
  simp only [pure, Except.pure, Except.ok.injEq] at signedBy
  unfold isValidProposerPreferencesSignature
  simp only [registered, signingRooted, Except.mapError, bind, Except.bind, pure, Except.pure]
  simp [SignatureChecks.verifyAt, notBefore, ← signedBy, keyPair]

end EthLib.Consensus
