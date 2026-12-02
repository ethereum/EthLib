module

public import EthLib.Consensus.BuilderApi.GloasBid

/-!
# Proofs: the Gloas checks of a request for a bid and of a fetched bid

A Gloas builder serves a request exactly when its six rules hold.

A proposer accepts a fetched bid exactly when its thirteen rules hold and the signature verifies.

Six refusals, from the version of the builder to the signature, are stated with their error.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Simplifies the `Except` plumbing of the checks, using every hypothesis. -/
local macro "gsimp" : tactic =>
  `(tactic| simp [*, Option.isSome_iff_ne_none, liftAccessor, liftSsz, Except.mapError, bind,
    Except.bind, pure, Except.pure])

/-- Simplifies a fetched bid's checks, once each value it reads is decided by a hypothesis. -/
local macro "vsimp" : tactic =>
  `(tactic| simp [*, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure])

/-- A Gloas builder serves a request exactly when the six rules hold. -/
theorem isEligibleForBidGloas_ok_true_iff {store : Store preset fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences} {slot : Slot} {parentHash : Hash32}
    {parentRoot : Root} {pubkey : BLSPubkey} :
    isEligibleForBidGloas store state gloas preferences slot parentHash parentRoot pubkey =
        .ok true ↔
      slot = state.slot ∧
      (∃ index proposer, getBeaconProposerIndex state = .ok index ∧
        getValidator state index = .ok proposer ∧ proposer.pubkey = pubkey ∧
        isActiveValidator proposer (getCurrentEpoch state) = true) ∧
      (∃ dependentRoot, store.getShufflingDependentRoot parentRoot
          (computeEpochAtSlot preset slot) = .ok dependentRoot ∧
        (preferences (slot, dependentRoot)).isSome) ∧
      isParentBlockHash state gloas parentHash = true ∧
      SszType.hashTreeRoot state.latestBlockHeader = .ok parentRoot := by
  unfold isEligibleForBidGloas
  by_cases hs : slot = state.slot
  · subst hs
    cases hi : getBeaconProposerIndex state with
    | error e => gsimp
    | ok index =>
      cases hv : getValidator state index with
      | error e => gsimp
      | ok proposer =>
        by_cases hk : proposer.pubkey = pubkey
        · by_cases ha : isActiveValidator proposer (getCurrentEpoch state) = true
          · cases hd : store.getShufflingDependentRoot parentRoot
              (computeEpochAtSlot preset state.slot) with
            | error e => gsimp
            | ok dependentRoot =>
              by_cases hp : preferences (state.slot, dependentRoot) = none
              · gsimp
              · by_cases hh : isParentBlockHash state gloas parentHash = true
                · cases hr : SszType.hashTreeRoot state.latestBlockHeader with
                  | error e => gsimp
                  | ok root =>
                    by_cases he : root = parentRoot
                    · subst he
                      gsimp
                    · gsimp
                      exact fun same => he same.symm
                · gsimp
          · gsimp
        · gsimp
  · simp [hs, pure, Except.pure]

/-- A request that a Gloas builder serves names the key of the active proposer of the slot. -/
theorem isEligibleForBidGloas_proposer {store : Store preset fork}
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences} {slot : Slot} {parentHash : Hash32}
    {parentRoot : Root} {pubkey : BLSPubkey}
    (served : isEligibleForBidGloas store state gloas preferences slot parentHash parentRoot
      pubkey = .ok true) :
    ∃ index proposer, getBeaconProposerIndex state = .ok index ∧
      getValidator state index = .ok proposer ∧ proposer.pubkey = pubkey ∧
      isActiveValidator proposer (getCurrentEpoch state) = true :=
  (isEligibleForBidGloas_ok_true_iff.1 served).2.1

/-- A proposer accepts a fetched bid exactly when thirteen rules hold and its signature verifies.

The builder's funds count only for a bid of positive value.

The exit requests of the parent payload count only for a bid on the parent with its payload. -/
theorem validateBid_ok_iff {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed = .ok () ↔
      isActiveBuilder state gloas signed.message.builderIndex = .ok true ∧
      ∃ builder, getBuilder state gloas signed.message.builderIndex = .ok builder ∧
      builder.version = PAYLOAD_BUILDER_VERSION ∧
      signed.message.blobKzgCommitments.data.size ≤
        (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat ∧
      signed.message.slot = state.slot ∧
      ∃ dependentRoot known, store.getShufflingDependentRoot signed.message.parentBlockRoot
          (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot ∧
      preferences (signed.message.slot, dependentRoot) = some known ∧
      signed.message.feeRecipient = known.feeRecipient ∧
      signed.message.parentBlockHash = parentHash ∧
      signed.message.blockHash ≠ signed.message.parentBlockHash ∧
      SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot ∧
      (signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
        parentRequests.exitsBuilder gloas builder = false) ∧
      getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao ∧
      isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
        known.targetGasLimit = .ok true ∧
      (0 < signed.message.value →
        canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value =
          .ok true) ∧
      verifyExecutionPayloadBidSignature config checks state gloas signed = .ok true := by
  unfold validateBid
  rcases ha : isActiveBuilder state gloas signed.message.builderIndex with e | _ | _
  · vsimp
  · vsimp
  rcases hb : getBuilder state gloas signed.message.builderIndex with e | builder
  · vsimp
  by_cases hv : builder.version = PAYLOAD_BUILDER_VERSION
  case neg => vsimp
  by_cases hblob : signed.message.blobKzgCommitments.data.size ≤
    (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  case neg => vsimp
  by_cases hs : signed.message.slot = state.slot
  case neg => vsimp
  simp only [hs]
  rcases hd : store.getShufflingDependentRoot signed.message.parentBlockRoot
    (computeEpochAtSlot preset state.slot) with e | dependentRoot
  · vsimp
  rcases hp : preferences (state.slot, dependentRoot) with _ | known
  · vsimp
  by_cases hf : signed.message.feeRecipient = known.feeRecipient
  case neg => vsimp
  by_cases hh : signed.message.parentBlockHash = parentHash
  case neg => vsimp
  subst hh
  by_cases hbh : signed.message.blockHash = signed.message.parentBlockHash
  · vsimp
  rcases hr : SszType.hashTreeRoot state.latestBlockHeader with e | root
  · vsimp
  by_cases hroot : signed.message.parentBlockRoot = root
  case neg =>
    have hroot' := Ne.symm hroot
    vsimp
  subst hroot
  by_cases hx : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
    parentRequests.exitsBuilder gloas builder = true
  · obtain ⟨hfull, hexit⟩ := hx
    rw [hfull] at hbh
    vsimp
  have hstay : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      parentRequests.exitsBuilder gloas builder = false := fun h => by simpa [h] using hx
  rcases hm : getRandaoMix state (getCurrentEpoch state) with e | randao
  · vsimp
  by_cases hmix : signed.message.prevRandao = randao
  case neg =>
    have hmix' := Ne.symm hmix
    vsimp
  subst hmix
  rcases hg : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
    known.targetGasLimit with e | _ | _
  · vsimp
  · vsimp
  by_cases hpos : 0 < signed.message.value
  · rcases hc : canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value
      with e | _ | _
    · vsimp
    · vsimp
    rcases hsig : verifyExecutionPayloadBidSignature config checks state gloas signed
      with e | _ | _ <;> vsimp
    exact hstay
  · rcases hsig : verifyExecutionPayloadBidSignature config checks state gloas signed
      with e | _ | _ <;> vsimp
    exact hstay

/-- A bid from an active builder that is not a payload builder is refused with its version. -/
theorem validateBid_notPayloadBuilder {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (other : builder.version ≠ PAYLOAD_BUILDER_VERSION) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.notPayloadBuilder signed.message.builderIndex builder.version) := by
  unfold validateBid
  simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, active, found,
    other]

/-- A bid from an active payload builder with more commitments than a block holds is refused.

The limit is that of the blob schedule at the current epoch, and the error gives the count. -/
theorem validateBid_tooManyBlobCommitments {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    (many : (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat <
      signed.message.blobKzgCommitments.data.size) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.tooManyBlobCommitments signed.message.blobKzgCommitments.data.size
        (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat) := by
  unfold validateBid
  simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, active, found,
    payload, Nat.not_le.mpr many]

/-- A bid whose slot and dependent root have no known preferences is refused with both.

The rules before it hold: the builder is an active payload builder, and the blobs and slot fit. -/
theorem validateBid_unknownPreferences {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    (slot : signed.message.slot = state.slot)
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (unknown : preferences (signed.message.slot, dependentRoot) = none) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.unknownPreferences signed.message.slot dependentRoot) := by
  rw [slot] at dependent unknown ⊢
  unfold validateBid
  vsimp

/-- A bid that does not build on the requested parent hash is refused with both hashes.

The rules before it hold, with the known preferences of the slot and its dependent root. -/
theorem validateBid_wrongParentHash {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    (slot : signed.message.slot = state.slot)
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    (other : signed.message.parentBlockHash ≠ parentHash) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.wrongParentHash parentHash signed.message.parentBlockHash) := by
  rw [slot] at dependent stored
  unfold validateBid
  vsimp

/-- A bid on the parent with its payload is refused when that payload asks its builder to exit.

The rules before it hold, and the error gives the index of the builder. -/
theorem validateBid_parentExitsBuilder {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    (slot : signed.message.slot = state.slot)
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    (full : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    (fresh : signed.message.blockHash ≠ signed.message.parentBlockHash)
    (root : SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot)
    (exits : parentRequests.exitsBuilder gloas builder = true) :
    validateBid config checks store state gloas signed.message.parentBlockHash preferences
        parentGasLimit parentRequests signed =
      .error (.parentExitsBuilder signed.message.builderIndex) := by
  rw [slot] at dependent stored
  rw [full] at fresh
  unfold validateBid
  vsimp

/-- A bid that meets the thirteen rules is refused when its signature does not verify.

The error gives the index of its builder. -/
theorem validateBid_badSignature {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    (slot : signed.message.slot = state.slot)
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    (fresh : signed.message.blockHash ≠ signed.message.parentBlockHash)
    (root : SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot)
    (staying : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      parentRequests.exitsBuilder gloas builder = false)
    (randao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao)
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      known.targetGasLimit = .ok true)
    (covered : 0 < signed.message.value →
      canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value = .ok true)
    (unsigned : verifyExecutionPayloadBidSignature config checks state gloas signed = .ok false) :
    validateBid config checks store state gloas signed.message.parentBlockHash preferences
        parentGasLimit parentRequests signed =
      .error (.badSignature signed.message.builderIndex) := by
  rw [slot] at dependent stored
  unfold validateBid
  by_cases full : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash
  · have stays := staying full
    rw [full] at fresh
    by_cases positive : 0 < signed.message.value
    · have cover := covered positive
      vsimp
    · vsimp
  · by_cases positive : 0 < signed.message.value
    · have cover := covered positive
      vsimp
    · vsimp

/-- A bid of value zero is never refused for the funds of its builder, whatever the fields. -/
theorem validateBid_zero_value {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork}
    (zero : signed.message.value = 0) (builderIndex : BuilderIndex) (value : Gwei) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed ≠ .error (.cannotCoverBid builderIndex value) := by
  have hpos : ¬0 < signed.message.value := by simp [zero]
  unfold validateBid
  rcases ha : isActiveBuilder state gloas signed.message.builderIndex with e | _ | _
  · vsimp
  · vsimp
  rcases hb : getBuilder state gloas signed.message.builderIndex with e | builder
  · vsimp
  by_cases hv : builder.version = PAYLOAD_BUILDER_VERSION
  case neg => vsimp
  by_cases hblob : signed.message.blobKzgCommitments.data.size ≤
    (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  case neg => vsimp
  by_cases hs : signed.message.slot = state.slot
  case neg => vsimp
  simp only [hs]
  rcases hd : store.getShufflingDependentRoot signed.message.parentBlockRoot
    (computeEpochAtSlot preset state.slot) with e | dependentRoot
  · vsimp
  rcases hp : preferences (state.slot, dependentRoot) with _ | known
  · vsimp
  by_cases hf : signed.message.feeRecipient = known.feeRecipient
  case neg => vsimp
  by_cases hh : signed.message.parentBlockHash = parentHash
  case neg => vsimp
  subst hh
  by_cases hbh : signed.message.blockHash = signed.message.parentBlockHash
  · vsimp
  rcases hr : SszType.hashTreeRoot state.latestBlockHeader with e | root
  · vsimp
  by_cases hroot : signed.message.parentBlockRoot = root
  case neg => vsimp
  subst hroot
  by_cases hx : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash ∧
    parentRequests.exitsBuilder gloas builder = true
  · obtain ⟨hfull, hexit⟩ := hx
    rw [hfull] at hbh
    vsimp
  rcases hm : getRandaoMix state (getCurrentEpoch state) with e | randao
  · vsimp
  by_cases hmix : signed.message.prevRandao = randao
  case neg => vsimp
  subst hmix
  rcases hg : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
    known.targetGasLimit with e | _ | _
  · vsimp
  · vsimp
  rcases hsig : verifyExecutionPayloadBidSignature config checks state gloas signed
    with e | _ | _ <;> vsimp

/-- A bid that names the index of a self-built payload is never accepted.

This holds while the registry of builders is shorter than that index. -/
theorem validateBid_not_selfBuild {config : Config} {checks : SignatureChecks}
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork}
    (short : (state.builders gloas).data.size < 2 ^ 64 - 1)
    (self : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) :
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed ≠ .ok () := by
  have hnone : (state.builders gloas).data[signed.message.builderIndex.toNat]? = none := by
    refine Array.getElem?_eq_none ?_
    rw [self]
    have h : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by simp
    simp only [BUILDER_INDEX_SELF_BUILD]
    omega
  -- The registry is shorter than that index, so the check of an active builder fails.
  obtain ⟨e, he⟩ : ∃ e, isActiveBuilder state gloas signed.message.builderIndex = .error e := by
    simp [isActiveBuilder, getBuilder, hnone, bind, Except.bind]
  unfold validateBid
  simp [Except.mapError, bind, Except.bind, he]

end EthLib.Consensus.BuilderApi
