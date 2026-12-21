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
    -- The builder's store and state, its known preferences, and the fields of the request.
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences} {slot : Slot} {parentHash : Hash32}
    {parentRoot : Root} {pubkey : BLSPubkey} :
    -- The builder serves the request exactly when the six rules below hold.
    isEligibleForBidGloas store state gloas preferences slot parentHash parentRoot pubkey =
        .ok true ↔
      -- The request is for the slot of the state.
      slot = state.slot ∧
      -- The proposer of the slot is found.
      (∃ index proposer, getBeaconProposerIndex state = .ok index ∧
        getValidator state index = .ok proposer ∧
        -- The key of the request is that of the proposer.
        proposer.pubkey = pubkey ∧
        -- The proposer is active in the current epoch.
        isActiveValidator proposer (getCurrentEpoch state) = true) ∧
      -- The builder knows preferences for the slot and the dependent root of its epoch.
      (∃ dependentRoot, store.getShufflingDependentRoot parentRoot
          (computeEpochAtSlot preset slot) = .ok dependentRoot ∧
        (preferences (slot, dependentRoot)).isSome) ∧
      -- The parent hash is that of the parent with its payload, or without it.
      isParentBlockHash state gloas parentHash = true ∧
      -- The parent root is the root of the latest block header of the state.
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
    -- The builder's store and state, its known preferences, and the fields of the request.
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences} {slot : Slot} {parentHash : Hash32}
    {parentRoot : Root} {pubkey : BLSPubkey}
    -- The builder serves the request.
    (served : isEligibleForBidGloas store state gloas preferences slot parentHash parentRoot
      pubkey = .ok true) :
    -- The proposer of the slot is found.
    ∃ index proposer, getBeaconProposerIndex state = .ok index ∧
      getValidator state index = .ok proposer ∧
      -- The key of the request is that of the proposer.
      proposer.pubkey = pubkey ∧
      -- The proposer is active in the current epoch.
      isActiveValidator proposer (getCurrentEpoch state) = true :=
  (isEligibleForBidGloas_ok_true_iff.1 served).2.1

/-- A proposer accepts a fetched bid exactly when thirteen rules hold and its signature verifies. -/
theorem validateBid_ok_iff {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} :
    -- The proposer accepts the bid exactly when the rules below hold, in the order they run.
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed = .ok () ↔
      -- The builder of the bid is active.
      isActiveBuilder state gloas signed.message.builderIndex = .ok true ∧
      -- The builder of the bid is found, as `builder`.
      ∃ builder, getBuilder state gloas signed.message.builderIndex = .ok builder ∧
      -- It is a payload builder.
      builder.version = PAYLOAD_BUILDER_VERSION ∧
      -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
      signed.message.blobKzgCommitments.data.size ≤
        (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat ∧
      -- The slot of the bid is the slot of the state.
      signed.message.slot = state.slot ∧
      -- On the chain of the parent root of the bid, its epoch has a dependent root `dependentRoot`.
      ∃ dependentRoot known, store.getShufflingDependentRoot signed.message.parentBlockRoot
          (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot ∧
      -- The proposer knows the preferences `known` for the slot of the bid and that root.
      preferences (signed.message.slot, dependentRoot) = some known ∧
      -- The fee recipient of the bid is that of the preferences.
      signed.message.feeRecipient = known.feeRecipient ∧
      -- The bid builds on the requested parent hash.
      signed.message.parentBlockHash = parentHash ∧
      -- The block hash of the bid differs from its parent hash.
      signed.message.blockHash ≠ signed.message.parentBlockHash ∧
      -- The parent root of the bid is the root of the latest block header of the state.
      SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot ∧
      -- On the parent with its payload, the requests of that payload ask no exit of the builder.
      (signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
        parentRequests.exitsBuilder gloas builder = false) ∧
      -- The RANDAO mix of the bid is the mix of the current epoch of the state.
      getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao ∧
      -- The gas limit of the bid moves from that of the parent toward the proposer's target.
      isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
        known.targetGasLimit = .ok true ∧
      -- For a bid of positive value, the builder can cover that value.
      (0 < signed.message.value →
        canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value =
          .ok true) ∧
      -- The signature of the bid verifies under the key of its builder.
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
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is not a payload builder.
    (other : builder.version ≠ PAYLOAD_BUILDER_VERSION) :
    -- The proposer refuses the bid, with the index and the version of the builder.
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.notPayloadBuilder signed.message.builderIndex builder.version) := by
  unfold validateBid
  simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, active, found,
    other]

/-- A bid from an active payload builder with more commitments than a block holds is refused. -/
theorem validateBid_tooManyBlobCommitments {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is a payload builder.
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The bid commits to more blobs than the blob schedule allows at the current epoch.
    (many : (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat <
      signed.message.blobKzgCommitments.data.size) :
    -- The proposer refuses the bid, with the number of commitments and that limit.
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.tooManyBlobCommitments signed.message.blobKzgCommitments.data.size
        (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat) := by
  unfold validateBid
  simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, active, found,
    payload, Nat.not_le.mpr many]

/-- A bid whose slot and dependent root have no known preferences is refused with both. -/
theorem validateBid_unknownPreferences {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is a payload builder.
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The slot of the bid is the slot of the state.
    (slot : signed.message.slot = state.slot)
    -- On the chain of the parent root of the bid, its epoch has the dependent root `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The proposer knows no preferences for the slot of the bid and that root.
    (unknown : preferences (signed.message.slot, dependentRoot) = none) :
    -- The proposer refuses the bid, with that slot and that root.
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.unknownPreferences signed.message.slot dependentRoot) := by
  rw [slot] at dependent unknown ⊢
  unfold validateBid
  vsimp

/-- A bid that does not build on the requested parent hash is refused with both hashes. -/
theorem validateBid_wrongParentHash {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is a payload builder.
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The slot of the bid is the slot of the state.
    (slot : signed.message.slot = state.slot)
    -- On the chain of the parent root of the bid, its epoch has the dependent root `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The proposer knows the preferences `known` for the slot of the bid and that root.
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    -- The fee recipient of the bid is that of the preferences.
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    -- The bid does not build on the requested parent hash.
    (other : signed.message.parentBlockHash ≠ parentHash) :
    -- The proposer refuses the bid, with the requested parent hash and that of the bid.
    validateBid config checks store state gloas parentHash preferences parentGasLimit
        parentRequests signed =
      .error (.wrongParentHash parentHash signed.message.parentBlockHash) := by
  rw [slot] at dependent stored
  unfold validateBid
  vsimp

/-- A bid on the parent with its payload is refused when that payload asks its builder to exit. -/
theorem validateBid_parentExitsBuilder {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is a payload builder.
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The slot of the bid is the slot of the state.
    (slot : signed.message.slot = state.slot)
    -- On the chain of the parent root of the bid, its epoch has the dependent root `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The proposer knows the preferences `known` for the slot of the bid and that root.
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    -- The fee recipient of the bid is that of the preferences.
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    -- The bid builds on the parent with its payload.
    (full : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    -- The block hash of the bid differs from its parent hash.
    (fresh : signed.message.blockHash ≠ signed.message.parentBlockHash)
    -- The parent root of the bid is the root of the latest block header of the state.
    (root : SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot)
    -- The requests of the parent payload ask the builder to exit.
    (exits : parentRequests.exitsBuilder gloas builder = true) :
    -- With the parent hash of the bid requested, the proposer refuses it with the builder's index.
    validateBid config checks store state gloas signed.message.parentBlockHash preferences
        parentGasLimit parentRequests signed =
      .error (.parentExitsBuilder signed.message.builderIndex) := by
  rw [slot] at dependent stored
  rw [full] at fresh
  unfold validateBid
  vsimp

/-- A bid that meets the thirteen rules is refused when its signature does not verify. -/
theorem validateBid_badSignature {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder} {dependentRoot : Root}
    {known : ProposerPreferences}
    -- The builder of the bid is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- The builder of the bid is found, as `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- The builder is a payload builder.
    (payload : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The bid commits to at most the blobs of a block, by the blob schedule at the current epoch.
    (fits : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The slot of the bid is the slot of the state.
    (slot : signed.message.slot = state.slot)
    -- On the chain of the parent root of the bid, its epoch has the dependent root `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The proposer knows the preferences `known` for the slot of the bid and that root.
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    -- The fee recipient of the bid is that of the preferences.
    (recipient : signed.message.feeRecipient = known.feeRecipient)
    -- The block hash of the bid differs from its parent hash.
    (fresh : signed.message.blockHash ≠ signed.message.parentBlockHash)
    -- The parent root of the bid is the root of the latest block header of the state.
    (root : SszType.hashTreeRoot state.latestBlockHeader = .ok signed.message.parentBlockRoot)
    -- On the parent with its payload, the requests of that payload ask no exit of the builder.
    (staying : signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash →
      parentRequests.exitsBuilder gloas builder = false)
    -- The RANDAO mix of the bid is the mix of the current epoch of the state.
    (randao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao)
    -- The gas limit of the bid moves from that of the parent toward the proposer's target.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      known.targetGasLimit = .ok true)
    -- For a bid of positive value, the builder can cover that value.
    (covered : 0 < signed.message.value →
      canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value = .ok true)
    -- The signature of the bid does not verify under the key of its builder.
    (unsigned : verifyExecutionPayloadBidSignature config checks state gloas signed = .ok false) :
    -- With the parent hash of the bid requested, the proposer refuses it with the builder's index.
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
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork}
    -- The bid has value zero.
    (zero : signed.message.value = 0)
    -- Any builder index and any value that the refusal could name.
    (builderIndex : BuilderIndex) (value : Gwei) :
    -- The proposer does not refuse the bid because a builder cannot cover a value.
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

/-- A bid that names the index of a self-built payload is never accepted. -/
theorem validateBid_not_selfBuild {config : Config} {checks : SignatureChecks}
    -- The store, the state, the requested parent, the preferences, the parent payload and the bid.
    {store : Store preset fork} {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {parentHash : Hash32} {preferences : Slot × Root → Option ProposerPreferences}
    {parentGasLimit : UInt64} {parentRequests : ExecutionRequests preset fork}
    {signed : SignedExecutionPayloadBid preset fork}
    -- The registry of builders is shorter than the self-build index, 2 ^ 64 - 1.
    --
    -- The Gloas beacon chain specification sets that index, §Constants, Misc.
    (short : (state.builders gloas).data.size < 2 ^ 64 - 1)
    -- The bid names the self-build index as its builder.
    (self : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) :
    -- The proposer does not accept the bid.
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
