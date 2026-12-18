module

public import EthLib.Consensus.BuilderApi.Bid
public import EthLib.Consensus.Proofs.Containers.Execution

/-!
# Proofs: a builder serves a request, and a proposer accepts a bid, exactly when the rules hold

A builder serves a request exactly when its four rules hold.

A proposer accepts a bid exactly when its three rules hold.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A builder serves a request exactly when the four rules hold. -/
theorem isEligibleForBid_ok_true_iff {state : BeaconState preset fork}
    -- The builder's state, its registry, and the slot, parent hash and key of the request.
    {range : HasBuilderApi fork} {registry : Registry} {slot : Slot} {parentHash : Hash32}
    {pubkey : BLSPubkey} :
    -- The builder serves the request exactly when the four rules below hold.
    isEligibleForBid state range registry slot parentHash pubkey = .ok true ↔
      -- The request is for the slot of the state.
      slot = state.slot ∧
      -- The builder keeps a registration for the key.
      (registry.find? pubkey).isSome ∧
      -- The key is that of the proposer of the slot, and its validator is found.
      (∃ index proposer, getBeaconProposerIndex state = .ok index ∧
        getValidator state index = .ok proposer ∧ proposer.pubkey = pubkey) ∧
      -- The parent hash is the block hash of the latest payload header of the state.
      parentHash = (state.latestExecutionPayloadHeader range).blockHash := by
  unfold isEligibleForBid
  by_cases hs : slot = state.slot
  · cases hr : registry.find? pubkey <;>
    cases hi : getBeaconProposerIndex state <;>
    (try rename_i index; cases hv : getValidator state index) <;>
    (try rename_i proposer; by_cases hk : pubkey = proposer.pubkey) <;>
    simp [*, bind, Except.bind, pure, Except.pure] <;>
    exact fun same => absurd same.symm hk
  · simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte]
    simp [pure, Except.pure]

/-- A request that a builder serves names the key of the proposer of the slot of its state. -/
theorem isEligibleForBid_proposer {state : BeaconState preset fork}
    {range : HasBuilderApi fork} {registry : Registry} {slot : Slot} {parentHash : Hash32}
    {pubkey : BLSPubkey}
    (served : isEligibleForBid state range registry slot parentHash pubkey = .ok true) :
    ∃ index proposer, getBeaconProposerIndex state = .ok index ∧
      getValidator state index = .ok proposer ∧ proposer.pubkey = pubkey :=
  (isEligibleForBid_ok_true_iff.1 served).2.2.1

/-- A request that a builder does not serve gets 400, whether or not it has a bid. -/
theorem getHeaderStatus_of_not_eligible {state : BeaconState preset fork}
    {range : HasBuilderApi fork} {registry : Registry} {slot : Slot} {parentHash : Hash32}
    {pubkey : BLSPubkey} (offered : Bool)
    (refused : isEligibleForBid state range registry slot parentHash pubkey = .ok false) :
    getHeaderStatus state range registry slot parentHash pubkey offered = 400 := by
  simp [getHeaderStatus, refused]

/-- A request for another slot than that of the builder's state gets 400. -/
theorem getHeaderStatus_wrong_slot {state : BeaconState preset fork}
    {range : HasBuilderApi fork} {registry : Registry} {slot : Slot} {parentHash : Hash32}
    {pubkey : BLSPubkey} (offered : Bool) (other : slot ≠ state.slot) :
    getHeaderStatus state range registry slot parentHash pubkey offered = 400 := by
  have refused : isEligibleForBid state range registry slot parentHash pubkey = .ok false := by
    simp [isEligibleForBid, other, pure, Except.pure]
  exact getHeaderStatus_of_not_eligible offered refused

/-- The bid on a payload carries the header of the payload. -/
theorem getBid_header (payload : ExecutionPayload preset fork) (value : U256) (pubkey : BLSPubkey)
    (blobKzgCommitments : Since .dencun fork (BlobKZGCommitments preset fork))
    (executionRequests : Since .pectra fork (ExecutionRequests preset fork)) :
    BuilderBid.header <$> getBid payload value pubkey blobKzgCommitments executionRequests =
      payload.header := by
  cases made : payload.header <;>
    simp [getBid, made, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- Every payload has a bid, when from Gloas its transactions and withdrawals are sized. -/
theorem getBid_total (payload : ExecutionPayload preset fork)
    -- From Gloas, every count in the transactions of the payload fits the 256-bit word of its root.
    (transactionsSized : .glamsterdam ≤ fork → SszType.Sized payload.transactions)
    -- From Gloas, every count in the withdrawals of the payload fits the 256-bit word of its root.
    (withdrawalsSized :
      .glamsterdam ≤ fork → ∀ capella, SszType.Sized (payload.withdrawals capella))
    -- The value of the bid, the key of the builder, the commitments and the requests.
    (value : U256)
    (pubkey : BLSPubkey) (blobKzgCommitments : Since .dencun fork (BlobKZGCommitments preset fork))
    (executionRequests : Since .pectra fork (ExecutionRequests preset fork)) :
    -- The bid on the payload is made.
    ∃ bid, getBid payload value pubkey blobKzgCommitments executionRequests = .ok bid := by
  obtain ⟨header, made⟩ :=
    ExecutionPayload.header_total payload transactionsSized withdrawalsSized
  exact ⟨_, by simp [getBid, made, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- A proposer accepts a bid exactly when the three rules hold. -/
theorem processBid_ok_iff {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {range : HasBuilderApi fork}
    {signed : SignedBuilderBid preset fork} {feeRecipient : ExecutionAddress} :
    processBid config checks state range signed feeRecipient = .ok () ↔
      signed.message.header.parentHash = (state.latestExecutionPayloadHeader range).blockHash ∧
      signed.message.header.feeRecipient = feeRecipient ∧
      verifyBuilderBidSignature config checks signed = .ok true := by
  unfold processBid
  by_cases hp : signed.message.header.parentHash =
      (state.latestExecutionPayloadHeader range).blockHash <;>
  by_cases hf : signed.message.header.feeRecipient = feeRecipient <;>
  cases hv : verifyBuilderBidSignature config checks signed <;>
  (try rename_i b; cases b) <;>
  simp [*, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- A bid on a payload that extends the state and pays the registered fee recipient is accepted. -/
theorem processBid_getBid {config : Config} {checks : SignatureChecks}
    -- The proposer's state, the payload and the parts of the bid on it.
    {state : BeaconState preset fork} {range : HasBuilderApi fork}
    {payload : ExecutionPayload preset fork} {value : U256} {pubkey : BLSPubkey}
    {blobKzgCommitments : Since .dencun fork (BlobKZGCommitments preset fork)}
    {executionRequests : Since .pectra fork (ExecutionRequests preset fork)}
    {bid : BuilderBid preset fork} {signature : BLSSignature} {feeRecipient : ExecutionAddress}
    -- The bid is the one made on the payload.
    (made : getBid payload value pubkey blobKzgCommitments executionRequests = .ok bid)
    -- The payload extends the latest payload header of the state.
    (onParent : payload.parentHash = (state.latestExecutionPayloadHeader range).blockHash)
    -- The payload pays the fee recipient that the proposer registered last.
    (pays : payload.feeRecipient = feeRecipient)
    -- The signature of the bid verifies under the key of the builder.
    (signs : verifyBuilderBidSignature config checks { message := bid, signature } = .ok true) :
    -- The proposer accepts the signed bid.
    processBid config checks state range { message := bid, signature } feeRecipient = .ok () := by
  cases built : payload.header with
  | error fault => simp [getBid, built, bind, Except.bind] at made
  | ok header =>
  have bidOf : bid = ⟨header, blobKzgCommitments, executionRequests, value, pubkey⟩ := by
    simp [getBid, built, bind, Except.bind, pure, Except.pure] at made
    exact made.symm
  subst bidOf
  obtain ⟨parent, recipient⟩ := ExecutionPayload.header_parentHash_feeRecipient built
  exact processBid_ok_iff.2 ⟨parent.trans onParent, recipient.trans pays, signs⟩

end EthLib.Consensus.BuilderApi
