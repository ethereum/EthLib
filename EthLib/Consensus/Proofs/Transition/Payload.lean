module

import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.Payload

/-!
# Proofs: the bid of a block

A bid or an envelope passes its checks exactly when each check of the specification holds.

After a valid bid, the state keeps the bid.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- A valid bid passes its checks, records its payment, and is kept by the state. -/
theorem processExecutionPayloadBid_ok {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    checkExecutionPayloadBid config checks state gloas signed = .ok () ∧
      ∃ recorded, recordBidPayment state gloas signed.message = .ok recorded ∧
        after = { recorded with latestExecutionPayloadBid := fun _ => signed.message } := by
  obtain ⟨u, checked, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨recorded, record, kept⟩ := bind_ok_iff.mp rest
  exact ⟨checked, recorded, record, (Except.ok.inj kept).symm⟩

/-- After a valid bid, the state keeps the bid. -/
theorem latestExecutionPayloadBid_processExecutionPayloadBid
    {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    after.latestExecutionPayloadBid gloas = signed.message := by
  obtain ⟨_, _, _, rfl⟩ := processExecutionPayloadBid_ok computed
  rfl

/-- A self-built bid at PQ passes exactly when it has zero value and the empty XMSS signature.

Either condition failing returns the self-build payment error. -/
theorem checkBidBuilder_selfBuild_of_pq {signed : SignedExecutionPayloadBid preset fork}
    (pq : .pq ≤ fork) (selfBuild : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) :
    checkBidBuilder config checks state gloas signed =
      if signed.message.value = 0 ∧ signed.xmssSignature pq = Vector.replicate _ 0 then .ok ()
      else .error (.selfBuildBidPaid signed.message.value) := by
  have before : ¬ fork < .pq := Nat.not_lt.mpr pq
  simp only [checkBidBuilder, selfBuild, ↓reduceIte, SignedExecutionPayloadBid.signatureEmpty,
    before, ↓reduceDIte, beq_iff_eq, ensure]

private theorem canBuilderCoverBid_of_getBuilder {index : BuilderIndex} {amount : Gwei}
    {builder : Builder} (found : getBuilder state gloas index = .ok builder) :
    canBuilderCoverBid state gloas index amount =
      let debt := pendingBuilderTotal state gloas index
      let minBalance := preset.MIN_DEPOSIT_AMOUNT.toNat + debt
      if 2 ^ 64 ≤ debt then .error (.balanceOverflow debt)
      else if 2 ^ 64 ≤ minBalance then .error (.arith .overflow)
      else .ok (decide (minBalance + amount.toNat ≤ builder.balance.toNat)) := by
  dsimp only
  by_cases debtOver : 2 ^ 64 ≤ pendingBuilderTotal state gloas index
  · have none := Uint64.ofNat?_eq_none_iff.mpr debtOver
    have pending : getPendingBalanceToWithdrawForBuilder state gloas index =
        .error (.balanceOverflow (pendingBuilderTotal state gloas index)) := by
      unfold getPendingBalanceToWithdrawForBuilder
      dsimp only
      rw [none]
      rfl
    simp only [canBuilderCoverBid, found, pending, bind, Except.bind, debtOver, ↓reduceIte]
  have debtFits := Nat.lt_of_not_ge debtOver
  obtain ⟨debt, debtNat⟩ := Uint64.exists_toNat_eq debtFits
  have pending := getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨debtFits, debtNat⟩
  by_cases sumOver :
      2 ^ 64 ≤ preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index
  · have over : ¬ preset.MIN_DEPOSIT_AMOUNT.toNat + debt.toNat < 2 ^ 64 := by omega
    simp only [canBuilderCoverBid, found, pending, bind, Except.bind, liftArith, Uint64.addChecked,
      over, debtOver, sumOver, ↓reduceIte, Except.mapError]
  have sumFits : preset.MIN_DEPOSIT_AMOUNT.toNat + debt.toNat < 2 ^ 64 := by omega
  have sum := Uint64.addChecked_of_lt sumFits
  have sumNat := Uint64.toNat_add_of_lt sumFits
  simp only [canBuilderCoverBid, found, pending, bind, Except.bind, liftArith, sum, Except.mapError,
    debtOver, sumOver, ↓reduceIte, pure, Except.pure]
  by_cases low : builder.balance < preset.MIN_DEPOSIT_AMOUNT + debt
  · have lowNat := UInt64.lt_iff_toNat_lt.mp low
    rw [sumNat, debtNat] at lowNat
    have insufficient : ¬ preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
        amount.toNat ≤ builder.balance.toNat := by omega
    simp only [low, ↓reduceIte, insufficient, decide_false]
  · have enough := UInt64.not_lt.mp low
    have remaining :
        (builder.balance - (preset.MIN_DEPOSIT_AMOUNT + debt)).toNat =
          builder.balance.toNat - (preset.MIN_DEPOSIT_AMOUNT.toNat +
            pendingBuilderTotal state gloas index) := by
      rw [UInt64.toNat_sub_of_le _ _ enough, sumNat, debtNat]
    have covers : (amount ≤ builder.balance - (preset.MIN_DEPOSIT_AMOUNT + debt)) ↔
        preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
          amount.toNat ≤ builder.balance.toNat := by
      rw [UInt64.le_iff_toNat_le, remaining]
      have enoughNat := UInt64.le_iff_toNat_le.mp enough
      rw [sumNat, debtNat] at enoughNat
      omega
    simp only [low, ↓reduceIte, covers]

/-- An external bid fails at the first check that rejects its builder.

The checks run in order of lookup, activity, version, balance and signature.

A signature verifier error is returned as given. -/
theorem checkBidBuilder_external_eq {signed : SignedExecutionPayloadBid preset fork}
    (external : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD) :
    checkBidBuilder config checks state gloas signed =
      let index := signed.message.builderIndex
      match getBuilder state gloas index with
      | .error error => .error (.accessor error)
      | .ok builder =>
        let debt := pendingBuilderTotal state gloas index
        let minBalance := preset.MIN_DEPOSIT_AMOUNT.toNat + debt
        if ¬ (builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
            builder.withdrawableEpoch = FAR_FUTURE_EPOCH) then .error (.builderNotActive index)
        else if builder.version ≠ PAYLOAD_BUILDER_VERSION then .error (.notPayloadBuilder index)
        else if 2 ^ 64 ≤ debt then .error (.accessor (.balanceOverflow debt))
        else if 2 ^ 64 ≤ minBalance then .error (.accessor (.arith .overflow))
        else if ¬ minBalance + signed.message.value.toNat ≤ builder.balance.toNat then
          .error (.bidNotCovered index)
        else
          verifyExecutionPayloadBidSignature config checks state gloas signed >>= fun valid =>
            ensure (valid = true) (.invalidBidSignature index signed.message.slot) := by
  dsimp only
  unfold checkBidBuilder
  simp only [external, ↓reduceIte]
  cases found : getBuilder state gloas signed.message.builderIndex with
  | error error => simp [isActiveBuilder, found, liftAccessor, Except.mapError, bind, Except.bind]
  | ok builder =>
    have activity : isActiveBuilder state gloas signed.message.builderIndex =
        .ok (decide (builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
          builder.withdrawableEpoch = FAR_FUTURE_EPOCH)) := by
      simp only [isActiveBuilder, found, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      rw [Bool.eq_iff_iff]
      simp
    rw [activity]
    simp only [liftAccessor, Except.mapError, bind, Except.bind, ensure, decide_eq_true_eq]
    by_cases active : builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
        builder.withdrawableEpoch = FAR_FUTURE_EPOCH
    · simp only [active, true_and, not_true_eq_false, ↓reduceIte]
      by_cases version : builder.version = PAYLOAD_BUILDER_VERSION
      · simp only [ne_eq, version, eq_self, not_true_eq_false, ↓reduceIte]
        rw [canBuilderCoverBid_of_getBuilder found]
        by_cases debtOver : 2 ^ 64 ≤ pendingBuilderTotal state gloas signed.message.builderIndex
        · simp only [debtOver, ↓reduceIte]
        · simp only [debtOver, ↓reduceIte]
          by_cases sumOver : 2 ^ 64 ≤ preset.MIN_DEPOSIT_AMOUNT.toNat +
              pendingBuilderTotal state gloas signed.message.builderIndex
          · simp only [sumOver, ↓reduceIte]
          · simp only [sumOver, ↓reduceIte, decide_eq_true_eq, ite_not]
            by_cases covered : preset.MIN_DEPOSIT_AMOUNT.toNat +
                pendingBuilderTotal state gloas signed.message.builderIndex +
                signed.message.value.toNat ≤ builder.balance.toNat <;>
              simp only [covered, ↓reduceIte]
      · simp only [ne_eq, version, ↓reduceIte, not_false_eq_true]
    · simp only [active, ↓reduceIte, not_false_eq_true]

/-- An external bid passes exactly when its registered builder meets all five checks. -/
theorem checkBidBuilder_external_ok_iff {signed : SignedExecutionPayloadBid preset fork}
    (external : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD) :
    checkBidBuilder config checks state gloas signed = .ok () ↔
      let index := signed.message.builderIndex
      ∃ builder, getBuilder state gloas index = .ok builder ∧
        (builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
          builder.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
        builder.version = PAYLOAD_BUILDER_VERSION ∧
        preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
          signed.message.value.toNat ≤ builder.balance.toNat ∧
        verifyExecutionPayloadBidSignature config checks state gloas signed = .ok true := by
  rw [checkBidBuilder_external_eq external]
  dsimp only
  cases getBuilder state gloas signed.message.builderIndex with
  | error error => simp
  | ok builder =>
    simp only [Except.ok.injEq, exists_eq_left']
    by_cases active : builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
        builder.withdrawableEpoch = FAR_FUTURE_EPOCH
    · by_cases version : builder.version = PAYLOAD_BUILDER_VERSION
      · by_cases covered : preset.MIN_DEPOSIT_AMOUNT.toNat +
            pendingBuilderTotal state gloas signed.message.builderIndex +
            signed.message.value.toNat ≤ builder.balance.toNat
        · have bound := builder.balance.toNat_lt
          have debtFits : ¬ 2 ^ 64 ≤
              pendingBuilderTotal state gloas signed.message.builderIndex := by omega
          have sumFits : ¬ 2 ^ 64 ≤ preset.MIN_DEPOSIT_AMOUNT.toNat +
              pendingBuilderTotal state gloas signed.message.builderIndex := by omega
          simp [active, version, covered, debtFits, sumFits, bind_ok_iff, ensure_ok_iff]
        · simp only [active, ne_eq, version, eq_self, covered, ↓reduceIte, not_true_eq_false,
            not_false_eq_true, true_and, false_and, iff_false]
          split
          · simp
          · split <;> simp
      · simp [active, version]
    · simp [active]

/-- A bid passes its checks exactly when each of them holds. -/
theorem checkExecutionPayloadBid_ok_iff {signed : SignedExecutionPayloadBid preset fork} :
    checkExecutionPayloadBid config checks state gloas signed = .ok () ↔
      let bid := signed.message
      -- Its builder passes its checks.
      checkBidBuilder config checks state gloas signed = .ok () ∧
      -- It commits to at most the blobs of a block.
      bid.blobKzgCommitments.data.size ≤
        (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat ∧
      -- It is for the slot of the state, after genesis.
      bid.slot = state.slot ∧ GENESIS_SLOT < state.slot ∧
      -- It builds on the latest block hash.
      --
      -- Its block hash differs from that parent hash.
      bid.parentBlockHash = state.latestBlockHash gloas ∧ bid.blockHash ≠ bid.parentBlockHash ∧
      -- It builds on the root of the block at the slot before.
      getBlockRootAtSlot state (state.slot - 1) = .ok bid.parentBlockRoot ∧
      -- It builds on the RANDAO mix of the current epoch.
      getRandaoMix state (getCurrentEpoch state) = .ok bid.prevRandao := by
  unfold checkExecutionPayloadBid
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, exists_const]
  constructor
  · rintro ⟨⟨⟩, builder, blobs, slot, genesis, parentHash, blockHash, root, rootOk, rootEq, mix,
      mixOk, mixEq⟩
    exact ⟨builder, blobs, slot, genesis, parentHash, blockHash, rootEq ▸ rootOk, mixEq ▸ mixOk⟩
  · rintro ⟨builder, blobs, slot, genesis, parentHash, blockHash, rootOk, mixOk⟩
    exact ⟨(), builder, blobs, slot, genesis, parentHash, blockHash, _, rootOk, rfl, _, mixOk, rfl⟩

/-- A self-built bid that passes its checks has no value. -/
theorem value_eq_zero_of_selfBuild {signed : SignedExecutionPayloadBid preset fork}
    (checked : checkExecutionPayloadBid config checks state gloas signed = .ok ())
    (selfBuild : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) :
    signed.message.value = 0 := by
  unfold checkExecutionPayloadBid at checked
  obtain ⟨u, first, _⟩ := bind_ok_iff.mp checked
  unfold checkBidBuilder at first
  simp only [selfBuild, ↓reduceIte, ensure_ok_iff] at first
  exact first.1

/-- A bid with no value records no payment. -/
theorem recordBidPayment_of_value_eq_zero {bid : ExecutionPayloadBid preset fork}
    (free : bid.value = 0) : recordBidPayment state gloas bid = .ok state := by
  unfold recordBidPayment
  simp only [free, UInt64.lt_irrefl, ↓reduceIte]
  rfl

/-- A valid self-built bid leaves the pending payments as they were. -/
theorem builderPendingPayments_processExecutionPayloadBid_selfBuild
    {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after)
    (selfBuild : signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD) :
    after.builderPendingPayments gloas = state.builderPendingPayments gloas := by
  obtain ⟨checked, recorded, record, rfl⟩ := processExecutionPayloadBid_ok computed
  rw [recordBidPayment_of_value_eq_zero (value_eq_zero_of_selfBuild checked selfBuild),
    Except.ok.injEq] at record
  subst record
  rfl

/-- A bid with a value records one payment to the proposer of the slot. -/
theorem recordBidPayment_of_pos {bid : ExecutionPayloadBid preset fork}
    {recorded : BeaconState preset fork} (paid : 0 < bid.value)
    (record : recordBidPayment state gloas bid = .ok recorded) :
    ∃ proposer, ∃ position : Fin (2 * preset.SLOTS_PER_EPOCH.toNat),
      getBeaconProposerIndex state = .ok proposer ∧
      -- The payment sits at the position of the bid's slot in the second epoch of the list.
      --
      -- That second epoch is the half of the pending payments for the current epoch.
      position.val = preset.SLOTS_PER_EPOCH.toNat +
        (bid.slot % preset.SLOTS_PER_EPOCH).toNat ∧
      -- Every other field of the state is unchanged.
      recorded = { state with builderPendingPayments := fun _ =>
        (state.builderPendingPayments gloas).set position (bidPayment bid proposer) } := by
  unfold recordBidPayment at record
  simp only [paid, ↓reduceIte] at record
  obtain ⟨proposer, found, rest⟩ := bind_ok_iff.mp record
  obtain ⟨position, placed, kept⟩ := bind_ok_iff.mp rest
  rw [liftAccessor_ok] at found
  unfold bidPaymentPosition at placed
  split at placed
  · cases placed
  cases placed
  exact ⟨proposer, _, found, rfl, (Except.ok.inj kept).symm⟩

/-- A valid bid changes only the pending payments of builders, and becomes the latest bid. -/
theorem processExecutionPayloadBid_eq {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    ∃ payments, after = { state with
      builderPendingPayments := payments
      latestExecutionPayloadBid := fun _ => signed.message } := by
  obtain ⟨_, recorded, recordedOk, rfl⟩ := processExecutionPayloadBid_ok computed
  by_cases paid : 0 < signed.message.value
  · obtain ⟨_, _, _, _, rfl⟩ := recordBidPayment_of_pos paid recordedOk
    exact ⟨_, rfl⟩
  · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at recordedOk
    subst recordedOk
    exact ⟨_, rfl⟩

/-- The payment of a bid pays its value, from its builder, to the address it names. -/
theorem bidPayment_withdrawal (bid : ExecutionPayloadBid preset fork) (proposer : ValidatorIndex) :
    (bidPayment bid proposer).withdrawal = ⟨bid.feeRecipient, bid.value, bid.builderIndex⟩ ∧
      (bidPayment bid proposer).weight = 0 ∧ (bidPayment bid proposer).proposerIndex = proposer :=
  ⟨rfl, rfl, rfl⟩

/-- An envelope matches a block exactly when each check of the match holds. -/
theorem checkEnvelopeMatchesBlock_ok_iff {envelope : ExecutionPayloadEnvelope preset fork}
    {blockRoot parentRoot : Root} {slot : Slot} {parentBlockHash : Hash32}
    {bid : ExecutionPayloadBid preset fork} :
    checkEnvelopeMatchesBlock gloas envelope blockRoot slot parentRoot parentBlockHash bid =
        .ok () ↔
      -- It agrees with the bid on the builder and the gas limit.
      envelope.builderIndex = bid.builderIndex ∧ envelope.payload.gasLimit = bid.gasLimit ∧
      -- Its payload is for the slot of the block.
      envelope.payload.slotNumber gloas = slot ∧
      -- It names the block and the parent of the block.
      envelope.beaconBlockRoot = blockRoot ∧ envelope.parentBeaconBlockRoot = parentRoot ∧
      -- It agrees with the bid on the RANDAO mix and the block hash.
      envelope.payload.prevRandao = bid.prevRandao ∧ envelope.payload.blockHash = bid.blockHash ∧
      -- Its payload extends the given hash.
      envelope.payload.parentHash = parentBlockHash ∧
      -- It agrees with the bid on the root of its requests.
      Serialization.Ssz.SszType.hashTreeRoot envelope.executionRequests =
        .ok bid.executionRequestsRoot := by
  unfold checkEnvelopeMatchesBlock
  simp only [bind_ok_iff, ensure_ok_iff, liftSsz_ok, exists_const]
  constructor
  · rintro ⟨builder, gas, slot, root, parent, randao, hash, parentHash, _, requestsOk, rfl⟩
    exact ⟨builder, gas, slot, root, parent, randao, hash, parentHash, requestsOk⟩
  · rintro ⟨builder, gas, slot, root, parent, randao, hash, parentHash, requestsOk⟩
    exact ⟨builder, gas, slot, root, parent, randao, hash, parentHash, _, requestsOk, rfl⟩

/-- An envelope passes its checks exactly when each of them holds. -/
theorem verifyExecutionPayloadEnvelope_ok_iff {engine : ExecutionEngine preset fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} :
    verifyExecutionPayloadEnvelope config checks engine state gloas signed = .ok () ↔
      let envelope := signed.message
      let payload := envelope.payload
      let bid := state.latestExecutionPayloadBid gloas
      -- Its signer signed it.
      verifyExecutionPayloadEnvelopeSignature config checks state gloas signed = .ok true ∧
      -- It names the latest block of the state.
      (∃ stateRoot, Serialization.Ssz.SszType.hashTreeRoot state = .ok stateRoot ∧
        Serialization.Ssz.SszType.hashTreeRoot { state.latestBlockHeader with stateRoot } =
          .ok envelope.beaconBlockRoot) ∧
      -- It names that block's parent.
      envelope.parentBeaconBlockRoot = state.latestBlockHeader.parentRoot ∧
      -- It agrees with the bid of that block on the builder and the RANDAO mix.
      envelope.builderIndex = bid.builderIndex ∧ payload.prevRandao = bid.prevRandao ∧
      -- It also agrees on the gas limit and the block hash.
      payload.gasLimit = bid.gasLimit ∧ payload.blockHash = bid.blockHash ∧
      -- It also agrees on the root of its requests.
      Serialization.Ssz.SszType.hashTreeRoot envelope.executionRequests =
        .ok bid.executionRequestsRoot ∧
      -- Its payload is for the slot of the state and extends the latest block hash.
      payload.slotNumber gloas = state.slot ∧ payload.parentHash = state.latestBlockHash gloas ∧
      -- Its payload has the slot's time.
      computeTimeAtSlot config state.genesisTime state.slot = .ok payload.timestamp ∧
      -- Its withdrawals have the root of those that the state expects.
      (∃ root, Serialization.Ssz.SszType.hashTreeRoot
          (payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok root ∧
        Serialization.Ssz.SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) =
          .ok root) ∧
      -- The bid commits to a bounded number of blobs.
      --
      -- The execution layer accepts the request.
      ∃ bound, engine.verifyAndNotifyNewPayload
        (envelope.newPayloadRequest bid.blobKzgCommitments.data bound) = .ok true := by
  unfold verifyExecutionPayloadEnvelope
  simp only [bind_ok_iff, ensure_ok_iff, liftSsz_ok, liftAccessor_ok, liftArith, mapError_ok_iff,
    exists_const]
  constructor
  · rintro ⟨stateRoot, stateRootOk, _, blockRootOk, ⟨⟩, matched, _, timeOk, rfl, _, withdrawalsOk,
      _, expectedOk, rfl, _, signature, rfl, accepted⟩
    obtain ⟨builder, gas, slot, rfl, parent, randao, hash, parentHash, requestsOk⟩ :=
      checkEnvelopeMatchesBlock_ok_iff.mp matched
    refine ⟨signature, ⟨stateRoot, stateRootOk, blockRootOk⟩, parent, builder, randao, gas, hash,
      requestsOk, slot, parentHash, timeOk, ⟨_, withdrawalsOk, expectedOk⟩, ?_⟩
    split at accepted
    · next bound =>
      simp only [bind_ok_iff, liftSsz_ok, ensure_ok_iff] at accepted
      obtain ⟨_, valid, rfl⟩ := accepted
      exact ⟨bound, valid⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted
  · rintro ⟨signature, ⟨stateRoot, stateRootOk, blockRootOk⟩, parent, builder, randao, gas, hash,
      requestsOk, slot, parentHash, timeOk, ⟨_, withdrawalsOk, expectedOk⟩, bound, accepted⟩
    refine ⟨stateRoot, stateRootOk, _, blockRootOk, (),
      checkEnvelopeMatchesBlock_ok_iff.mpr ⟨builder, gas, slot, rfl, parent, randao, hash,
        parentHash, requestsOk⟩, _, timeOk, rfl, _, withdrawalsOk, _, expectedOk, rfl, true,
      signature, rfl, ?_⟩
    simp [bound, accepted, bind, Except.bind, liftSsz, Except.mapError, ensure]

/-- An execution layer that rejects every payload rejects every envelope. -/
theorem verifyExecutionPayloadEnvelope_constant_false
    {signed : SignedExecutionPayloadEnvelope preset fork} :
    verifyExecutionPayloadEnvelope config checks (.constant false) state gloas signed ≠ .ok () := by
  intro verified
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, accepted⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp verified
  simp [ExecutionEngine.constant] at accepted

end EthLib.Consensus
