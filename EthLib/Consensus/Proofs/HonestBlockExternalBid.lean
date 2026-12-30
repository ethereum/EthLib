module

public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.Transition.BuilderStakePq

/-!
# Proofs: PQ blocks with the signed bid of an external builder

From PQ, the steps of a block before its operations pass when its bid comes from another builder.

That builder signs the bid with leanXMSS, and can cover it before the block.

[EIP-7732] adds the builders and their bids; [EIP-8530] gives builders leanXMSS keys at PQ.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#builder-payments
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Settling the parent payment raises what a builder owes by at most the value held back for it. -/
private theorem pendingBuilderTotal_settleParentPayment_le {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork}
    (computed : settleParentPayment state gloas = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  unfold settleParentPayment at computed
  cases located : parentPaymentPosition state with
  | some position =>
    rw [located] at computed
    rw [pendingBuilderTotal_settleBuilderPayment (liftAccessor_ok.mp computed)]
    exact Nat.le_add_right _ _
  | none =>
    rw [located] at computed
    dsimp only at computed
    by_cases valued : 0 < (state.latestExecutionPayloadBid gloas).value
    -- With no payment to settle, the value of the latest bid joins the queue of withdrawals.
    · rw [ite_eq_left valued, Except.ok.injEq] at computed
      subst computed
      have lateOpen : latePaymentOpen state gloas = true := by simp [latePaymentOpen, located]
      unfold pendingBuilderTotal lateBidValue
      dsimp only
      rw [Array.toList_push, owedBy_append, lateOpen]
      by_cases same : (state.latestExecutionPayloadBid gloas).builderIndex = index
      · simp [owedBy, same]
        omega
      · simp [owedBy, same]
    · rw [ite_eq_right valued, Except.ok.injEq] at computed
      subst computed
      exact Nat.le_add_right _ _

/-- From Gloas, the parent payload raises what a builder owes by at most the value held back. -/
private theorem pendingBuilderTotal_processParentExecutionPayload_le {gloas : .glamsterdam ≤ fork}
    {state parented : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (paid : processParentExecutionPayload config checks state gloas body = .ok parented)
    (index : BuilderIndex) :
    pendingBuilderTotal parented gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  rcases processParentExecutionPayload_ok paid with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, requested, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact Nat.le_add_right _ _
  -- After the settlement, the requests leave the payments and the queue of withdrawals as they are.
  have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
  obtain ⟨-, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
  have same :
      pendingBuilderTotal requested gloas index = pendingBuilderTotal settled gloas index := by
    unfold pendingBuilderTotal
    rw [voluntary.withdrawals, voluntary.payments, withdrawals, payments, validators.withdrawals,
      validators.payments]
  change pendingBuilderTotal requested gloas index ≤ _
  rw [same]
  exact pendingBuilderTotal_settleParentPayment_le settledOk index

/-- From Gloas, an active builder that asks no exit still covers its bid after the withdrawals.

It must cover the bid before the block, with the value held back for its latest bid set aside. -/
private theorem canBuilderCoverBid_processWithdrawals
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {state parented headed withdrawn : BeaconState preset fork} {block : BeaconBlock preset fork}
    {gloas : .glamsterdam ≤ fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    {index : BuilderIndex} {builder : Builder} {value : Gwei}
    -- The debt of each builder is covered before the block.
    (covered : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries, with room for the parent deposits.
    (buildersFit : (state.builders gloas).data.size +
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The builder at `index` is `builder`, and it is active.
    (found : getBuilder state gloas index = .ok builder)
    (active : isActiveBuilder state gloas index = .ok true)
    -- No exit request from its address names it in the parent requests.
    (notAsked : ¬ ExitAsked gloas block.body builder)
    -- Its balance covers the minimum deposit, its debt, the value held back and the bid.
    (solvent : preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
      lateBidValue state gloas index + value.toNat ≤ builder.balance.toNat)
    -- The parent payload, the header and the withdrawals pass.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    (headerOk : processBlockHeader parented block = .ok headed)
    (withdrawnOk : processWithdrawals headed capella payload = .ok withdrawn) :
    -- The builder keeps its version and leanXMSS key.
    ∃ current, getBuilder withdrawn gloas index = .ok current ∧
      current.version = builder.version ∧ current.xmssPubkey = builder.xmssPubkey ∧
      -- It is still active, and covers the bid.
      isActiveBuilder withdrawn gloas index = .ok true ∧
      canBuilderCoverBid withdrawn gloas index value = .ok true := by
  have activeParts : builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH := by
    simpa only [isActiveBuilder, found, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using active
  -- The parent payload keeps the builder, since its address asks no exit.
  obtain ⟨parentedBuilder, parentedRead, kept⟩ :=
    (processParentExecutionPayload_keepsUnlessAsked twoSlots paid builder
      (getBuilder_eq_ok_iff.mp found) activeParts.2).resolve_left notAsked
  -- The header keeps the registries, and the parent payload keeps the number of validators.
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq headerOk
  have headedFound : getBuilder headed gloas index = .ok parentedBuilder := by
    rw [headedEq]
    exact getBuilder_eq_ok_iff.mpr parentedRead
  have parentedValidators : parented.validators.data.size = state.validators.data.size :=
    processParentExecutionPayload_step_of
      (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ same => by rw [same])
      (fun ok => (sameSizes_processWithdrawalRequest ok).1)
      (fun ok => (sameSizes_processConsolidationRequest ok).1)
      (fun ok => (sameSizes_processVoluntaryExitRequest ok).1) paid
  have headedValidators : headed.validators.data.size ≤ 2 ^ 40 := by
    rw [headedEq, parentedValidators]
    exact validatorsFit
  have headedBuilders : (headed.builders gloas).data.size ≤ 2 ^ 40 := by
    have grown := processParentExecutionPayload_builders_le paid
    rw [headedEq]
    exact Nat.le_trans grown buildersFit
  -- The withdrawals take from the builder exactly what it owes in the queue they read.
  have far : parentedBuilder.withdrawableEpoch = FAR_FUTURE_EPOCH :=
    kept.withdrawableEpoch.trans activeParts.2
  obtain ⟨read, dropped, balance⟩ :=
    (covered.headed paid headerOk).1.processWithdrawals_builderBalance_of_notExiting
      headedValidators headedBuilders (getCurrentEpoch_ne_farFuture twoSlots headed) withdrawnOk
      headedFound far
  -- They change no builder but in its balance.
  have keptFields := congrArg (·[index.toNat]?)
    (processWithdrawals_builders_balanceOnly (gloas := gloas) withdrawnOk)
  simp only [Array.getElem?_map, getBuilder_eq_ok_iff.mp headedFound, Option.map_some] at keptFields
  obtain ⟨current, currentRead, same⟩ := Option.map_eq_some_iff.mp keptFields
  have field := fun {α : Type} (read : Builder → α) => congrArg read same
  have currentFound : getBuilder withdrawn gloas index = .ok current :=
    getBuilder_eq_ok_iff.mpr currentRead
  -- What the builder owes falls by what the withdrawals pay it from the queue.
  have owed : pendingBuilderTotal withdrawn gloas index +
      owedBy index ((headed.builderPendingWithdrawals gloas).data.toList.take read) =
      pendingBuilderTotal headed gloas index := by
    have parts := owedBy_append (index := index)
      ((headed.builderPendingWithdrawals gloas).data.toList.take read)
      ((headed.builderPendingWithdrawals gloas).data.toList.drop read)
    rw [List.take_append_drop] at parts
    unfold pendingBuilderTotal
    rw [processWithdrawals_payments gloas withdrawnOk, dropped]
    omega
  have headedOwed : pendingBuilderTotal headed gloas index =
      pendingBuilderTotal parented gloas index := by
    rw [headedEq]
    rfl
  have raised := pendingBuilderTotal_processParentExecutionPayload_le paid index
  have balances : builderBalance withdrawn gloas index + owedBy index
      ((headed.builderPendingWithdrawals gloas).data.toList.take read) =
      parentedBuilder.balance.toNat := by
    simpa [builderBalance, getBuilder_eq_ok_iff.mp headedFound] using balance
  have currentBalance : builderBalance withdrawn gloas index = current.balance.toNat := by
    simp [builderBalance, currentRead]
  have lower := kept.balance
  -- The finalized checkpoint stays, so the builder stays active.
  have finalized : withdrawn.finalizedCheckpoint = state.finalizedCheckpoint :=
    (frame_processWithdrawals withdrawnOk).finalized.trans
      ((frame_processBlockHeader headerOk).finalized.trans
        (frame_processParentExecutionPayload paid).finalized)
  refine ⟨current, currentFound, (field (·.version)).trans kept.version,
    (field (·.xmssPubkey)).trans kept.xmssPubkey, ?_, ?_⟩
  · have deposited : current.depositEpoch = builder.depositEpoch :=
      (field (·.depositEpoch)).trans kept.depositEpoch
    have withdrawable : current.withdrawableEpoch = FAR_FUTURE_EPOCH :=
      (field (·.withdrawableEpoch)).trans far
    simp only [isActiveBuilder, currentFound, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, deposited, withdrawable,
      finalized]
    exact ⟨activeParts.1, trivial⟩
  · have pendingLt : pendingBuilderTotal withdrawn gloas index < 2 ^ 64 := by
      have := current.balance.toNat_lt
      omega
    obtain ⟨pending, pendingNat⟩ := Uint64.exists_toNat_eq pendingLt
    exact canBuilderCoverBid_eq_ok_true_iff.mpr ⟨current, pending, currentFound,
      getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨pendingLt, pendingNat⟩, by omega⟩

/-- From PQ, the steps of a block before its operations pass with the bid of an external builder.

That builder signs the bid with leanXMSS, is active, and covers the bid before the block.

The parent payload and the withdrawals after it must pass, two assumptions.

The state they reach names the proposer.

It agrees with the state after the parent payload on what the attestations read.

Its mixes are those of that state, but for the mix of the current epoch. -/
theorem stateBeforeOperations_externalBid_of_pq [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The states before and after the parent step, and the block inputs.
    {state parented : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32} {gloas : .glamsterdam ≤ fork}
    -- The block is at the slot of the state, and names its proposer and the latest header.
    (slot : block.slot = state.slot)
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Its VRF reveal is the reveal of the slot of the state, from the seed.
    (vrfReveal : block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    -- The proposer is not slashed and holds the root of the VRF tree of the seed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧ validator.vrfRoot = computeVrfRoot vrfSeed)
    -- The slot lies inside the VRF tree, and comes after that of the latest header.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : Sized block.body)
    -- The block carries the signed bid `signed`, for the slot of the state.
    {signed : SignedExecutionPayloadBid preset fork}
    (carried : block.body.signedExecutionPayloadBid gloas = signed)
    (bidSlot : signed.message.slot = state.slot)
    -- The bid builds on the latest block hash, or on the hash of the parent bid.
    (bidParentHash : signed.message.parentBlockHash = state.latestBlockHash gloas ∨
      signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    -- The payload of the bid is a new block of the execution layer.
    (bidBlockHash : signed.message.blockHash ≠ signed.message.parentBlockHash)
    -- The bid names the block root of the slot before, and the mix of the current epoch.
    (bidParentRoot : getBlockRootAtSlot state (state.slot - 1) = .ok signed.message.parentBlockRoot)
    (bidRandao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao)
    -- The bid commits to at most the blobs of a block at the current epoch.
    (bidBlobs : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The bid names `builder`, which is not the self-build index, is active and has the version.
    {builder : Builder}
    (notSelf : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    (version : builder.version = PAYLOAD_BUILDER_VERSION)
    -- Its balance covers the minimum deposit, its debt, the value held back and the bid.
    (solvent : preset.MIN_DEPOSIT_AMOUNT.toNat +
      pendingBuilderTotal state gloas signed.message.builderIndex +
      lateBidValue state gloas signed.message.builderIndex + signed.message.value.toNat ≤
        builder.balance.toNat)
    -- No exit request from its address names it in the parent requests.
    (notAsked : ¬ ExitAsked gloas block.body builder)
    -- The builder's leanXMSS key accepts the signatures of its secret key at the leaf used.
    {prover : XMSSProver} {xmssKey : Bytes32} {leaf : UInt64}
    {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    (keyPair : ∀ root,
      checks.xmss.verify builder.xmssPubkey root (prover.sign xmssKey leaf root) = true)
    -- The signing state has the genesis validators root of the state.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The fork version of the current epoch is the one scheduled for the epoch of the bid.
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    -- The bid carries the leanXMSS signature of the builder at that leaf.
    (signedBy : getExecutionPayloadBidXmssSignature config signer prover signed.message
      xmssKey leaf = .ok (signed.xmssSignature pq))
    -- The debt of each builder is covered, and the registries fit 2^40 entries.
    (covered : BuilderDebtCovered state gloas)
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (state.builders gloas).data.size +
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The parent payload step succeeds.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass on the state after the header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- The steps before the operations succeed.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The state still names the proposer.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- The attestation inputs agree with those after the parent step.
      AttestationReadsKept config parented input ∧
      -- Only the mix of the current epoch can change.
      MixesKeptBut (getCurrentEpoch parented) parented input := by
  obtain ⟨validator, registered, notSlashed, committed⟩ := owned
  have late : ¬ fork < .pq := Nat.not_lt.mpr pq
  -- From PQ no BLS reveal is checked, so the BLS key passed is never read.
  refine stateBeforeOperations_of_bidStep (Nat.le_trans (by decide) pq) apart slot proposer parent
    (fun early => absurd early late) (fun _ => vrfReveal) (key := ⟨1, by decide⟩)
    (fun early => absurd early late)
    ⟨validator, registered, notSlashed, fun early => absurd early late, fun _ => committed⟩
    (fun _ => inTree) fresh sized paid withdraws fun headed withdrawn headerOk withdrawnOk => ?_
  -- A full parent records the hash of its bid, on which the bid of the block builds.
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have hashP : parented.latestBlockHash gloas = signed.message.parentBlockHash := by
    rcases processParentExecutionPayload_ok paid with ⟨empty, -, rfl⟩ |
      ⟨full, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
    · rw [carried] at empty
      exact (bidParentHash.resolve_right empty).symm
    · rw [carried] at full
      exact full.symm
  -- The header and the withdrawals keep what the checks of the bid read.
  have header := payloadInputs_processBlockHeader headerOk
  have withdrawals := payloadInputs_processWithdrawals withdrawnOk
  have frame := (frame_processParentExecutionPayload paid).trans
    ((frame_processBlockHeader headerOk).trans (frame_processWithdrawals withdrawnOk))
  have slotW : withdrawn.slot = state.slot :=
    withdrawals.slot.trans (header.slot.trans inputsP.slot)
  have epochW : getCurrentEpoch withdrawn = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotW]
  -- The builder is still active after the withdrawals, and covers the bid.
  obtain ⟨current, currentFound, currentVersion, currentKey, currentActive, currentCovers⟩ :=
    canBuilderCoverBid_processWithdrawals twoSlots covered validatorsFit buildersFit found active
      notAsked solvent paid headerOk withdrawnOk
  obtain ⟨bidded, biddedOk, reads⟩ := processExecutionPayloadBid_exists_ok_of_xmssSign gloas pq
    notSelf (by intro zero; rw [zero] at twoSlots; simp at twoSlots) currentFound currentActive
    (currentVersion.trans version) currentCovers (by rw [currentKey]; exact keyPair)
    (chain.trans frame.genesisValidatorsRoot.symm)
    (by rw [frame.forkVersions, epochW]; exact scheduled)
    signedBy (by rw [epochW]; exact bidBlobs) (bidSlot.trans slotW.symm)
    (by rw [slotW]; exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh)
    ((congrFun (withdrawals.latestBlockHash.trans header.latestBlockHash) gloas).trans hashP).symm
    bidBlockHash
    (by
      unfold getBlockRootAtSlot
      rw [slotW, withdrawals.blockRoots, header.blockRoots, inputsP.blockRoots]
      exact bidParentRoot)
    (by
      unfold getRandaoMix
      rw [epochW, withdrawals.randaoMixes, header.randaoMixes, inputsP.randaoMixes]
      exact bidRandao)
  -- The bid adds no weight to a pending payment.
  rw [carried]
  exact ⟨bidded, biddedOk, reads.payments gloas⟩

end EthLib.Consensus
