module

public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.Transition.BuilderStakePq

/-!
# Proofs: PQ blocks with the signed bid of an external builder

From PQ, the steps of a block before its operations pass when its bid comes from another builder.

That builder signs the bid with leanXMSS, and can cover it before the block.

[EIP-7732] adds the builders and their bids; [EIP-8530] has builders sign their bids with leanXMSS.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7732.md#staked-builders
[EIP-8530]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From Gloas, an active builder that asks no exit covers its bid after the steps before the bid.

It must cover the bid before the block, with the value held back for its latest bid set aside. -/
private theorem canBuilderCoverBid_of_parentPayload_withdrawals
    -- The states between the steps, the block, the builder and the value of the bid.
    {state parented headed withdrawn : BeaconState preset fork} {block : BeaconBlock preset fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    {index : BuilderIndex} {builder : Builder} {value : Gwei}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The debt of each builder is covered before the block.
    (covered : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries, with room for the parent deposits.
    (buildersFit : (state.builders gloas).data.size +
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    -- The builder at `index` is `builder`.
    (found : getBuilder state gloas index = .ok builder)
    -- It is active.
    (active : isActiveBuilder state gloas index = .ok true)
    -- No exit request from its address names it in the parent requests.
    (notAsked : ¬ BuilderExitRequested gloas block.body builder)
    -- A sufficient cover: its balance holds the minimum deposit, debt, value held back and bid.
    (solvent : preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index +
      lateBidValue state gloas index + value.toNat ≤ builder.balance.toNat)
    -- The parent payload takes `state` to `parented`.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header takes `parented` to `headed`.
    (headerOk : processBlockHeader parented block = .ok headed)
    -- The withdrawals take `headed` to `withdrawn`.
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
  have headedValidators : headed.validators.data.size ≤ 2 ^ 40 := by
    rw [headedEq, processParentExecutionPayload_validators_size paid]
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
  obtain ⟨current, currentFound, same⟩ := getBuilder_processWithdrawals withdrawnOk headedFound
  have field := fun {α : Type} (read : Builder → α) => congrArg read same
  -- What the builder owes falls by what the withdrawals take from it in the queue.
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
    simp [builderBalance, getBuilder_eq_ok_iff.mp currentFound]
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

The parent payload, the withdrawals and the leanXMSS key pair of the builder are assumptions.

The state reached names the proposer.

It keeps the attestation reads and all mixes but the current of the state after the parent step. -/
theorem stateBeforeOperations_externalBid_of_pq_le [LawfulSszType (BeaconBlockBody preset fork)]
    -- The states before and after the parent step, the block, its signed bid and its builder.
    {state parented : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    {signed : SignedExecutionPayloadBid preset fork} {builder : Builder}
    -- The leanXMSS prover, secret key and leaf of the builder, and the state it signs from.
    {prover : XMSSProver} {xmssKey : Bytes32} {leaf : UInt64}
    {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The fork is Gloas or later, as PQ is.
    {gloas : .glamsterdam ≤ fork}
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The block is at the slot of the state.
    (slot : block.slot = state.slot)
    -- It names the proposer of that slot.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- Its parent is the latest block header of the state.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Its VRF reveal is the reveal of the slot of the state, from the seed.
    (vrfReveal : block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    -- The proposer is not slashed and holds the root of the VRF tree of the seed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧ validator.vrfRoot = computeVrfRoot vrfSeed)
    -- The slot lies inside the VRF tree.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : Sized block.body)
    -- The block carries the signed bid `signed`.
    (carried : block.body.signedExecutionPayloadBid gloas = signed)
    -- The bid is for the slot of the state.
    (bidSlot : signed.message.slot = state.slot)
    -- The bid builds on the latest block hash, or on the hash of the parent bid.
    (bidParentHash : signed.message.parentBlockHash = state.latestBlockHash gloas ∨
      signed.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    -- The payload of the bid is a new block of the execution layer.
    (bidBlockHash : signed.message.blockHash ≠ signed.message.parentBlockHash)
    -- The bid names the block root of the slot before.
    (bidParentRoot : getBlockRootAtSlot state (state.slot - 1) = .ok signed.message.parentBlockRoot)
    -- The bid names the mix of the current epoch.
    (bidRandao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao)
    -- The bid commits to at most the blob limit of the current epoch.
    (bidBlobs : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The bid names a builder by an index other than the self-build one.
    (notSelf : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    -- The builder at that index is `builder`.
    (found : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- It is active.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- It has the version of payload builders.
    (version : builder.version = PAYLOAD_BUILDER_VERSION)
    -- A sufficient cover: its balance holds the minimum deposit, debt, value held back and bid.
    (solvent : preset.MIN_DEPOSIT_AMOUNT.toNat +
      pendingBuilderTotal state gloas signed.message.builderIndex +
      lateBidValue state gloas signed.message.builderIndex + signed.message.value.toNat ≤
        builder.balance.toNat)
    -- No exit request from its address names it in the parent requests.
    (notAsked : ¬ BuilderExitRequested gloas block.body builder)
    -- Assume the leanXMSS verifier accepts, under the builder's key, what the prover signs.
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
    -- The debt of each builder is covered before the block.
    (covered : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries, with room for the parent deposits.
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
    (fun early => absurd early late) (fun _ => vrfReveal) (by rw [carried]; exact bidParentHash)
    (key := ⟨1, by decide⟩) (fun early => absurd early late)
    ⟨validator, registered, notSlashed, fun early => absurd early late, fun _ => committed⟩
    (fun _ => inTree) fresh sized paid withdraws
    fun headed withdrawn headerOk withdrawnOk slotW rootsW mixesW hashW => ?_
  -- The steps before keep the fork versions and the genesis validators root.
  have frame := (frame_processParentExecutionPayload paid).trans
    ((frame_processBlockHeader headerOk).trans (frame_processWithdrawals withdrawnOk))
  have epochW : getCurrentEpoch withdrawn = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotW]
  -- The builder is still active after the withdrawals, and covers the bid.
  obtain ⟨current, currentFound, currentVersion, currentKey, currentActive, currentCovers⟩ :=
    canBuilderCoverBid_of_parentPayload_withdrawals twoSlots covered validatorsFit buildersFit found
      active notAsked solvent paid headerOk withdrawnOk
  rw [carried] at hashW ⊢
  obtain ⟨bidded, biddedOk, -⟩ := processExecutionPayloadBid_exists_ok_of_xmssSign gloas pq
    notSelf (by intro zero; rw [zero] at twoSlots; simp at twoSlots) currentFound currentActive
    (currentVersion.trans version) currentCovers (by rw [currentKey]; exact keyPair)
    (chain.trans frame.genesisValidatorsRoot.symm)
    (by rw [frame.forkVersions, epochW]; exact scheduled)
    signedBy (by rw [epochW]; exact bidBlobs) (bidSlot.trans slotW.symm)
    (by rw [slotW]; exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh) hashW.symm bidBlockHash
    (by unfold getBlockRootAtSlot; rw [slotW, rootsW]; exact bidParentRoot)
    (by unfold getRandaoMix; rw [epochW, mixesW]; exact bidRandao)
  exact ⟨bidded, biddedOk⟩

end EthLib.Consensus
