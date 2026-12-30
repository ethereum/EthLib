module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.Transition.ParentRequests
public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.HonestBuilder
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock

/-!
# Proofs: post-quantum blocks with signed external builder bids

From PQ, a block with a signed external builder bid passes its pre-operation steps.

When operations pass on a sized state, the signed block passes and keeps builder solvency.
-/

@[expose] public section

namespace EthLib.Consensus


open EthLib EthLib.Base EthLib.Consensus
open EthLib.Cryptography.Xmss EthLib.Cryptography.Vrf
open EthLib.Serialization.Ssz EthLib.Serialization.Ssz.SszType

/-! ## Block-prefix frame helpers -/

/-- Fields kept by the header and execution steps of a block. -/
private def keptFields {preset : Preset} {fork : Fork} (state : BeaconState preset fork) :=
  (state.slot, state.validators, state.previousJustifiedCheckpoint,
    state.currentJustifiedCheckpoint, state.blockRoots, state.previousEpochParticipation,
    state.currentEpochParticipation, state.forkVersions, state.genesisValidatorsRoot,
    state.currentSyncCommittee, state.randaoMixes, state.proposerLookahead, state.eth1Data,
    state.eth1DataVotes, state.eth1DepositIndex, state.depositRequestsStartIndex,
    state.pendingDeposits, state.slashings, state.inactivityScores,
    state.depositBalanceToConsume, state.exitBalanceToConsume)

/-- The execution part of a block keeps the fields in `keptFields`. -/
private theorem keptFields_processBlockExecution {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    keptFields after = keptFields state := by
  refine processBlockExecution_of_writes (fun s t => keptFields t = keptFields s) rfl
    (fun one two => two.trans one) (fun ok => ?_) (fun _ _ => rfl) computed
  refine processWithdrawals_of (fun s t => keptFields t = keptFields s) rfl
    (fun _ applied => ?_) ok
  refine applyExpectedWithdrawals_of_setters (fun s t => keptFields t = keptFields s)
    (fun _ => rfl) (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq withdrawn]
  rfl

/-- `processWithdrawals` keeps the fields in `keptFields`. -/
private theorem keptFields_processWithdrawals {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    keptFields after = keptFields state := by
  refine processWithdrawals_of (fun s t => keptFields t = keptFields s) rfl
    (fun _ applied => ?_) computed
  refine applyExpectedWithdrawals_of_setters (fun s t => keptFields t = keptFields s)
    (fun _ => rfl) (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq withdrawn]
  rfl

/-- `processWithdrawals` preserves `finalizedCheckpoint`. -/
private theorem finalizedCheckpoint_processWithdrawals {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    after.finalizedCheckpoint = state.finalizedCheckpoint := by
  refine processWithdrawals_of (fun s t => t.finalizedCheckpoint = s.finalizedCheckpoint) rfl
    (fun _ applied => ?_) computed
  refine applyExpectedWithdrawals_of_setters
    (fun s t => t.finalizedCheckpoint = s.finalizedCheckpoint) (fun _ => rfl)
    (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq withdrawn]

/-- The header of a block passes when slot, proposer, parent root, and body size match. -/
private theorem processBlockHeader_pq {preset : Preset} {fork : Fork}
    -- The block header matches the state and proposer.
    [LawfulSszType (BeaconBlockBody preset fork)] {state : BeaconState preset fork}
    -- Hypothesis for this step.
    {block : BeaconBlock preset fork} (slot : block.slot = state.slot)
    -- Hypothesis for this step.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- Hypothesis for this step.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Hypothesis for this step.
    {validator : Validator} (found : getValidator state block.proposerIndex = .ok validator)
    -- Hypothesis for this step.
    (notSlashed : validator.slashed = false) (fresh : state.latestBlockHeader.slot < state.slot)
    (sized : Sized block.body) :
    -- Block processing succeeds.
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total sized
  simp only [processBlockHeader, ensure, slot, fresh, proposer, parent,
    rooted, found, notSlashed, liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure,
    Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- From PQ, `processRandao` passes via VRF verification without touching pre-PQ BLS proofs. -/
private theorem processRandao_ok_of_pq {preset : Preset} {fork : Fork} {config : Config}
    -- The VRF reveal matches the proposer commitment.
    {checks : SignatureChecks} (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {vrfSeed : Bytes32} {proposerIndex : ValidatorIndex}
    -- Hypothesis for this step.
    {proposer : Validator} (nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0)
    -- Hypothesis for this step.
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    -- Hypothesis for this step.
    (registered : getValidator state proposerIndex = .ok proposer)
    -- Hypothesis for this step.
    (committed : proposer.vrfRoot = computeVrfRoot vrfSeed)
    -- Hypothesis for this step.
    (revealed : body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    -- The slot fits inside the VRF tree depth.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    -- Property preserved by this step.
    ∃ after, processRandao config checks state body = .ok after := by
  have valid : randaoRevealValid config checks state body proposer = .ok true :=
    randaoRevealValid_computeVrfProof pq committed revealed inTree
  unfold processRandao getRandaoMix readCircular writeCircularRooted
  simp only [liftAccessor, proposes, registered, valid, Except.mapError, bind, Except.bind, pure,
    Except.pure, ensure, ↓reduceIte, nonzero, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Non-increasing balances and an unchanged registry keep the stake sum bounded. -/
private theorem stakeSum_le_of_down {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} (validators : after.validators = state.validators)
    (sizes : after.balances.data.size = state.balances.data.size)
    (down : ∀ index, BalanceDown index state after) : stakeSum after ≤ stakeSum state := by
  unfold stakeSum
  rw [validators]
  refine List.Forall₂.sum_le_sum
    (List.forall₂_iff_get.mpr ⟨by simp [sizes], fun i lt lt' => ?_⟩)
  simp only [List.length_zipWith, Array.length_toList, Nat.lt_min] at lt lt'
  simp only [List.get_eq_getElem, List.getElem_zipWith, Array.getElem_toList]
  refine max_le_max (Nat.le_refl _) (UInt64.le_iff_toNat_le.mp ?_)
  obtain ⟨later, found, le⟩ := down i _ (Array.getElem?_eq_getElem lt'.2)
  rw [Array.getElem?_eq_getElem lt.2, Option.some.injEq] at found
  rw [found]
  exact le

/-- Preserved registry, non-increasing balances, and preserved accounting keep `WithinBudget`. -/
private theorem withinBudget_of_kept {preset : Preset} {fork : Fork}
    -- Validator balances did not grow across the step.
    {state input : BeaconState preset fork} {budget scoreBound : Nat}
    -- Hypothesis for this step.
    (validators : input.validators = state.validators)
    (matching : BalancesMatch state → BalancesMatch input)
    (down : ∀ index, BalanceDown index state input)
    -- Hypothesis for this step.
    (pendingI : input.pendingDeposits = state.pendingDeposits)
    -- Hypothesis for this step.
    (slashingsI : input.slashings = state.slashings)
    -- Hypothesis for this step.
    (scoresI : input.inactivityScores = state.inactivityScores)
    -- Hypothesis for this step.
    (depositI : input.depositBalanceToConsume = state.depositBalanceToConsume)
    -- Hypothesis for this step.
    (exitI : input.exitBalanceToConsume = state.exitBalanceToConsume)
    (holds : WithinBudget budget scoreBound state) :
    -- Property preserved by this step.
    WithinBudget budget scoreBound input := by
  have matched := matching holds.matched
  have sizes : input.balances.data.size = state.balances.data.size := by
    have before := holds.matched
    unfold BalancesMatch at matched before
    rw [matched, before, validators]
  have pending : pendingDepositSum input = pendingDepositSum state := by
    unfold pendingDepositSum
    rw [pendingI]
  refine ⟨?_, matched, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact holds.within
  · rw [validators]
    exact holds.capped
  · have := stakeSum_le_of_down validators sizes down
    have := holds.funded
    omega
  · unfold slashedBalanceSum
    rw [slashingsI]
    exact holds.slashed
  · rw [scoresI]
    exact holds.scored
  · rw [depositI, exitI]
    exact holds.carried

/-! ## Part 1: External builder survival and solvency across parent payload and withdrawals -/

/-- Fields of an active builder preserved across parent payload requests and withdrawals. -/
private def BuilderIdentityKept {preset : Preset} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (builder : Builder) (state : BeaconState preset fork) : Prop :=
  ∃ current : Builder, getBuilder state gloas index = .ok current ∧
    current.pubkey = builder.pubkey ∧
    current.version = builder.version ∧
    current.depositEpoch = builder.depositEpoch ∧
    current.withdrawableEpoch = builder.withdrawableEpoch ∧
    current.xmssPubkey = builder.xmssPubkey ∧
    builder.balance.toNat ≤ current.balance.toNat

private theorem builderIdentityKept_of_builders {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {builder : Builder}
    {state after : BeaconState preset fork} (kept : BuilderIdentityKept gloas index builder state)
    (same : after.builders = state.builders) :
    BuilderIdentityKept gloas index builder after := by
  obtain ⟨current, found, h⟩ := kept
  exact ⟨current, by unfold getBuilder; rw [same]; exact found, h⟩

private theorem builderIdentityKept_putBuilder_ne {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {builder written : Builder}
    {state : BeaconState preset fork} {pos : Nat}
    {inside : pos < (state.builders gloas).data.size}
    (kept : BuilderIdentityKept gloas index builder state) (ne : pos ≠ index.toNat) :
    BuilderIdentityKept gloas index builder (state.putBuilder gloas pos inside written) := by
  obtain ⟨current, found, h⟩ := kept
  refine ⟨current, ?_, h⟩
  have read := getBuilder_eq_ok_iff.mp found
  refine getBuilder_eq_ok_iff.mpr ?_
  simp only [BeaconState.putBuilder, Array.getElem?_set, ne, ↓reduceIte]
  exact read

private theorem builderIdentityKept_push {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex} {builder appended : Builder}
    {state : BeaconState preset fork} (kept : BuilderIdentityKept gloas index builder state) :
    BuilderIdentityKept gloas index builder
      { state with builders := fun _ => ⟨(state.builders gloas).data.push appended⟩ } := by
  obtain ⟨current, found, h⟩ := kept
  refine ⟨current, ?_, h⟩
  have read := getBuilder_eq_ok_iff.mp found
  have lt := (Array.getElem?_eq_some_iff.mp read).1
  refine getBuilder_eq_ok_iff.mpr ?_
  simp only [Array.getElem?_push, Nat.ne_of_lt lt, ↓reduceIte]
  exact read

private theorem getIndexForNewBuilder_ne_active {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {index : BuilderIndex} {builder : Builder}
    (found : getBuilder state gloas index = .ok builder)
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH) :
    getIndexForNewBuilder state gloas ≠ index.toNat := by
  intro same
  have read := getBuilder_eq_ok_iff.mp found
  have inside : getIndexForNewBuilder state gloas < (state.builders gloas).data.size := by
    rw [same]
    exact (Array.getElem?_eq_some_iff.mp read).1
  have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt inside
  simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at reusable
  have atPos : (state.builders gloas).data[getIndexForNewBuilder state gloas] = builder := by
    have eq := Array.getElem?_eq_getElem inside
    have eq' : (state.builders gloas).data[getIndexForNewBuilder state gloas]? = some builder := by
      simpa [same] using read
    rw [eq', Option.some.injEq] at eq
    exact eq.symm
  rw [atPos, far] at reusable
  exact early (Uint64.eq_of_le_max reusable.1)

/-- A builder deposit request keeps an active builder's identity and never lowers its balance. -/
private theorem builderIdentityKept_processBuilderDepositRequest {preset : Preset} {fork : Fork}
    -- The builder deposit step preserves an active builder.
    {config : Config} {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {index : BuilderIndex} {builder : Builder}
    {request : BuilderDepositRequest}
    -- Hypothesis for this step.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    -- Hypothesis for this step.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (kept : BuilderIdentityKept gloas index builder state)
    -- Hypothesis for this step.
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    -- Property preserved by this step.
    BuilderIdentityKept gloas index builder after := by
  rw [processBuilderDepositRequest_spec] at computed
  dsimp only at computed
  by_cases cred : isBuilderWithdrawalCredential request.withdrawalCredentials = false
  · rw [ite_eq_left cred, Except.ok.injEq] at computed
    exact computed ▸ kept
  rw [ite_eq_right cred] at computed
  cases hfind : findBuilderByPubkey state gloas (depositRegistryKey fork request.pubkey) with
  | none =>
    rw [hfind] at computed
    dsimp only at computed
    cases hsig : (if .pq ≤ fork then Except.ok true
        else isValidBuilderDepositSignature config checks request) with
    | error e => rw [hsig] at computed; cases computed
    | ok acc =>
      rw [hsig] at computed
      cases acc with
      | false =>
        dsimp only at computed
        rw [Except.ok.injEq] at computed
        exact computed ▸ kept
      | true =>
        dsimp only at computed
        by_cases hsmall : getIndexForNewBuilder state gloas < 2 ^ 64
        · rw [ite_eq_left hsmall] at computed
          by_cases hleg : (.pq ≤ fork ∧ isLegacyPubkey request.pubkey.bytes = true) ∧
              ¬ (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
                2 ^ 64
          · rw [ite_eq_left hleg] at computed; cases computed
          rw [ite_eq_right hleg] at computed
          by_cases hins : getIndexForNewBuilder state gloas < (state.builders gloas).data.size
          · rw [dite_eq_left hins, Except.ok.injEq] at computed
            have kept' := kept
            obtain ⟨current, found, -, -, -, curFar, -, -⟩ := kept'
            have ne := getIndexForNewBuilder_ne_active found (curFar.trans far) early
            exact computed ▸ builderIdentityKept_putBuilder_ne kept ne
          · rw [dite_eq_right hins, Except.ok.injEq] at computed
            exact computed ▸ builderIdentityKept_push kept
        · rw [ite_eq_right hsmall] at computed; cases computed
  | some pos =>
    rw [hfind] at computed
    dsimp only at computed
    by_cases hsmall : pos.val < 2 ^ 64
    · rw [ite_eq_left hsmall] at computed
      by_cases hres : (((state.builders gloas).data[pos]).withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∧
            ((state.builders gloas).data[pos]).balance = 0) ∧
          ¬ (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
      · rw [ite_eq_left hres] at computed; cases computed
      rw [ite_eq_right hres] at computed
      by_cases hbal : ((state.builders gloas).data[pos]).balance.toNat + request.amount.toNat <
          2 ^ 64
      · rw [ite_eq_left hbal, Except.ok.injEq] at computed
        subst computed
        by_cases same : pos.val = index.toNat
        · have kept' := kept
          obtain ⟨current, found, hpk, hver, hdep, hfar, hxmss, hle⟩ := kept'
          have read := getBuilder_eq_ok_iff.mp found
          have curEq : (state.builders gloas).data[pos] = current := by
            have eq := Array.getElem?_eq_getElem pos.isLt
            have eq' : (state.builders gloas).data[pos.val]? = some current := by
              simpa [same] using read
            rw [eq', Option.some.injEq] at eq
            exact eq.symm
          have noReset : ¬ (current.withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∧ current.balance = 0) :=
            fun h => h.1 (hfar.trans far)
          refine ⟨{ current with
              withdrawableEpoch := current.withdrawableEpoch
              balance := current.balance + request.amount }, ?_, hpk, hver, hdep, hfar, hxmss, ?_⟩
          · refine getBuilder_eq_ok_iff.mpr ?_
            simp only [BeaconState.putBuilder, Array.getElem?_set, same, ↓reduceIte, curEq,
              noReset]
          · have sumLt : current.balance.toNat + request.amount.toNat < 2 ^ 64 := curEq ▸ hbal
            rw [Uint64.toNat_add_of_lt sumLt]
            omega
        · exact builderIdentityKept_putBuilder_ne kept same
      · rw [ite_eq_right hbal] at computed; cases computed
    · rw [ite_eq_right hsmall] at computed; cases computed

/-- A builder exit request for a different registry key preserves `BuilderIdentityKept`. -/
private theorem builderIdentityKept_processBuilderExitRequest {preset : Preset} {fork : Fork}
    -- An exit for another key preserves this builder.
    {config : Config} {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {index : BuilderIndex} {builder : Builder}
    {request : BuilderExitRequest}
    -- Hypothesis for this step.
    (other : builderExitRegistryKey fork request.pubkey ≠ builder.pubkey)
    (kept : BuilderIdentityKept gloas index builder state)
    -- Hypothesis for this step.
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    -- Property preserved by this step.
    BuilderIdentityKept gloas index builder after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨pos, hfind, -, -, -, exited⟩
  · exact kept
  have kept' := kept
  obtain ⟨current, found, hpk, -⟩ := kept'
  have posKey : ((state.builders gloas).data[pos]).pubkey =
      builderExitRegistryKey fork request.pubkey := by
    unfold findBuilderByPubkey at hfind
    have hp := (Array.findFinIdx?_eq_some_iff.mp hfind).1
    exact beq_iff_eq.mp hp
  have ne : pos.val ≠ index.toNat := by
    intro eq
    have read := getBuilder_eq_ok_iff.mp found
    have atPos := Array.getElem?_eq_getElem pos.isLt
    have eq' : (state.builders gloas).data[pos.val]? = some current := by
      simpa [eq] using read
    rw [eq', Option.some.injEq] at atPos
    have pkEq : ((state.builders gloas).data[pos]).pubkey = builder.pubkey := by
      rw [Fin.getElem_fin, ← atPos]
      exact hpk
    exact other (posKey.symm.trans pkEq)
  simp only [initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨_, _, _, _, set⟩ := exited
  obtain ⟨inside, rfl⟩ := setBuilder_ok set
  have posNat : pos.val.toUInt64.toNat = pos.val := by
    have bound : pos.val < 2 ^ 64 := by
      unfold processBuilderExitRequest at computed
      simp only [hfind, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
      obtain ⟨_, ofOk, -⟩ := computed
      exact (Uint64.ofNatChecked_ok_iff.mp ofOk).1
    exact Uint64.toNat_toUInt64 bound
  exact builderIdentityKept_putBuilder_ne kept (by rw [posNat]; exact ne)

/-- Settling the parent payment adds at most the late-bid value to pending builder debt. -/
private theorem pendingBuilderTotal_settleParentPayment_le {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {state after : BeaconState preset fork}
    (computed : settleParentPayment state gloas = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  unfold settleParentPayment at computed
  cases hpos : parentPaymentPosition state with
  | some pos =>
    rw [hpos] at computed
    have settled := liftAccessor_ok.mp computed
    rw [pendingBuilderTotal_settleBuilderPayment settled]
    exact Nat.le_add_right _ _
  | none =>
    rw [hpos] at computed
    dsimp only at computed
    by_cases hval : 0 < (state.latestExecutionPayloadBid gloas).value
    · rw [ite_eq_left hval, Except.ok.injEq] at computed
      subst computed
      have hopen : latePaymentOpen state gloas = true := by
        simp [latePaymentOpen, hpos]
      unfold pendingBuilderTotal lateBidValue
      dsimp only
      rw [Array.toList_push, owedBy_append]
      have singleOwed : owedBy index [BuilderPendingWithdrawal.mk
          (state.latestExecutionPayloadBid gloas).feeRecipient
          (state.latestExecutionPayloadBid gloas).value
          (state.latestExecutionPayloadBid gloas).builderIndex] =
          if (state.latestExecutionPayloadBid gloas).builderIndex = index then
            (state.latestExecutionPayloadBid gloas).value.toNat
          else 0 := by
        simp [owedBy]
      rw [singleOwed, hopen]
      by_cases same : (state.latestExecutionPayloadBid gloas).builderIndex = index
      · simp only [same, and_self, ↓reduceIte]; omega
      · simp only [same, false_and, ↓reduceIte]; omega
    · rw [ite_eq_right hval, Except.ok.injEq] at computed
      subst computed
      exact Nat.le_add_right _ _

/-- An active external builder survives parent payload processing when no exit names it. -/
private theorem externalBuilder_processParentExecutionPayload {preset : Preset} {fork : Fork}
    -- Parent payload processing preserves this builder.
    {config : Config} {checks : SignatureChecks} (gloas : .glamsterdam ≤ fork)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {state parented : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {index : BuilderIndex} {builder : Builder}
    -- Hypothesis for this step.
    (registered : getBuilder state gloas index = .ok builder)
    -- Hypothesis for this step.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    -- Hypothesis for this step.
    (noExit : ∀ req ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data,
      builderExitRegistryKey fork req.pubkey ≠ builder.pubkey)
    -- The parent execution payload passes.
    (paid : processParentExecutionPayload config checks state gloas body = .ok parented) :
    -- Property preserved by this step.
    BuilderIdentityKept gloas index builder parented ∧
      -- Property preserved by this step.
      pendingBuilderTotal parented gloas index ≤
        pendingBuilderTotal state gloas index + lateBidValue state gloas index ∧
      -- Property preserved by this step.
      parented.finalizedCheckpoint = state.finalizedCheckpoint ∧
      -- Property preserved by this step.
      parented.validators.data.size = state.validators.data.size := by
  have initKept : BuilderIdentityKept gloas index builder state :=
    ⟨builder, registered, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  have frameP := frame_processParentExecutionPayload paid
  rcases processParentExecutionPayload_ok paid with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, withdrawn, consolidated, bDeposited, bExited, _, _, voluntary, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -,
      voluntaryOk, -, rfl⟩
  · exact ⟨initKept, Nat.le_add_right _ _, rfl, rfl⟩
  have settledBuilders := settleParentPayment_builders settledOk
  have settledSlot := (payloadInputs_settleParentPayment settledOk).slot
  have settledTotal := pendingBuilderTotal_settleParentPayment_le settledOk index
  have valFrame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have keptCons : BuilderIdentityKept gloas index builder consolidated :=
    builderIdentityKept_of_builders (builderIdentityKept_of_builders initKept settledBuilders)
      valFrame.builders
  have slotCons : consolidated.slot = state.slot := valFrame.slot.trans settledSlot
  have keptDep : BuilderIdentityKept gloas index builder bDeposited ∧
      bDeposited.slot = state.slot :=
    foldlM_ok_invariant
      (fun s => BuilderIdentityKept gloas index builder s ∧ s.slot = state.slot)
      (fun s _ _ ⟨hK, hS⟩ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        have early : getCurrentEpoch s ≠ FAR_FUTURE_EPOCH :=
          getCurrentEpoch_ne_farFuture twoSlots s
        exact ⟨builderIdentityKept_processBuilderDepositRequest far early hK ok, hS⟩)
      ⟨keptCons, slotCons⟩ buildersOk
  have exitsNoSelf : ∀ req ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data.toList,
      builderExitRegistryKey fork req.pubkey ≠ builder.pubkey :=
    fun req mem => noExit req (Array.mem_toList_iff.mp mem)
  have keptExit : BuilderIdentityKept gloas index builder bExited := by
    have aux : ∀ (reqs : List BuilderExitRequest) (s t : BeaconState preset fork),
        (∀ req ∈ reqs, builderExitRegistryKey fork req.pubkey ≠ builder.pubkey) →
        BuilderIdentityKept gloas index builder s →
        reqs.foldlM (processBuilderExitRequest config · gloas ·) s = .ok t →
        BuilderIdentityKept gloas index builder t := by
      intro reqs
      induction reqs with
      | nil =>
        intro s t _ hK ok
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
        exact ok ▸ hK
      | cons req rest ih =>
        intro s t hAll hK ok
        rw [List.foldlM_cons, bind_ok_iff] at ok
        obtain ⟨mid, stepOk, restOk⟩ := ok
        exact ih mid t (fun r hr => hAll r (List.mem_cons_of_mem _ hr))
          (builderIdentityKept_processBuilderExitRequest (hAll req List.mem_cons_self) hK stepOk)
          restOk
    exact aux _ bDeposited bExited exitsNoSelf keptDep.1 exitsOk
  have volFrame := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest voluntaryOk
  have payFields := builderRequests_paymentFields buildersOk exitsOk
  have totalFinal : pendingBuilderTotal voluntary gloas index =
      pendingBuilderTotal settled gloas index := by
    unfold pendingBuilderTotal
    rw [volFrame.withdrawals, volFrame.payments, payFields.2.2.1, payFields.2.1,
      valFrame.withdrawals, valFrame.payments]
  -- None of the parent execution steps add or remove validators.
  have initExitSize : ∀ {s t : BeaconState preset fork} {idx : ValidatorIndex},
      initiateValidatorExit config s idx = .ok t →
      t.validators.data.size = s.validators.data.size := by
    intro s t idx exited
    obtain ⟨_, _, ⟨-, hEq⟩ | ⟨-, _, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok exited
    · rw [hEq]
    · obtain ⟨_, hSet⟩ := setValidator_ok set
      rw [hSet, BeaconState.putValidator, RootedForkList.data_set, Array.size_set]
      exact congrArg (·.data.size) (exitQueue_validators_removed queue).1
  have valSize : voluntary.validators.data.size = state.validators.data.size := by
    have s1 : settled.validators.data.size = state.validators.data.size := by
      unfold settleParentPayment at settledOk
      cases hpos : parentPaymentPosition state with
      | some pos =>
        rw [hpos] at settledOk
        have h := liftAccessor_ok.mp settledOk
        unfold settleBuilderPayment at h
        cases hlt : decide (pos.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat) with
        | false =>
          have hlt' : ¬ pos.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat := of_decide_eq_false hlt
          rw [dite_eq_right hlt'] at h; cases h
        | true =>
          have hlt' : pos.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat := of_decide_eq_true hlt
          rw [dite_eq_left hlt'] at h
          rw [← Except.ok.inj h]
      | none =>
        rw [hpos] at settledOk
        dsimp only at settledOk
        by_cases hval : 0 < (state.latestExecutionPayloadBid gloas).value
        · rw [ite_eq_left hval, Except.ok.injEq] at settledOk; rw [← settledOk]
        · rw [ite_eq_right hval, Except.ok.injEq] at settledOk; rw [← settledOk]
    have s2 : deposited.validators.data.size = settled.validators.data.size :=
      foldlM_ok_invariant (fun s => s.validators.data.size = settled.validators.data.size)
        (fun _ _ _ h ok => by
          obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
          exact h) rfl depositsOk
    have s3 : withdrawn.validators.data.size = deposited.validators.data.size :=
      foldlM_ok_invariant (fun s => s.validators.data.size = deposited.validators.data.size)
        (fun s _ _ h ok => by
          rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, val, _, _, req⟩
          · exact h
          · exact (initExitSize exited).trans h
          · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure,
              Except.pure] at req
            obtain ⟨bal, _, kept, _, req⟩ := req
            by_cases hok :
                (hasCompoundingWithdrawalCredential val &&
                  decide (preset.MIN_ACTIVATION_BALANCE ≤ val.effectiveBalance) &&
                  decide (kept < bal)) = true
            · rw [ite_eq_left hok] at req
              simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at req
              obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := req
              obtain ⟨-, vals, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
              simpa [vals] using h
            · rw [ite_eq_right hok, Except.ok.injEq] at req
              exact req ▸ h) rfl withdrawalsOk
    have s4 : consolidated.validators.data.size = withdrawn.validators.data.size :=
      foldlM_ok_invariant (fun s => s.validators.data.size = withdrawn.validators.data.size)
        (fun s _ _ h ok => by
          rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, sw⟩ | ⟨_, _, _, _, _, q⟩
          · exact h
          · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps sw
            obtain ⟨_, w⟩ := queueExcessActiveBalance_writes run.queuedOk
            obtain ⟨_, hSw⟩ := setValidator_ok run.switchedOk
            rw [SwitchToCompoundingValidatorRun.result, w, hSw]
            simpa [BeaconState.putValidator, RootedForkList.data_set] using h
          · obtain ⟨run, rfl⟩ := queueConsolidation_steps q
            obtain ⟨_, hWr⟩ := setValidator_ok run.writtenOk
            show run.written.validators.data.size = withdrawn.validators.data.size
            rw [hWr]
            simpa [BeaconState.putValidator, RootedForkList.data_set] using h) rfl consolidationsOk
    have s5 : bDeposited.validators.data.size = consolidated.validators.data.size :=
      foldlM_ok_invariant (fun s => s.validators.data.size = consolidated.validators.data.size)
        (fun _ _ _ h ok => by obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; exact h)
        rfl buildersOk
    have s6 : bExited.validators.data.size = bDeposited.validators.data.size :=
      foldlM_ok_invariant (fun s => s.validators.data.size = bDeposited.validators.data.size)
        (fun _ _ _ h ok => by obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; exact h)
        rfl exitsOk
    have s7 : voluntary.validators.data.size = bExited.validators.data.size := by
      have step := processParentVoluntaryExits_rel
        (fun a b => b.validators.data.size = a.validators.data.size)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun ok => by
          rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
          · rfl
          · exact initExitSize exited)
        voluntaryOk
      exact step
    exact s7.trans (s6.trans (s5.trans (s4.trans (s3.trans (s2.trans s1)))))
  refine ⟨?_, ?_, frameP.finalized, valSize⟩
  · have keptVol := builderIdentityKept_of_builders keptExit volFrame.builders
    exact builderIdentityKept_of_builders keptVol rfl
  · show pendingBuilderTotal voluntary gloas index ≤ _
    rw [totalFinal]
    exact settledTotal

private def BuilderNonBalanceKept {preset : Preset} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop :=
  (after.builders gloas).data.size = (state.builders gloas).data.size ∧
  ∀ i : Nat,
    ((after.builders gloas).data[i]?).map (fun b =>
      (b.pubkey, b.version, b.depositEpoch, b.withdrawableEpoch, b.xmssPubkey)) =
    ((state.builders gloas).data[i]?).map (fun b =>
      (b.pubkey, b.version, b.depositEpoch, b.withdrawableEpoch, b.xmssPubkey))

private theorem builderNonBalanceKept_trans {preset : Preset} {fork : Fork}
    {gloas : .glamsterdam ≤ fork} {a b c : BeaconState preset fork}
    (one : BuilderNonBalanceKept gloas a b) (two : BuilderNonBalanceKept gloas b c) :
    BuilderNonBalanceKept gloas a c :=
  ⟨two.1.trans one.1, fun i => (two.2 i).trans (one.2 i)⟩

private theorem builderNonBalanceKept_applyWithdrawal {preset : Preset} {fork : Fork}
    (gloas : .glamsterdam ≤ fork) {state after : BeaconState preset fork}
    {withdrawal : Withdrawal} (computed : applyWithdrawal state withdrawal = .ok after) :
    BuilderNonBalanceKept gloas state after := by
  obtain ⟨run, ⟨named, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · have read := getBuilder_eq_ok_iff.mp (run.builderOk named)
    refine ⟨by simp [BeaconState.putBuilder], fun i => ?_⟩
    by_cases same : i = (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat
    · subst same
      simp [BeaconState.putBuilder, read]
    · simp [BeaconState.putBuilder, Ne.symm same]
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    exact ⟨rfl, fun _ => rfl⟩

private theorem builderNonBalanceKept_applyExpectedWithdrawals {preset : Preset} {fork : Fork}
    (gloas : .glamsterdam ≤ fork) {capella : .shapella ≤ fork}
    {state after : BeaconState preset fork} {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    BuilderNonBalanceKept gloas state after := by
  obtain ⟨applied, appliedOk, -, builders⟩ := applyExpectedWithdrawals_balances computed
  unfold applyWithdrawals at appliedOk
  rw [← Array.foldlM_toList] at appliedOk
  exact builderNonBalanceKept_trans
    (foldlM_ok_rel (BuilderNonBalanceKept gloas) (fun _ => ⟨rfl, fun _ => rfl⟩)
      builderNonBalanceKept_trans (fun _ _ _ ok => builderNonBalanceKept_applyWithdrawal gloas ok)
      appliedOk)
    ⟨by rw [builders], fun _ => by rw [builders]⟩

private def paidUnderIndex (named : ValidatorIndex) (queue : List BuilderPendingWithdrawal) : Nat :=
  (queue.map fun pending => if convertBuilderIndexToValidatorIndex pending.builderIndex = named
    then pending.amount.toNat else 0).sum

private theorem paidUnderIndex_eq_owedBy {index : BuilderIndex} :
    ∀ {queue : List BuilderPendingWithdrawal}, (∀ pending ∈ queue,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0) →
    paidUnderIndex (convertBuilderIndexToValidatorIndex index) queue = owedBy index queue
  | [], _ => rfl
  | pending :: rest, hAlias => by
    have ih := paidUnderIndex_eq_owedBy (queue := rest) fun other member =>
      hAlias other (List.mem_cons_of_mem _ member)
    simp only [paidUnderIndex, owedBy, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases same : pending.builderIndex = index
    · simp [same]
    · by_cases named : convertBuilderIndexToValidatorIndex pending.builderIndex =
          convertBuilderIndexToValidatorIndex index
      · rcases hAlias pending List.mem_cons_self named with equal | zero
        · exact absurd equal same
        · simp [zero]
      · simp [same, named]

private theorem builderWithdrawals_loop_paid {prior : Array Withdrawal} {limit : UInt64} :
    -- The withdrawal loop accounts for all queued builder payments.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat) {result : WithdrawalsPart},
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    ∃ read ≤ queue.length,
      result.processedCount = processed + read ∧
      ∀ named, withdrawnFrom result.withdrawals named = withdrawnFrom withdrawals named +
        paidUnderIndex named (queue.take read)
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, Nat.le_refl _, rfl, fun _ => by simp [paidUnderIndex]⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    by_cases full : limit.toNat ≤ prior.size + withdrawals.size
    · rw [ite_eq_left full] at computed
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, Nat.zero_le _, rfl, fun _ => by simp [paidUnderIndex]⟩
    · rw [ite_eq_right full] at computed
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨read, le, count, paid⟩ := builderWithdrawals_loop_paid rest _ _ _ loopOk
      refine ⟨read + 1, by simpa using le, by omega, fun named => ?_⟩
      rw [paid, withdrawnFrom_push]
      simp only [paidUnderIndex, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

private theorem validatorsSweep_loop_registry {preset : Preset} {fork : Fork}
    -- The validator sweep does not modify the builder registry.
    {state : BeaconState preset fork} {prior : Array Withdrawal}
    {epoch : Epoch} {count limit : Nat} :
    -- Property preserved by this step.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat) {result : WithdrawalsPart},
    (∀ withdrawal ∈ withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size) →
    getValidatorsSweepWithdrawals.loop state prior epoch count limit visits withdrawals next index
      processed = .ok result →
    ∀ withdrawal ∈ result.withdrawals.toList,
      withdrawal.validatorIndex.toNat < state.validators.data.size
  | 0, _, _, _, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact inside
  | visits + 1, withdrawals, next, index, _, _, inside, computed => by
    simp only [getValidatorsSweepWithdrawals.loop] at computed
    by_cases full : limit ≤ prior.size + withdrawals.size
    · rw [ite_eq_left full] at computed
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact inside
    · rw [ite_eq_right full] at computed
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨validator, validatorOk, balance, -, computed⟩ := computed
      have member : index.toNat < state.validators.data.size :=
        (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
      have append : ∀ {appended : Array Withdrawal} {following : WithdrawalIndex}
          {address : ExecutionAddress} {amount : Gwei},
          appendWithdrawal withdrawals next index address amount = .ok (appended, following) →
          ∀ withdrawal ∈ appended.toList,
            withdrawal.validatorIndex.toNat < state.validators.data.size := by
        intro appended following address amount appendedOk withdrawal listed
        simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at appendedOk
        obtain ⟨_, _, rfl, rfl⟩ := appendedOk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at listed
        rcases listed with listed | rfl
        · exact inside _ listed
        · exact member
      by_cases fully : isFullyWithdrawableValidator fork validator balance epoch = true
      · rw [ite_eq_left fully] at computed
        simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact validatorsSweep_loop_registry visits _ _ _ _ (append appendedOk) rest
      · rw [ite_eq_right fully] at computed
        by_cases partially : isPartiallyWithdrawableValidator preset fork validator balance = true
        · rw [ite_eq_left partially] at computed
          simp only [bind_ok_iff, liftAccessor_ok] at computed
          obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
          exact validatorsSweep_loop_registry visits _ _ _ _ (append appendedOk) rest
        · rw [ite_eq_right partially] at computed
          simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at computed
          obtain ⟨_, _, rest⟩ := computed
          exact validatorsSweep_loop_registry visits _ _ _ _ inside rest

/-- An active builder is never swept, so its expected withdrawals match its queued ones. -/
private theorem withdrawnFrom_activeBuilder_eq_owedBy {preset : Preset} {fork : Fork}
    -- An active builder is paid only from its queued withdrawals.
    (gloas : .glamsterdam ≤ fork) {capella : .shapella ≤ fork}
    {state : BeaconState preset fork} {expected : ExpectedWithdrawals}
    (holds : BuilderDebtSettled state gloas)
    -- The validator registry size fits within the limit.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry size fits within the limit.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Hypothesis for this step.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    -- Hypothesis for this step.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    {index : BuilderIndex} {builder : Builder}
    -- Hypothesis for this step.
    (found : getBuilder state gloas index = .ok builder)
    -- Hypothesis for this step.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- Property preserved by this step.
    withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
      owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have member : index.toNat < (state.builders gloas).data.size :=
    (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1
  have small : index.toNat < 2 ^ 40 := by omega
  obtain ⟨builders, partials, swept, sweep, _, _, _, _, _, _, _, _,
    whole, counted, buildersOk, -, partialsOk, -, sweptOk, -, sweepOk⟩ :=
    getExpectedWithdrawals_parts expectedOk
  replace buildersOk := buildersOk gloas
  replace partialsOk := partialsOk electra
  replace sweptOk := sweptOk gloas
  have buildersPaid : withdrawnFrom builders (convertBuilderIndexToValidatorIndex index) =
      owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat) := by
    unfold getBuilderWithdrawals at buildersOk
    simp only [bind_ok_iff, ensure_ok_iff] at buildersOk
    obtain ⟨_, _, _, _, loopOk⟩ := buildersOk
    obtain ⟨read, -, count, paid⟩ := builderWithdrawals_loop_paid _ _ _ _ loopOk
    simp only at count paid
    subst count
    rw [counted]
    have empty : withdrawnFrom #[] (convertBuilderIndexToValidatorIndex index) = 0 := rfl
    rw [paid, empty, Nat.zero_add]
    simp only [Nat.zero_add]
    refine paidUnderIndex_eq_owedBy fun pending listed same => ?_
    by_cases inside : pending.builderIndex.toNat < 2 ^ 40
    · exact .inl ((convertBuilderIndexToValidatorIndex_inj inside small).mp same)
    · right
      have none : builderBalance state gloas pending.builderIndex = 0 :=
        Nat.eq_zero_of_not_pos fun positive => by
          have := builderIndex_lt_of_balance_pos positive
          omega
      have covered := holds.covered pending.builderIndex
      have := amount_le_owedBy (List.mem_of_mem_take listed)
      unfold pendingBuilderTotal at covered
      exact UInt64.toNat_inj.mp (by simp; omega)
  have partialsZero : withdrawnFrom partials (convertBuilderIndexToValidatorIndex index) = 0 := by
    refine withdrawnFrom_eq_zero fun withdrawal listed => ?_
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp listed)
    obtain ⟨_, -, _, -, -, same, validatorOk, -⟩ :=
      getPendingPartialWithdrawals_pays partialsOk k inside
    refine ne_convertBuilderIndexToValidatorIndex_of_lt ?_ index
    rw [same]
    have := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
    omega
  have sweptZero : withdrawnFrom swept (convertBuilderIndexToValidatorIndex index) = 0 := by
    refine withdrawnFrom_eq_zero fun withdrawal listed same => ?_
    obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp listed)
    obtain ⟨other, paid, _, named, paidOk, -, ready, -⟩ :=
      getBuildersSweepWithdrawals_pays sweptOk k inside
    have equal : other = index := (convertBuilderIndexToValidatorIndex_inj
      (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp paidOk)).1; omega)
      small).mp (named.symm.trans same)
    subst equal
    rw [found, Except.ok.injEq] at paidOk
    subst paidOk
    rw [far] at ready
    exact early (Uint64.eq_of_le_max ready)
  have sweepZero : withdrawnFrom sweep (convertBuilderIndexToValidatorIndex index) = 0 := by
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    have registry := validatorsSweep_loop_registry _ _ _ _ _
      (fun _ absent => absurd absent (by simp)) loopOk
    exact withdrawnFrom_eq_zero fun withdrawal listed =>
      ne_convertBuilderIndexToValidatorIndex_of_lt (by have := registry withdrawal listed; omega)
        index
  rw [whole, withdrawnFrom_append, withdrawnFrom_append, withdrawnFrom_append,
    buildersPaid, partialsZero, sweptZero, sweepZero]
  omega

/-- From Gloas, an active external builder stays registered and solvent after withdrawals. -/
private theorem externalBuilder_processWithdrawals {preset : Preset} {fork : Fork}
    -- Withdrawals preserve the builder's identity and solvency.
    (gloas : .glamsterdam ≤ fork) {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    {headed withdrawn : BeaconState preset fork} {index : BuilderIndex} {builderH : Builder}
    {bidValue : Gwei}
    (holds : BuilderDebtSettled headed gloas)
    -- The validator registry size fits within the limit.
    (validatorsFit : headed.validators.data.size ≤ 2 ^ 40)
    -- The builder registry size fits within the limit.
    (buildersFit : (headed.builders gloas).data.size ≤ 2 ^ 40)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
    (foundH : getBuilder headed gloas index = .ok builderH)
    -- Hypothesis for this step.
    (activeH : isActiveBuilder headed gloas index = .ok true)
    -- Hypothesis for this step.
    (versionH : builderH.version = PAYLOAD_BUILDER_VERSION)
    -- Hypothesis for this step.
    (solvencyH : preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal headed gloas index +
      bidValue.toNat ≤ builderH.balance.toNat)
    -- Hypothesis for this step.
    (computed : processWithdrawals headed capella payload = .ok withdrawn) :
    -- Property preserved by this step.
    ∃ builderW, getBuilder withdrawn gloas index = .ok builderW ∧
      -- Property preserved by this step.
      isActiveBuilder withdrawn gloas index = .ok true ∧
      -- Property preserved by this step.
      builderW.version = PAYLOAD_BUILDER_VERSION ∧
      -- Property preserved by this step.
      builderW.xmssPubkey = builderH.xmssPubkey ∧
      -- Property preserved by this step.
      canBuilderCoverBid withdrawn gloas index bidValue = .ok true := by
  have activeParts : builderH.depositEpoch < headed.finalizedCheckpoint.epoch ∧
      builderH.withdrawableEpoch = FAR_FUTURE_EPOCH := by
    simp only [isActiveBuilder, foundH, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at activeH
    exact activeH
  have member : index.toNat < (headed.builders gloas).data.size :=
    (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp foundH)).1
  cases full : isParentBlockFull headed gloas with
  | false =>
    rw [processWithdrawals_of_parentEmpty payload gloas full, Except.ok.injEq] at computed
    subst computed
    refine ⟨builderH, foundH, activeH, versionH, rfl, ?_⟩
    have balLt := builderH.balance.toNat_lt
    have pendingLt : pendingBuilderTotal headed gloas index < 2 ^ 64 := by omega
    obtain ⟨pending, pendingNat⟩ := Uint64.exists_toNat_eq pendingLt
    exact canBuilderCoverBid_eq_ok_true_iff.mpr ⟨builderH, pending, foundH,
      getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨pendingLt, pendingNat⟩, by omega⟩
  | true =>
    obtain ⟨expected, expectedOk, appliedOk, -⟩ := processWithdrawals_recorded gloas full computed
    have nonBal := builderNonBalanceKept_applyExpectedWithdrawals gloas appliedOk
    have memberW : index.toNat < (withdrawn.builders gloas).data.size := by
      rw [nonBal.1]; exact member
    obtain ⟨builderW, foundW⟩ : ∃ builderW, getBuilder withdrawn gloas index = .ok builderW :=
      ⟨(withdrawn.builders gloas).data[index.toNat]'memberW,
        getBuilder_eq_ok_iff.mpr (Array.getElem?_eq_getElem memberW)⟩
    have fieldEq := nonBal.2 index.toNat
    rw [getBuilder_eq_ok_iff.mp foundW, getBuilder_eq_ok_iff.mp foundH, Option.map_some,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
      Prod.mk.injEq] at fieldEq
    obtain ⟨-, hver, hdep, hfar, hxmss⟩ := fieldEq
    have finW := finalizedCheckpoint_processWithdrawals computed
    have activeW : isActiveBuilder withdrawn gloas index = .ok true := by
      simp only [isActiveBuilder, foundW, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdep, hfar, finW]
      exact activeParts
    have early := getCurrentEpoch_ne_farFuture twoSlots headed
    have paidEq := withdrawnFrom_activeBuilder_eq_owedBy gloas holds validatorsFit buildersFit
      early expectedOk foundH activeParts.2
    have balEq := holds.processWithdrawals_builderBalance validatorsFit buildersFit full expectedOk
      computed member
    have balW : builderBalance withdrawn gloas index = builderW.balance.toNat := by
      simp [builderBalance, getBuilder_eq_ok_iff.mp foundW]
    have balH : builderBalance headed gloas index = builderH.balance.toNat := by
      simp [builderBalance, getBuilder_eq_ok_iff.mp foundH]
    rw [balW, balH, paidEq] at balEq
    have paymentsW := processWithdrawals_payments gloas computed
    have queueW := (applyExpectedWithdrawals_builderQueues gloas appliedOk).2
    have totalEq : pendingBuilderTotal withdrawn gloas index +
        owedBy index ((headed.builderPendingWithdrawals gloas).data.toList.take
          expected.processedBuilderWithdrawalsCount.toNat) =
        pendingBuilderTotal headed gloas index := by
      have parts := owedBy_append (index := index)
        ((headed.builderPendingWithdrawals gloas).data.toList.take
          expected.processedBuilderWithdrawalsCount.toNat)
        ((headed.builderPendingWithdrawals gloas).data.toList.drop
          expected.processedBuilderWithdrawalsCount.toNat)
      rw [List.take_append_drop] at parts
      unfold pendingBuilderTotal
      rw [paymentsW, queueW]
      omega
    have solvencyW : preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal withdrawn gloas index +
        bidValue.toNat ≤ builderW.balance.toNat := by omega
    have balLt := builderW.balance.toNat_lt
    have pendingLt : pendingBuilderTotal withdrawn gloas index < 2 ^ 64 := by omega
    obtain ⟨pending, pendingNat⟩ := Uint64.exists_toNat_eq pendingLt
    refine ⟨builderW, foundW, activeW, hver.trans versionH, hxmss,
      canBuilderCoverBid_eq_ok_true_iff.mpr ⟨builderW, pending, foundW,
        getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨pendingLt, pendingNat⟩, by omega⟩⟩

/-! ## Part 2: External-builder bid step and PQ `stateBeforeOperations` -/

/-- From PQ, a signed external bid passes, updates the latest bid, and records its payment. -/
private theorem processExecutionPayloadBid_external_pq {preset : Preset} {fork : Fork}
    -- The external bid is valid and signed with leanXMSS.
    {config : Config} {checks : SignatureChecks} {builderProver : XMSSProver}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    {signerFork : Fork} {signer : BeaconState preset signerFork}
    {state : BeaconState preset fork} {signed : SignedExecutionPayloadBid preset fork}
    {builderKey : Bytes32} {builderLeaf : UInt64} {builder : Builder} {proposer : ValidatorIndex}
    -- The bid is external, not self-built.
    (notSelf : signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    -- Hypothesis for this step.
    (nonzeroSlots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- Hypothesis for this step.
    (proposerOk : getBeaconProposerIndex state = .ok proposer)
    -- Hypothesis for this step.
    (registered : getBuilder state gloas signed.message.builderIndex = .ok builder)
    -- Hypothesis for this step.
    (active : isActiveBuilder state gloas signed.message.builderIndex = .ok true)
    -- Hypothesis for this step.
    (version : builder.version = PAYLOAD_BUILDER_VERSION)
    -- Hypothesis for this step.
    (covered :
      canBuilderCoverBid state gloas signed.message.builderIndex signed.message.value = .ok true)
    -- Hypothesis for this step.
    (keyPair : ∀ root,
      checks.xmss.verify builder.xmssPubkey root (builderProver.sign builderKey builderLeaf root) =
        true)
    -- Hypothesis for this step.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The fork version matches the epoch schedule.
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    -- Hypothesis for this step.
    (signedBy : getExecutionPayloadBidXmssSignature config signer builderProver signed.message
      builderKey builderLeaf = .ok (signed.xmssSignature pq))
    -- Hypothesis for this step.
    (blobs : signed.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The block is at the state slot.
    (slotEq : signed.message.slot = state.slot)
    -- Hypothesis for this step.
    (afterGenesis : GENESIS_SLOT < state.slot)
    -- Hypothesis for this step.
    (parentHash : signed.message.parentBlockHash = state.latestBlockHash gloas)
    -- Hypothesis for this step.
    (freshHash : signed.message.blockHash ≠ signed.message.parentBlockHash)
    -- Hypothesis for this step.
    (parentRoot : getBlockRootAtSlot state (state.slot - 1) = .ok signed.message.parentBlockRoot)
    -- Hypothesis for this step.
    (randao : getRandaoMix state (getCurrentEpoch state) = .ok signed.message.prevRandao) :
    -- Property preserved by this step.
    ∃ bidded, processExecutionPayloadBid config checks state gloas signed = .ok bidded ∧
      -- The latest bid becomes the external bid.
      bidded.latestExecutionPayloadBid gloas = signed.message ∧
      -- Property preserved by this step.
      (∀ (pos : Nat) (inside : pos < 2 * preset.SLOTS_PER_EPOCH.toNat),
        (bidded.builderPendingPayments gloas)[pos].weight.toNat ≤
          (state.builderPendingPayments gloas)[pos].weight.toNat) ∧
      -- Property preserved by this step.
      (0 < signed.message.value →
        paymentAt bidded gloas
          (preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
          bidPayment signed.message proposer) := by
  have verified : verifyExecutionPayloadBidSignature config checks state gloas signed = .ok true :=
    verifyExecutionPayloadBidSignature_of_xmssSign gloas pq registered keyPair chain scheduled
      signedBy
  have checked : checkExecutionPayloadBid config checks state gloas signed = .ok () := by
    rw [checkExecutionPayloadBid_ok_iff]
    refine ⟨?_, blobs, slotEq, afterGenesis, parentHash, freshHash, parentRoot, randao⟩
    unfold checkBidBuilder
    simp only [notSelf, ↓reduceIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, exists_const]
    exact ⟨true, active, rfl, builder, registered, version, true, covered, rfl, true, verified,
      rfl⟩
  by_cases paid : 0 < signed.message.value
  · have posOk : ∃ pos : Fin (2 * preset.SLOTS_PER_EPOCH.toNat),
        bidPaymentPosition preset signed.message.slot = .ok pos ∧
        (pos : Nat) = preset.SLOTS_PER_EPOCH.toNat +
          state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
      unfold bidPaymentPosition
      rw [dite_eq_right nonzeroSlots, slotEq]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨pos, positionOk, posVal⟩ := posOk
    have recordOk : recordBidPayment state gloas signed.message = .ok { state with
        builderPendingPayments := fun _ => (state.builderPendingPayments gloas).set
          (pos : Nat) (bidPayment signed.message proposer) pos.isLt } := by
      simp only [recordBidPayment, paid, ↓reduceIte, proposerOk, liftAccessor, Except.mapError,
        positionOk, bind, Except.bind, pure, Except.pure]
    have bidOk : processExecutionPayloadBid config checks state gloas signed = .ok { state with
        builderPendingPayments := fun _ => (state.builderPendingPayments gloas).set
          (pos : Nat) (bidPayment signed.message proposer) pos.isLt,
        latestExecutionPayloadBid := fun _ => signed.message } := by
      unfold processExecutionPayloadBid
      rw [checked, ok_bind, recordOk, ok_bind]
      rfl
    refine ⟨_, bidOk, rfl, fun idx inside => ?_, fun _ => ?_⟩
    · by_cases same : (pos : Nat) = idx
      · subst same
        rw [RootedVector.getElem_set_self, (bidPayment_withdrawal signed.message proposer).2.1]
        exact Nat.zero_le _
      · simp only [RootedVector.getElem_set_ne _ (bidPayment signed.message proposer)
          pos.isLt inside same, Nat.le_refl]
    · unfold paymentAt
      rw [← posVal, RootedVector.elements_set, Vector.getElem?_set_self pos.isLt, Option.getD_some]
  · have recordOk : recordBidPayment state gloas signed.message = .ok state := by
      simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure]
    have bidOk : processExecutionPayloadBid config checks state gloas signed =
        .ok { state with latestExecutionPayloadBid := fun _ => signed.message } := by
      unfold processExecutionPayloadBid
      rw [checked, ok_bind, recordOk, ok_bind]
      rfl
    exact ⟨_, bidOk, rfl, fun _ _ => Nat.le_refl _, fun h => absurd h paid⟩

/-- From PQ, pre-operation steps pass for a block carrying a signed external builder bid. -/
private theorem stateBeforeOperations_externalBid_pq {preset : Preset} {fork : Fork}
    -- The pre-operation steps run with the signed external bid.
    {config : Config} {checks : SignatureChecks} {builderProver : XMSSProver}
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) (gloas : .glamsterdam ≤ fork) (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
    -- The RANDAO ring spans past the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {state parented : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    {proposer : Validator} {signedBid : SignedExecutionPayloadBid preset fork}
    {signerFork : Fork} {signer : BeaconState preset signerFork}
    {builder : Builder} {builderKey : Bytes32} {builderLeaf : UInt64}
    -- The block is at the state slot.
    (slotEq : block.slot = state.slot)
    -- The proposer is chosen for this slot.
    (proposerEq : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- The parent root hashes the latest block header.
    (parentEq : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- The VRF reveal matches the proposer seed and slot.
    (vrfEq : block.body.vrfReveal pq = computeVrfProof vrfSeed state.slot)
    -- The proposer is in the validator registry.
    (proposerFound : getValidator state block.proposerIndex = .ok proposer)
    -- The proposer is not slashed.
    (proposerUnslashed : proposer.slashed = false)
    -- The proposer VRF root commits to the seed.
    (proposerCommitted : proposer.vrfRoot = computeVrfRoot vrfSeed)
    -- The slot fits inside the VRF tree depth.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The block slot is after the latest block header slot.
    (fresh : state.latestBlockHeader.slot < state.slot)
    (sized : Sized block.body)
    -- The body carries the signed external bid.
    (bidEq : block.body.signedExecutionPayloadBid gloas = signedBid)
    -- The bid is external, not self-built.
    (notSelf : signedBid.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD)
    -- The bid is for the current slot.
    (bidSlot : signedBid.message.slot = state.slot)
    -- The bid builds on the latest block or bid hash.
    (bidParentHash : signedBid.message.parentBlockHash = state.latestBlockHash gloas ∨
      signedBid.message.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    -- The bid changes the block hash.
    (bidBlockHash : signedBid.message.blockHash ≠ signedBid.message.parentBlockHash)
    -- The bid parent root matches the previous slot root.
    (bidParentRoot : getBlockRootAtSlot state (state.slot - 1) =
      .ok signedBid.message.parentBlockRoot)
    -- The bid prevRandao matches the epoch RANDAO mix.
    (bidRandao : getRandaoMix state (getCurrentEpoch state) = .ok signedBid.message.prevRandao)
    -- The bid blob commitments fit the epoch limit.
    (bidBlobs : signedBid.message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat)
    -- The builder is in the builder registry.
    (registeredBuilder : getBuilder state gloas signedBid.message.builderIndex = .ok builder)
    -- The builder is active at the current epoch.
    (activeBuilder : isActiveBuilder state gloas signedBid.message.builderIndex = .ok true)
    -- The builder has the payload builder version.
    (builderVersion : builder.version = PAYLOAD_BUILDER_VERSION)
    -- The builder balance covers reserve, debt, and bid.
    (builderSolvency : preset.MIN_DEPOSIT_AMOUNT.toNat +
      pendingBuilderTotal state gloas signedBid.message.builderIndex +
      lateBidValue state gloas signedBid.message.builderIndex +
      signedBid.message.value.toNat ≤ builder.balance.toNat)
    -- No parent builder exit request names this builder.
    (noBuilderExit : ∀ req ∈ ((block.body.parentExecutionRequests gloas).builderExits gloas).data,
      builderExitRegistryKey fork req.pubkey ≠ builder.pubkey)
    -- The verifier accepts the builder leanXMSS key pair.
    (builderKeyPair : ∀ root,
      checks.xmss.verify builder.xmssPubkey root (builderProver.sign builderKey builderLeaf root) =
        true)
    -- The signing state shares the genesis validators root.
    (builderChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The fork version matches the epoch schedule.
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signedBid.message.slot))
    -- The bid carries the builder leanXMSS signature.
    (builderSigned : getExecutionPayloadBidXmssSignature config signer builderProver
      signedBid.message builderKey builderLeaf = .ok (signedBid.xmssSignature pq))
    (debtCovered : BuilderDebtCovered state gloas)
    -- The validator registry size fits within the limit.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry size fits within the limit.
    (buildersFit : (parented.builders gloas).data.size ≤ 2 ^ 40)
    -- The parent execution payload passes.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- Withdrawals pass after the block header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed →
      ∃ withdrawn, processWithdrawals headed capella payload = .ok withdrawn) :
    -- The pre-operation steps pass.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- The proposer index is unchanged.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- Attestation reads are preserved.
      AttestationReadsKept config parented input ∧
      -- Other epoch RANDAO mixes are preserved.
      MixesKeptBut (getCurrentEpoch parented) parented input ∧
      -- The latest bid becomes the external bid.
      input.latestExecutionPayloadBid gloas = signedBid.message ∧
      -- Property preserved by this step.
      input.validators.data.size = state.validators.data.size ∧
      -- Property preserved by this step.
      input.slot = state.slot ∧
      -- Property preserved by this step.
      (0 < signedBid.message.value →
        paymentAt input gloas
          (preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
          bidPayment signedBid.message block.proposerIndex) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have nonzeroMixes : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero; rw [zero] at apart; simp at apart
  have nonzeroSlots : preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro zero; rw [zero] at twoSlots; simp at twoSlots
  have activeParts : builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH := by
    simp only [isActiveBuilder, registeredBuilder, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at activeBuilder
    exact activeBuilder
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have frameP := frame_processParentExecutionPayload paid
  have slotP : parented.slot = state.slot := inputsP.slot
  have headerP : parented.latestBlockHeader = state.latestBlockHeader := inputsP.latestBlockHeader
  have proposerP := getBeaconProposerIndex_processParentExecutionPayload paid
  have hashP : parented.latestBlockHash gloas = signedBid.message.parentBlockHash := by
    rcases processParentExecutionPayload_ok paid with ⟨empty, -, rfl⟩ |
      ⟨full, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
    · rw [bidEq] at empty; exact (bidParentHash.resolve_right empty).symm
    · rw [bidEq] at full; exact full.symm
  obtain ⟨validatorP, foundP, slashedP, rootP, -⟩ :=
    signingRecordsKept_processParentExecutionPayload paid _ proposer
      (getValidator_eq_ok_iff.mp proposerFound)
  have registeredP : getValidator parented block.proposerIndex = .ok validatorP :=
    getValidator_eq_ok_iff.mpr foundP
  obtain ⟨headed, headerOk⟩ := processBlockHeader_pq (slotEq.trans slotP.symm)
    (by rw [proposerP]; exact proposerEq) (by rw [headerP]; exact parentEq) registeredP
    (by rw [slashedP]; exact proposerUnslashed) (by rw [headerP, slotP]; exact fresh) sized
  obtain ⟨withdrawn, withdrawnOk⟩ := withdraws headed headerOk
  obtain ⟨keptP, totalP, finP, sizeP⟩ :=
    externalBuilder_processParentExecutionPayload gloas twoSlots
    registeredBuilder activeParts.2 noBuilderExit paid
  obtain ⟨builderP, foundBP, -, hverP, hdepP, hfarP, hxmssP, hbalP⟩ := keptP
  have settledP := debtCovered.processParentExecutionPayload fresh paid
  obtain ⟨settledH, -⟩ := settledP.processBlockHeader headerOk
  obtain ⟨_, _, headerStateEq⟩ := processBlockHeader_eq headerOk
  have foundBH : getBuilder headed gloas signedBid.message.builderIndex = .ok builderP := by
    rw [headerStateEq]; exact foundBP
  have activeBH : isActiveBuilder headed gloas signedBid.message.builderIndex = .ok true := by
    have finH : headed.finalizedCheckpoint = state.finalizedCheckpoint := by
      rw [headerStateEq]; exact finP
    simp only [isActiveBuilder, foundBH, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdepP, hfarP, finH]
    exact activeParts
  have valFitP : headed.validators.data.size ≤ 2 ^ 40 := by
    rw [headerStateEq, sizeP]; exact validatorsFit
  have bldFitH : (headed.builders gloas).data.size ≤ 2 ^ 40 := by
    rw [headerStateEq]; exact buildersFit
  have totalBH : pendingBuilderTotal headed gloas signedBid.message.builderIndex =
      pendingBuilderTotal parented gloas signedBid.message.builderIndex := by
    rw [headerStateEq]; rfl
  obtain ⟨builderW, foundBW, activeBW, versionBW, xmssBW, coveredBW⟩ :=
    externalBuilder_processWithdrawals (bidValue := signedBid.message.value) gloas settledH
      valFitP bldFitH twoSlots foundBH activeBH (hverP.trans builderVersion)
      (by rw [totalBH]; omega) withdrawnOk
  have header := payloadInputs_processBlockHeader headerOk
  have withdrawals := payloadInputs_processWithdrawals withdrawnOk
  have frameH := frame_processBlockHeader headerOk
  have frameW := frame_processWithdrawals withdrawnOk
  have slotW : withdrawn.slot = state.slot := withdrawals.slot.trans (header.slot.trans slotP)
  have epochW : getCurrentEpoch withdrawn = getCurrentEpoch state := by
    unfold getCurrentEpoch; rw [slotW]
  have rootsW : withdrawn.blockRoots = state.blockRoots :=
    withdrawals.blockRoots.trans (header.blockRoots.trans inputsP.blockRoots)
  have mixesW : withdrawn.randaoMixes = state.randaoMixes :=
    withdrawals.randaoMixes.trans (header.randaoMixes.trans inputsP.randaoMixes)
  have hashW : withdrawn.latestBlockHash gloas = signedBid.message.parentBlockHash :=
    (congrFun (withdrawals.latestBlockHash.trans header.latestBlockHash) gloas).trans hashP
  have versionsW : withdrawn.forkVersions = state.forkVersions :=
    frameW.forkVersions.trans (frameH.forkVersions.trans frameP.forkVersions)
  have genesisW : withdrawn.genesisValidatorsRoot = state.genesisValidatorsRoot :=
    frameW.genesisValidatorsRoot.trans
      (frameH.genesisValidatorsRoot.trans frameP.genesisValidatorsRoot)
  have proposerW : getBeaconProposerIndex withdrawn = .ok block.proposerIndex := by
    have keptW := keptFields_processWithdrawals withdrawnOk
    rw [headerStateEq] at keptW
    simp only [keptFields, Prod.mk.injEq] at keptW
    obtain ⟨-, wVals, -, -, -, -, -, -, -, -, -, wLook, -⟩ := keptW
    rw [getBeaconProposerIndex_congr (withdrawals.slot.trans header.slot)
      (withdrawals.randaoMixes.trans header.randaoMixes)
      (fun _ => by rw [wLook])
      (by unfold getActiveValidatorIndicesChecked; rw [wVals])
      (fun _ _ => by rw [wVals]), proposerP]
    exact proposerEq
  obtain ⟨bidded, biddedOk, bidLatest, bidPayLe, bidPayPos⟩ :=
    processExecutionPayloadBid_external_pq gloas pq notSelf nonzeroSlots proposerW foundBW
      activeBW versionBW coveredBW
      (by rw [xmssBW, hxmssP]; exact builderKeyPair)
      (builderChain.trans genesisW.symm)
      (by rw [versionsW, epochW]; exact scheduled)
      builderSigned
      (by rw [epochW]; exact bidBlobs)
      (bidSlot.trans slotW.symm)
      (by rw [slotW]; exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh)
      hashW.symm bidBlockHash
      (by unfold getBlockRootAtSlot; rw [slotW, rootsW]; exact bidParentRoot)
      (by unfold getRandaoMix; rw [epochW, mixesW]; exact bidRandao)
  have executionOk : processBlockExecution config checks engine headed block.body bellatrix =
      .ok bidded := by
    unfold processBlockExecution
    rw [dite_eq_left gloas, bidEq]
    have wdMatch : processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn := by
      have eqPayload : payload = (fun before => absurd gloas (Nat.not_le_of_lt before)) :=
        funext fun before => absurd gloas (Nat.not_le_of_lt before)
      have eqCapella : capella = Nat.le_trans (by decide) gloas := Subsingleton.elim _ _
      cases eqPayload
      cases eqCapella
      exact withdrawnOk
    exact bind_ok_iff.mpr ⟨withdrawn, wdMatch, biddedOk⟩
  have keptE : keptFields bidded = keptFields parented := by
    rw [keptFields_processBlockExecution executionOk, headerStateEq]; rfl
  simp only [keptFields, Prod.mk.injEq] at keptE
  obtain ⟨slotE, validatorsE, previousJustifiedE, currentJustifiedE, rootsE, previousE, currentE,
    versionsE, genesisE, syncE, mixesE, lookE, -, -, -, -, pendingE, slashingsE, scoresE, depositE,
    exitE⟩ := keptE
  have proposesE : getBeaconProposerIndex bidded = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE]), proposerP]
    exact proposerEq
  have registeredE : getValidator bidded block.proposerIndex = .ok validatorP := by
    rw [getValidator_of_validators_eq validatorsE]
    exact registeredP
  obtain ⟨revealed, randaoOk⟩ := processRandao_ok_of_pq pq nonzeroMixes proposesE registeredE
    (rootP.trans proposerCommitted) (by rw [slotE, slotP]; exact vrfEq)
    (by rw [slotE, slotP]; exact inTree)
  have notEarly : ¬ fork < .hegota := fun early => absurd heze (Nat.not_le_of_lt early)
  have computed : stateBeforeOperations config checks engine state block = .ok revealed := by
    simp only [stateBeforeOperations, bind_ok_iff, gloas, bellatrix, notEarly, ↓reduceDIte]
    exact ⟨parented, paid, headed, headerOk, bidded, executionOk, revealed, randaoOk, rfl⟩
  have started : OperationsInput config checks engine state block revealed :=
    ⟨parented, headed, bidded, revealed, by simp only [gloas, ↓reduceDIte]; exact paid, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, randaoOk,
      by simp only [notEarly, ↓reduceDIte]; rfl⟩
  obtain ⟨proposerI, -, -⟩ := operationsInput_proposer apart started
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  have written := mixesKeptBut_processRandao randaoOk
  have epochE : getCurrentEpoch bidded = getCurrentEpoch parented := by
    unfold getCurrentEpoch; rw [slotE]
  have mixes : MixesKeptBut (getCurrentEpoch parented) parented revealed := by
    intro other far
    rw [written other (by rw [epochE]; exact far), mixesE]
  have validators : revealed.validators = parented.validators := by
    rw [revealedEq]; exact validatorsE
  have withdrawnPayments := processWithdrawals_payments gloas withdrawnOk
  have headedPayments : headed.builderPendingPayments = parented.builderPendingPayments := by
    rw [headerStateEq]
  refine ⟨revealed, computed, proposerI, ⟨by rw [revealedEq]; exact slotE, validators,
    by rw [revealedEq]; exact previousJustifiedE, by rw [revealedEq]; exact currentJustifiedE,
    by rw [revealedEq]; exact rootsE, by rw [revealedEq]; exact previousE,
    by rw [revealedEq]; exact currentE, by rw [revealedEq]; exact versionsE,
    by rw [revealedEq]; exact genesisE, ?_, fun before => absurd heze (Nat.not_le_of_lt before),
    by rw [revealedEq]; exact syncE, ?_, ?_⟩, mixes, by rw [revealedEq]; exact bidLatest,
    by rw [validators, sizeP], by rw [revealedEq, slotE, slotP], fun hpos => ?_⟩
  · intro epoch low high
    have previous := getPreviousEpoch_toNat parented
    have lowNat := UInt64.le_iff_toNat_le.mp low
    exact CommitteesKept.of_activeKept Iff.rfl apart
      (ActiveKept.of_validators (by rw [validators]) _) mixes high (by omega)
  · intro budget scoreBound holds
    refine withinBudget_of_kept validators (fun matched =>
      (frame_processRandao randaoOk).balancesMatch
        ((frame_processBlockExecution executionOk).balancesMatch
          ((frame_processBlockHeader headerOk).balancesMatch matched)))
      (fun index earlier atParented => ?_) (by rw [revealedEq]; exact pendingE)
      (by rw [revealedEq]; exact slashingsE) (by rw [revealedEq]; exact scoresE)
      (by rw [revealedEq]; exact depositE) (by rw [revealedEq]; exact exitE) holds
    have headedBalances : headed.balances = parented.balances := by rw [headerStateEq]
    obtain ⟨later, atBidded, lower⟩ := (down_processBlockExecution (index := index) executionOk).1
      earlier (by rw [headedBalances]; exact atParented)
    exact ⟨later, by rw [revealedEq]; exact atBidded, lower⟩
  · intro gloas' position inside
    rw [revealedEq]
    have step := bidPayLe position inside
    have sameW : (withdrawn.builderPendingPayments gloas')[position].weight.toNat =
        (parented.builderPendingPayments gloas')[position].weight.toNat := by
      rw [withdrawnPayments, headedPayments]
    exact step.trans (Nat.le_of_eq sameW)
  · rw [revealedEq]
    have bp := bidPayPos hpos
    rw [slotW] at bp
    exact bp

/-! ## Part 3: Post-block persistence across arbitrary PQ `processOperations` -/

/-- From Gloas, block operations keep the latest bid and either keep or clear its payment slot. -/
private theorem processOperations_externalBid_post {preset : Preset} {fork : Fork}
    -- Operations keep the bid and either keep or clear its payment.
    {config : Config} {checks : SignatureChecks} (gloas : .glamsterdam ≤ fork)
    (positiveQuorum : preset.PaymentQuorumPositive)
    {input attested : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    -- Hypothesis for this step.
    (computed : processOperations config checks input body parentSlot = .ok attested) :
    -- The latest bid becomes the external bid.
    attested.latestExecutionPayloadBid gloas = input.latestExecutionPayloadBid gloas ∧
    -- The bid payment slot is recorded or cleared.
    (paymentAt attested gloas
        (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
      paymentAt input gloas
        (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) ∨
      -- The bid payment slot is recorded or cleared.
      paymentAt attested gloas
        (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
        .empty) ∧
    -- Property preserved by this step.
    attested.validators.data.size = input.validators.data.size := by
  obtain ⟨slotsPos, slotsFit⟩ := positiveQuorum.slotsPerEpoch_bounds
  have bidKeep : attested.latestExecutionPayloadBid gloas = input.latestExecutionPayloadBid gloas :=
    processOperations_of_steps (gloas := gloas)
      (fun a b => b.latestExecutionPayloadBid gloas = a.latestExecutionPayloadBid gloas)
      (fun one two => two.trans one)
      (fun f => congrFun f.bid gloas)
      (fun slashed => by
        obtain ⟨_, _, f, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := gloas) slashed
        exact congrFun f.bid gloas)
      (fun _ _ weighed => by rw [recordPaymentWeight_eq weighed])
      computed
  have payKeep : attested.slot = input.slot ∧
      (paymentAt attested gloas
          (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
        paymentAt input gloas
          (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) ∨
        paymentAt attested gloas
          (preset.SLOTS_PER_EPOCH.toNat + input.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
          .empty) :=
    processOperations_of_steps (gloas := gloas)
      (fun a b => b.slot = a.slot ∧
        (paymentAt b gloas
            (preset.SLOTS_PER_EPOCH.toNat + a.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) =
          paymentAt a gloas
            (preset.SLOTS_PER_EPOCH.toNat + a.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) ∨
          paymentAt b gloas
            (preset.SLOTS_PER_EPOCH.toNat + a.slot.toNat % preset.SLOTS_PER_EPOCH.toNat) = .empty))
      (fun ⟨s1, p1⟩ ⟨s2, p2⟩ => ⟨s2.trans s1, by
        rw [s1] at p2
        rcases p2 with eq | emp
        · exact p1.imp (eq.trans ·) (eq.trans ·)
        · exact .inr emp⟩)
      (fun f => ⟨f.slot, .inl (f.paymentAt gloas _)⟩)
      (fun slashed => ⟨(payloadInputs_slashValidator slashed).slot,
        paymentAt_slashValidator slashed _⟩)
      (fun {first second data current _ _ _} older epoch weighed => by
        have slotEq : second.slot = first.slot := by rw [recordPaymentWeight_eq weighed]
        refine ⟨slotEq, .inl ?_⟩
        have apart : preset.SLOTS_PER_EPOCH.toNat +
            first.slot.toNat % preset.SLOTS_PER_EPOCH.toNat ≠
            attestationPaymentPosition preset current data.slot := by
          intro same
          have ltMod := Nat.mod_lt data.slot.toNat slotsPos
          have ltModF := Nat.mod_lt first.slot.toNat slotsPos
          have ltSlot := UInt64.lt_iff_toNat_lt.mp older
          unfold attestationPaymentPosition at same
          cases current with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod,
              UInt64.toNat_zero, Nat.zero_add] at same
            have ltRem : data.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt ltRem] at same
            omega
          | true =>
            simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod] at same
            have ltSum : preset.SLOTS_PER_EPOCH.toNat +
                data.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt ltSum] at same
            have divEq : data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
                first.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
              have h := congrArg UInt64.toNat (epoch rfl)
              simp only [computeEpochAtSlot, getCurrentEpoch, UInt64.toNat_div] at h
              exact h
            have modEq : data.slot.toNat % preset.SLOTS_PER_EPOCH.toNat =
                first.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by omega
            have s1 := Nat.div_add_mod data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
            have s2 := Nat.div_add_mod first.slot.toNat preset.SLOTS_PER_EPOCH.toNat
            rw [divEq, modEq] at s1
            omega
        exact paymentAt_recordPaymentWeight_other weighed apart)
      computed
  have valSize : attested.validators.data.size = input.validators.data.size := by
    obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas computed
    rw [opsRun.result_eq_changed]
    have initExitSize : ∀ {s t : BeaconState preset fork} {idx : ValidatorIndex},
        initiateValidatorExit config s idx = .ok t →
        t.validators.data.size = s.validators.data.size := by
      intro s t idx exited
      obtain ⟨_, _, ⟨-, hEq⟩ | ⟨-, _, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok exited
      · rw [hEq]
      · obtain ⟨_, hSet⟩ := setValidator_ok set
        rw [hSet, BeaconState.putValidator, RootedForkList.data_set, Array.size_set]
        exact congrArg (·.data.size) (exitQueue_validators_removed queue).1
    have svSlash : ∀ {s t : BeaconState preset fork} {i : ValidatorIndex}
        {w : Option ValidatorIndex},
        slashValidator config s i w = .ok t → t.validators.data.size = s.validators.data.size := by
      intro s t i w ok
      obtain ⟨run, done⟩ := slashValidator_ok ok
      have e1 : run.exited.validators.data.size = s.validators.data.size :=
        initExitSize run.exitedOk
      have e2 : run.marked.validators.data.size = run.exited.validators.data.size := by
        obtain ⟨_, hEq⟩ := setValidator_ok run.markedOk
        rw [hEq]
        simp [BeaconState.putValidator, RootedForkList.data_set]
      have e3 : run.lowered.validators.data.size = run.marked.validators.data.size := by
        obtain ⟨_, hEq⟩ := decreaseBalance_eq_ok_iff.mp run.loweredOk
        rw [hEq]
        rfl
      have e4 : run.raised.validators.data.size = run.lowered.validators.data.size := by
        obtain ⟨_, -, hEq⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
        rw [hEq]
        rfl
      have e5 : run.whistleblowerPaid.validators.data.size = run.raised.validators.data.size := by
        obtain ⟨_, -, hEq⟩ := increaseBalance_eq_ok_iff.mp run.whistleblowerPaidOk
        rw [hEq]
        rfl
      rw [done, run.result_writes]
      exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
    have v1 := foldlM_ok_invariant (fun s => s.validators.data.size = input.validators.data.size)
      (fun _ _ _ h ok => (svSlash (slashValidator_of_processProposerSlashing ok)).trans h)
      rfl opsRun.proposerSlashedOk
    have v2 := foldlM_ok_invariant (fun s => s.validators.data.size = input.validators.data.size)
      (fun _ _ _ h ok => by
        have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
        have step := foldlM_slashIfSlashable_rel
          (fun a b => b.validators.data.size = a.validators.data.size)
          (fun _ => rfl) (fun one two => two.trans one) (fun _ _ sl => svSlash sl) folded
        exact step.trans h)
      v1 opsRun.attesterSlashedOk
    have v3 := foldlM_ok_invariant (fun s => s.validators.data.size = input.validators.data.size)
      (fun s _ _ h ok => by
        have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
        rw [processAttestation_of_altair altair] at ok
        obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
        obtain ⟨_, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
        have rVals : run.raised.validators = s.validators := by
          rw [raisedEq]; simp only [BeaconState.putBalance, setEpochParticipation_eq]
        have wVals : run.weighed.validators = run.raised.validators := by
          rw [recordPaymentWeight_eq (run.weighedOk gloas)]
        rw [wVals, rVals]
        exact h)
      v2 opsRun.attestedOk
    have v4 := foldlM_ok_invariant (fun s => s.validators.data.size = input.validators.data.size)
      (fun _ _ _ h ok => (initExitSize (processVoluntaryExit_initiates ok)).trans h)
      v3 opsRun.exitedOk
    exact foldlM_ok_invariant (fun s => s.validators.data.size = input.validators.data.size)
      (fun _ _ _ h ok => by
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        obtain ⟨_, hEq⟩ := setValidator_ok run.nextOk
        show run.next.validators.data.size = input.validators.data.size
        rw [hEq]
        simpa [BeaconState.putValidator, RootedForkList.data_set] using h)
      v4 opsRun.changedOk
  exact ⟨bidKeep, payKeep.2, valSize⟩

/-! ## Main theorem -/

/-- From PQ, a block with a signed external builder bid passes its pre-operation steps and signs.

It keeps attestation reads, other mixes, the bid, its payment, and builder solvency. -/
theorem processBlock_externalBid_of_pq {preset : Preset} {config : Config}
    -- The block carries a valid PQ external builder bid and proposer key.
    {checks : SignatureChecks} {fork : Fork}
    [LawfulSszType (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)]
    {slot : Slot} {proposerIdx : ValidatorIndex} {bidPos : Nat} {epoch : Epoch}
    {bIdx : BuilderIndex}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) (gloas : .glamsterdam ≤ fork) (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
    (apart : Nat.lt (Nat.add preset.MIN_SEED_LOOKAHEAD.toNat 2)
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (twoSlots : Nat.le 2 preset.SLOTS_PER_EPOCH.toNat)
    (positiveQuorum : preset.PaymentQuorumPositive)
    {state parented : BeaconState preset fork} {block : BeaconBlock preset fork}
    {body : BeaconBlockBody preset fork} {engine : ExecutionEngine preset fork}
    {vrfSeed proposerKey builderKey : Bytes32} {proposerLeaf builderLeaf : UInt64}
    {proposer : Validator} {prover builderProver : XMSSProver}
    {signedBid : SignedExecutionPayloadBid preset fork}
    {bid : ExecutionPayloadBid preset fork}
    {signerFork : Fork} {signer : BeaconState preset signerFork} {builder : Builder}
    -- The state is at the block slot.
    (stateSlot : state.slot = slot)
    -- The block names the proposer.
    (proposerIdxEq : block.proposerIndex = proposerIdx)
    -- The block carries this body.
    (bodyEq : block.body = body)
    -- The current epoch of the state.
    (epochEq : getCurrentEpoch state = epoch)
    -- The payment slot index for the bid.
    (bidPosEq : Nat.add preset.SLOTS_PER_EPOCH.toNat
      (Nat.mod slot.toNat preset.SLOTS_PER_EPOCH.toNat) = bidPos)
    -- The block is at the state slot.
    (slotEq : block.slot = slot)
    -- The proposer is chosen for this slot.
    (proposerEq : getBeaconProposerIndex state = .ok proposerIdx)
    -- The parent root hashes the latest block header.
    (parentEq : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- The VRF reveal matches the proposer seed and slot.
    (vrfEq : body.vrfReveal pq = computeVrfProof vrfSeed slot)
    -- The proposer is in the validator registry.
    (proposerFound : getValidator state proposerIdx = .ok proposer)
    -- The proposer is not slashed.
    (proposerUnslashed : proposer.slashed = false)
    -- The proposer VRF root commits to the seed.
    (proposerCommitted : proposer.vrfRoot = computeVrfRoot vrfSeed)
    -- The verifier accepts the proposer leanXMSS key pair.
    (proposerXmss : ∀ root,
      checks.xmss.verify proposer.xmssPubkey root (prover.sign proposerKey proposerLeaf root) =
        true)
    (inTree : Nat.lt slot.toNat (Nat.pow 2 VRF_TREE_DEPTH.toNat))
    (fresh : UInt64.lt state.latestBlockHeader.slot slot)
    (bodySized : Sized body)
    -- The body carries the signed external bid.
    (bidEq : body.signedExecutionPayloadBid gloas = signedBid)
    -- The signed bid wraps the bid message.
    (bidMsg : signedBid.message = bid)
    -- The bid names this external builder.
    (bIdxEq : bid.builderIndex = bIdx)
    -- The bid is external, not self-built.
    (notSelf : bIdx ≠ BUILDER_INDEX_SELF_BUILD)
    -- The bid is for the current slot.
    (bidSlot : bid.slot = slot)
    -- The bid builds on the latest block or bid hash.
    (bidParentHash : bid.parentBlockHash = state.latestBlockHash gloas ∨
      bid.parentBlockHash = (state.latestExecutionPayloadBid gloas).blockHash)
    -- The bid changes the block hash.
    (bidBlockHash : bid.blockHash ≠ bid.parentBlockHash)
    -- The bid parent root matches the previous slot root.
    (bidParentRoot : getBlockRootAtSlot state (UInt64.sub slot 1) = .ok bid.parentBlockRoot)
    -- The bid prevRandao matches the epoch RANDAO mix.
    (bidRandao : getRandaoMix state epoch = .ok bid.prevRandao)
    (bidBlobs : Nat.le bid.blobKzgCommitments.data.size
      (config.getBlobParameters epoch).maxBlobsPerBlock.toNat)
    -- The builder is in the builder registry.
    (registeredBuilder : getBuilder state gloas bIdx = .ok builder)
    -- The builder is active at the current epoch.
    (activeBuilder : isActiveBuilder state gloas bIdx = .ok true)
    -- The builder has the payload builder version.
    (builderVersion : builder.version = PAYLOAD_BUILDER_VERSION)
    (builderSolvency : Nat.le (Nat.add (Nat.add (Nat.add preset.MIN_DEPOSIT_AMOUNT.toNat
      (pendingBuilderTotal state gloas bIdx))
      (lateBidValue state gloas bIdx)) bid.value.toNat) builder.balance.toNat)
    -- No parent builder exit request names this builder.
    (noBuilderExit : ∀ req ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data,
      builderExitRegistryKey fork req.pubkey ≠ builder.pubkey)
    -- The verifier accepts the builder leanXMSS key pair.
    (builderKeyPair : ∀ root,
      checks.xmss.verify builder.xmssPubkey root (builderProver.sign builderKey builderLeaf root) =
        true)
    -- The signing state shares the genesis validators root.
    (builderChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The fork version matches the epoch schedule.
    (scheduled : state.forkVersions.versionAt epoch = config.computeForkVersion epoch)
    -- The bid carries the builder leanXMSS signature.
    (builderSigned : getExecutionPayloadBidXmssSignature config signer builderProver bid
      builderKey builderLeaf = .ok (signedBid.xmssSignature pq))
    (debtCovered : BuilderDebtCovered state gloas)
    (validatorsFit : Nat.le state.validators.data.size (Nat.pow 2 40))
    (buildersFit : Nat.le (parented.builders gloas).data.size (Nat.pow 2 40))
    -- The parent execution payload passes.
    (paid : processParentExecutionPayload config checks state gloas body = .ok parented)
    -- Withdrawals pass after the block header.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed →
      (processWithdrawals headed capella payload).isOk = true) :
    -- Property preserved by this step.
    ∃ input : BeaconState preset fork,
      stateBeforeOperations config checks engine state block = .ok input ∧
      -- The proposer index is unchanged.
      getBeaconProposerIndex input = .ok proposerIdx ∧
      -- Attestation reads are preserved.
      AttestationReadsKept config parented input ∧
      -- Other epoch RANDAO mixes are preserved.
      MixesKeptBut epoch parented input ∧
      -- The latest bid becomes the external bid.
      input.latestExecutionPayloadBid gloas = bid ∧
      -- Property preserved by this step.
      (UInt64.lt 0 bid.value →
        paymentAt input gloas bidPos = bidPayment bid proposerIdx) ∧
      -- Property preserved by this step.
      ∀ attested : BeaconState preset fork,
        processOperations config checks input body state.latestBlockHeader.slot = .ok attested →
        Sized attested →
        processBlock config checks engine state block = .ok attested ∧
        -- The signed block hashes, signs, and applies.
        (∃ (root : Root) (signed : SignedBeaconBlock preset fork),
          hashTreeRoot attested = .ok root ∧
          signed.message =
            { slot := slot, proposerIndex := proposerIdx, parentRoot := block.parentRoot,
              stateRoot := root, body := body } ∧
          getBlockXmssSignature config state prover signed.message proposerKey proposerLeaf =
            .ok (signed.xmssSignature pq) ∧
          applySignedBlock config checks engine state signed true = .ok attested) ∧
        -- The latest bid becomes the external bid.
        attested.latestExecutionPayloadBid gloas = bid ∧
        -- The bid payment slot is recorded or cleared.
        (paymentAt attested gloas bidPos = paymentAt input gloas bidPos ∨
          -- The bid payment slot is recorded or cleared.
          paymentAt attested gloas bidPos = .empty) ∧
        -- Builder debt remains covered.
        BuilderDebtCovered attested gloas := by
  subst stateSlot proposerIdxEq bodyEq epochEq bidPosEq bidMsg bIdxEq
  have notBefore : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notAltair : ¬ (.altair ≤ fork ∧ fork < .pq) := fun during => notBefore during.2
  have scheduled' : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signedBid.message.slot) := by
    rw [bidSlot]
    exact scheduled
  have withdraws' : ∀ headed, processBlockHeader parented block = .ok headed →
      ∃ withdrawn, processWithdrawals headed capella payload = .ok withdrawn := by
    intro headed hOk
    have hIs := withdraws headed hOk
    cases hW : processWithdrawals headed capella payload with
    | error e => simp [hW, Except.isOk, Except.toBool] at hIs
    | ok w => exact ⟨w, rfl⟩
  obtain ⟨input, computed, proposerI, kept, mixesI, inputLatest, inputValSize, inputSlot,
      inputPay⟩ :=
    stateBeforeOperations_externalBid_pq (engine := engine) pq gloas capella payload apart twoSlots
      slotEq proposerEq parentEq vrfEq proposerFound proposerUnslashed proposerCommitted inTree
      fresh bodySized bidEq notSelf bidSlot bidParentHash bidBlockHash bidParentRoot bidRandao
      bidBlobs registeredBuilder activeBuilder builderVersion builderSolvency noBuilderExit
      builderKeyPair builderChain scheduled' builderSigned debtCovered validatorsFit buildersFit
      paid withdraws'
  have epochP : getCurrentEpoch parented = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [(frame_processParentExecutionPayload paid).slot]
  rw [epochP] at mixesI
  refine ⟨input, computed, proposerI, kept, mixesI, inputLatest, inputPay,
    fun attested opsOk sizedAfter => ?_⟩
  have processed : processBlock config checks engine state block = .ok attested := by
    simp only [processBlock, notAltair, ↓reduceDIte, computed, opsOk, bind, Except.bind]
  obtain ⟨root, signature, rooted, sigOk, applied⟩ :=
    applySignedBlock_of_processBlock_of_pq_le (prover := prover) (key := proposerKey)
      (leaf := proposerLeaf) pq slotEq ⟨proposer, proposerFound, proposerXmss⟩ processed sizedAfter
  obtain ⟨postBid, postPay, postValSize⟩ :=
    processOperations_externalBid_post gloas positiveQuorum opsOk
  rw [inputSlot] at postPay
  have afterValFit : attested.validators.data.size ≤ 2 ^ 40 := by
    rw [postValSize, inputValSize]; exact validatorsFit
  have afterBldFit : (attested.builders gloas).data.size ≤ 2 ^ 40 := by
    obtain ⟨parented', headed', _, _, _, _, _, parentOk', headedOk', -, -, -, -, -, -, bSize⟩ :=
      processBlock_gloas_steps gloas processed
    rw [paid, Except.ok.injEq] at parentOk'
    subst parentOk'
    obtain ⟨_, _, hdrEq⟩ := processBlockHeader_eq headedOk'
    rw [← bSize, hdrEq]
    exact buildersFit
  have afterDebt : BuilderDebtCovered attested gloas :=
    debtCovered.processBlock positiveQuorum twoSlots afterValFit afterBldFit processed
  have msgEq : { block with stateRoot := root } =
      { slot := state.slot, proposerIndex := block.proposerIndex, parentRoot := block.parentRoot,
        stateRoot := root, body := block.body } := by
    cases block
    simpa only [BeaconBlock.mk.injEq, and_true] using slotEq
  exact ⟨processed,
    ⟨root, ⟨{ block with stateRoot := root },
      fun before => absurd pq (Nat.not_le_of_lt before), fun _ => signature⟩,
      rooted, msgEq, sigOk, applied⟩,
    postBid.trans inputLatest, postPay, afterDebt⟩

end EthLib.Consensus
