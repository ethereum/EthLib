module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.LivenessWindow
public import EthLib.Consensus.Proofs.LivenessPq
import EthLib.Consensus.Proofs.LivenessRecentVotes
public import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.ParentRequests
public import EthLib.Consensus.Proofs.Transition.BlockRewards
public import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock

/-!
# Proofs: post-quantum vote inclusion with arbitrary parent execution requests

From PQ, an honest proposer block gathers honest slot aggregates after any passing parent payload.
-/

@[expose] public section

namespace EthLib.Consensus



open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models
open EthLib.Cryptography.Bls EthLib.Cryptography.Xmss EthLib.Cryptography.Vrf
open EthLib.Serialization.Ssz EthLib.Serialization.Ssz.SszType

/-! ## BLS-free PQ block-prefix, slot-aggregate, and STARK helpers -/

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

/-- The header of a block passes when slot, proposer, parent root, and body size match. -/
private theorem processBlockHeader_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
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
    -- Property established by this step.
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total sized
  simp only [processBlockHeader, ensure, slot, fresh, proposer, parent,
    rooted, found, notSlashed, liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure,
    Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- From Gloas, a self-built bid passes when slot, roots, mixes, and hash match. -/
private theorem processExecutionPayloadBid_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {checks : SignatureChecks} (gloas : .glamsterdam ≤ fork)
    {state current : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} (honest : HonestBlock config state key vrfSeed block)
    -- Hypothesis for this step.
    (fresh : state.latestBlockHeader.slot < state.slot) (slot : current.slot = state.slot)
    -- Hypothesis for this step.
    (roots : current.blockRoots = state.blockRoots)
    -- Hypothesis for this step.
    (mixes : current.randaoMixes = state.randaoMixes)
    -- Hypothesis for this step.
    (hash : current.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
    -- Property established by this step.
    ∃ bidded, processExecutionPayloadBid config checks current gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok bidded := by
  obtain ⟨builder, value, signature⟩ := honest.selfBuilt gloas
  have epoch : getCurrentEpoch current = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slot]
  have checked : checkExecutionPayloadBid config checks current gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok () := by
    refine checkExecutionPayloadBid_ok_iff.mpr
      ⟨?_, ?_, ?_, ?_, hash.symm, honest.bidBlockHash gloas, ?_, ?_⟩
    · simp [checkBidBuilder, builder, value, signature, ensure]
    · rw [epoch]
      exact honest.bidBlobs gloas
    · rw [slot]
      exact honest.bidSlot gloas
    · rw [slot]
      exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh
    · unfold getBlockRootAtSlot
      rw [slot, roots]
      exact honest.bidParentRoot gloas
    · unfold getRandaoMix
      rw [epoch, mixes]
      exact honest.bidRandao gloas
  simp only [processExecutionPayloadBid, checked, recordBidPayment_of_value_eq_zero value, bind,
    Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- From PQ, `processRandao` passes via VRF verification without touching pre-PQ BLS proofs. -/
private theorem processRandao_ok_of_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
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
    -- Hypothesis for this step.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    -- Property established by this step.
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
    -- Preconditions and conclusion for this step.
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
    -- Property established by this step.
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

/-- BLS-free PQ `stateBeforeOperations` after any passing parent payload. -/
private theorem stateBeforeOperations_honestBlock_pq_nobls {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} [LawfulSszType (BeaconBlockBody preset fork)] (pq : .pq ≤ fork)
    -- Hypothesis for this step.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- Hypothesis for this step.
    {engine : ExecutionEngine preset fork} {gloas : .glamsterdam ≤ fork}
    (honest : HonestBlock config state key vrfSeed block)
    -- Hypothesis for this step.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧ validator.vrfRoot = computeVrfRoot vrfSeed)
    -- Hypothesis for this step.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- Hypothesis for this step.
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : Sized block.body)
    -- Hypothesis for this step.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- Hypothesis for this step.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) :
    -- Property established by this step.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      -- Property established by this step.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- Property established by this step.
      AttestationReadsKept config parented input ∧
      -- Property established by this step.
      MixesKeptBut (getCurrentEpoch parented) parented input := by
  obtain ⟨validator, found, notSlashed, committedSeed⟩ := owned
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have slotP : parented.slot = state.slot := inputsP.slot
  have headerP : parented.latestBlockHeader = state.latestBlockHeader := inputsP.latestBlockHeader
  have proposerP := getBeaconProposerIndex_processParentExecutionPayload paid
  have hashP : parented.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
    rcases processParentExecutionPayload_ok paid with ⟨empty, -, rfl⟩ |
      ⟨full, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
    · exact ((honest.bidParentHash gloas).resolve_right empty).symm
    · exact full.symm
  obtain ⟨validatorP, foundP, slashedP, rootP, -⟩ :=
    signingRecordsKept_processParentExecutionPayload paid _ validator
      (getValidator_eq_ok_iff.mp found)
  have registeredP : getValidator parented block.proposerIndex = .ok validatorP :=
    getValidator_eq_ok_iff.mpr foundP
  obtain ⟨headed, headerOk⟩ := processBlockHeader_pq (honest.slot.trans slotP.symm)
    (by rw [proposerP]; exact honest.proposer) (by rw [headerP]; exact honest.parent) registeredP
    (by rw [slashedP]; exact notSlashed) (by rw [headerP, slotP]; exact fresh) sized
  obtain ⟨withdrawn, withdrawnOk⟩ := withdraws headed headerOk
  have header := payloadInputs_processBlockHeader headerOk
  have withdrawals := payloadInputs_processWithdrawals withdrawnOk
  obtain ⟨bidded, biddedOk⟩ := processExecutionPayloadBid_pq gloas honest fresh
    (withdrawals.slot.trans (header.slot.trans slotP))
    (withdrawals.blockRoots.trans (header.blockRoots.trans inputsP.blockRoots))
    (withdrawals.randaoMixes.trans (header.randaoMixes.trans inputsP.randaoMixes))
    ((congrFun (withdrawals.latestBlockHash.trans header.latestBlockHash) gloas).trans hashP)
  have executionOk : processBlockExecution config checks engine headed block.body bellatrix =
      .ok bidded := by
    simp only [processBlockExecution, gloas, ↓reduceDIte]
    exact bind_ok_iff.mpr ⟨withdrawn, withdrawnOk, biddedOk⟩
  have keptE : keptFields bidded = keptFields parented := by
    rw [keptFields_processBlockExecution executionOk]
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  simp only [keptFields, Prod.mk.injEq] at keptE
  obtain ⟨slotE, validatorsE, previousJustifiedE, currentJustifiedE, rootsE, previousE, currentE,
    versionsE, genesisE, syncE, mixesE, lookE, -, -, -, -, pendingE, slashingsE, scoresE, depositE,
    exitE⟩ := keptE
  have proposesE : getBeaconProposerIndex bidded = .ok block.proposerIndex := by
    rw [getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE]), proposerP]
    exact honest.proposer
  have registeredE : getValidator bidded block.proposerIndex = .ok validatorP := by
    rw [getValidator_of_validators_eq validatorsE]
    exact registeredP
  obtain ⟨revealed, randaoOk⟩ := processRandao_ok_of_pq (checks := checks) pq nonzero proposesE
    registeredE (rootP.trans committedSeed)
    (by rw [slotE, slotP]; exact honest.vrfReveal pq)
    (by rw [slotE, slotP]; exact inTree)
  have notEarly : ¬ fork < .hegota := fun early => absurd heze (Nat.not_le_of_lt early)
  have computed : stateBeforeOperations config checks engine state block = .ok revealed := by
    simp only [stateBeforeOperations, bind_ok_iff, gloas, bellatrix, notEarly, ↓reduceDIte]
    exact ⟨parented, paid, headed, headerOk, bidded, executionOk, revealed, randaoOk, rfl⟩
  have started : OperationsInput config checks engine state block revealed :=
    ⟨parented, headed, bidded, revealed, by simp only [gloas, ↓reduceDIte]; exact paid, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, randaoOk,
      by simp only [notEarly, ↓reduceDIte]; rfl⟩
  obtain ⟨proposer, -, -⟩ := operationsInput_proposer apart started
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  have written := mixesKeptBut_processRandao randaoOk
  have epochE : getCurrentEpoch bidded = getCurrentEpoch parented := by
    unfold getCurrentEpoch
    rw [slotE]
  have mixes : MixesKeptBut (getCurrentEpoch parented) parented revealed := by
    intro other far
    rw [written other (by rw [epochE]; exact far), mixesE]
  have validators : revealed.validators = parented.validators := by
    rw [revealedEq]
    exact validatorsE
  refine ⟨revealed, computed, proposer, ⟨by rw [revealedEq]; exact slotE, validators,
    by rw [revealedEq]; exact previousJustifiedE, by rw [revealedEq]; exact currentJustifiedE,
    by rw [revealedEq]; exact rootsE, by rw [revealedEq]; exact previousE,
    by rw [revealedEq]; exact currentE, by rw [revealedEq]; exact versionsE,
    by rw [revealedEq]; exact genesisE, ?_, fun before => absurd heze (Nat.not_le_of_lt before),
    by rw [revealedEq]; exact syncE, ?_, ?_⟩, mixes⟩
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
    have headedBalances : headed.balances = parented.balances := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
      rfl
    obtain ⟨later, atBidded, lower⟩ := (down_processBlockExecution (index := index) executionOk).1
      earlier (by rw [headedBalances]; exact atParented)
    exact ⟨later, by rw [revealedEq]; exact atBidded, lower⟩
  · intro gloas' position inside
    have selfPayments := builderPendingPayments_processExecutionPayloadBid_selfBuild biddedOk
      (honest.selfBuilt gloas).1
    have withdrawnPayments := processWithdrawals_payments gloas withdrawnOk
    have headedPayments : headed.builderPendingPayments = parented.builderPendingPayments := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
      rfl
    have same :
        revealed.builderPendingPayments gloas' = parented.builderPendingPayments gloas' := by
      rw [revealedEq]
      exact selfPayments.trans (by rw [withdrawnPayments, headedPayments])
    exact Nat.le_of_eq (by rw [same])

/-- Single attestations built on the same data and committee are kept by `committeeSingles`. -/
private theorem filter_singles_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {signers : List ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {singles : List (SingleAttestation fork)} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- Hypothesis for this step.
    (made : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (xmssLeaf index data.target.epoch) = .ok single) signers singles) :
    -- Property established by this step.
    committeeSingles data committeeIndex singles = singles := by
  refine List.filter_eq_self.mpr fun single member => ?_
  obtain ⟨index, -, made⟩ := exists_mem_of_forall₂ made.flip member
  obtain ⟨-, sameData, sameIndex, -⟩ := constructSingleAttestation_spec made
  simp [sameData, sameIndex]

/-- From PQ, `constructSingleAttestation` succeeds without touching BLS signing. -/
private theorem constructSingleAttestation_exists_pq {preset : Preset} {fork : Fork}
    {config : Config} {state : BeaconState preset fork} {prover : XMSSProver}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64} (pq : .pq ≤ fork) :
    ∃ single, constructSingleAttestation config state prover data committeeIndex index key xmssKey
      leafIndex = .ok single := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_ge pq
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ := computeSigningRoot_total data (AlwaysSized.sized _) domain
  unfold constructSingleAttestation getAttestationXmssSignature xmssSignAtEpoch
  simp only [notBefore, ↓reduceDIte, domained, rooted, Except.mapError,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- An `Except` that is not an error is `ok`. -/
private theorem exists_ok_of_not_error {ε α : Type} {result : Except ε α}
    (good : ¬ ∃ error, result = .error error) : ∃ value, result = .ok value := by
  cases result with
  | error error => exact absurd ⟨error, rfl⟩ good
  | ok value => exact ⟨value, rfl⟩

/-- BLS-free PQ existence of an honest committee attestation. -/
private theorem honestAttestation_pq_exists_ok {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    -- Hypothesis for this step.
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    -- Hypothesis for this step.
    (fits : committee.size ≤ maxAttesters preset fork)
    -- Hypothesis for this step.
    (below : committeeIndex < maxCommitteesPerSlot preset fork)
    -- Hypothesis for this step.
    (someSigner : honestSigners honest committee ≠ []) :
    -- Property established by this step.
    ∃ attestation,
      honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex =
        .ok attestation := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_ge pq
  rw [honestAttestation_of_pectra_le electra]
  obtain ⟨singles, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
    (f := fun index =>
      constructSingleAttestation config state prover data committeeIndex index
        (fun _ => key index) (xmssKey index) (xmssLeaf index data.target.epoch))
    fun _ _ => constructSingleAttestation_exists_pq pq
  have made := List.mapM_eq_ok_iff_forall₂.mp mapped
  have kept := filter_singles_pq made
  have aggregated : ∃ aggregate : Attestation preset fork,
      constructAggregateOfSingleAttestations config state data committeeIndex singles =
        .ok aggregate := by
    refine exists_ok_of_not_error fun failed => ?_
    rcases exists_constructAggregateOfSingleAttestations_eq_error_iff.mp failed with
      outside | empty | ⟨error, failedCommittee⟩ | ⟨other, otherOk, fault⟩
    · exact absurd below (UInt64.not_lt.mpr outside)
    · rw [kept] at empty
      subst empty
      exact someSigner (List.forall₂_nil_right_iff.mp made)
    · rw [committeeOk] at failedCommittee
      cases failedCommittee
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    rw [kept] at fault
    rcases fault with ⟨single, member, outside⟩ | above | ⟨before, -, -⟩ | ⟨before, -⟩
    · obtain ⟨index, signer, made⟩ := exists_mem_of_forall₂ made.flip member
      obtain ⟨attester, -⟩ := constructSingleAttestation_spec made
      exact outside (attester ▸ (mem_honestSigners.mp signer).1)
    · exact Nat.not_le_of_lt above fits
    · exact absurd before notBefore
    · exact absurd before notBefore
  obtain ⟨aggregate, aggregated⟩ := aggregated
  exact ⟨aggregate, bind_ok_iff.mpr ⟨committee, mapError_ok_iff.mpr committeeOk,
    bind_ok_iff.mpr ⟨singles, List.mapM_eq_ok_iff_forall₂.mpr made, aggregated⟩⟩⟩

/-- BLS-free PQ specification of an honest committee attestation. -/
private theorem honestAttestation_pq_spec {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committeeIndex : CommitteeIndex}
    {attestation : Attestation preset fork}
    -- Hypothesis for this step.
    (built : honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex =
      .ok attestation) :
    -- Property established by this step.
    ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      -- Property established by this step.
      getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) =
        [committeeIndex] ∧
      -- Property established by this step.
      attestation.data = data ∧
      -- Property established by this step.
      attestation.aggregationBits.bits =
        Array.ofFn (fun seat : Fin committee.size => decide (committee[seat] ∈ honest)) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  rw [honestAttestation_of_pectra_le electra] at built
  obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at committeeOk
  obtain ⟨singles, singlesOk, built⟩ := bind_ok_iff.mp built
  have made := List.mapM_eq_ok_iff_forall₂.mp singlesOk
  have kept := filter_singles_pq made
  obtain ⟨-, other, otherOk, -, bits, sameData, -, -⟩ :=
    constructAggregateOfSingleAttestations_spec built
  rw [committeeOk, Except.ok.injEq] at otherOk
  subst otherOk
  refine ⟨committee, committeeOk,
    getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData, ?_⟩
  rw [bits, kept]
  congr 1
  funext seat
  refine Bool.eq_iff_iff.mpr ?_
  rw [List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨single, member, attester⟩
    obtain ⟨index, signer, singleMade⟩ := exists_mem_of_forall₂ made.flip member
    have same := (constructSingleAttestation_spec singleMade).1
    rw [decide_eq_true_iff, same] at attester
    exact attester ▸ (mem_honestSigners.mp signer).2
  · intro honestMember
    obtain ⟨single, member, singleMade⟩ := exists_mem_of_forall₂ made
      (mem_honestSigners.mpr ⟨Array.getElem_mem seat.isLt, honestMember⟩)
    exact ⟨single, member, decide_eq_true_iff.mpr (constructSingleAttestation_spec singleMade).1⟩

/-- Bits holding one bit per committee member (set iff honest) yield the honest signers. -/
private theorem committeeAttesters_honest_pq {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {bits : Array Bool} {before after : List Bool}
    (split : bits.toList = before ++ ((List.ofFn fun seat : Fin committee.size =>
      decide (committee[seat] ∈ honest)) ++ after)) :
    ∃ attesters, committeeAttesters bits before.length committee = .ok attesters ∧
      ∀ index, index ∈ attesters ↔ index ∈ honestSigners honest committee := by
  have sized : before.length + committee.size ≤ bits.size := by
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.length_append, List.length_ofFn] at lengths
    omega
  have read : ∀ seat (inside : seat < committee.size),
      bits.getD (before.length + seat) false = decide (committee[seat] ∈ honest) := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, split,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
    simp [inside]
  obtain ⟨attesters, computed⟩ :
      ∃ attesters, committeeAttesters bits before.length committee = .ok attesters := by
    unfold committeeAttesters
    rw [dite_eq_right (by omega)]
    exact ⟨_, rfl⟩
  refine ⟨attesters, computed, fun index => ?_⟩
  rw [mem_committeeAttesters_iff computed, mem_honestSigners]
  constructor
  · rintro ⟨seat, inside, rfl, set⟩
    rw [read seat inside, decide_eq_true_iff] at set
    exact ⟨Array.getElem_mem inside, set⟩
  · rintro ⟨member, honestMember⟩
    obtain ⟨seat, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    exact ⟨seat, inside, rfl, by rw [read seat inside, decide_eq_true_iff]; exact honestMember⟩

/-- Committee attesters in committee order for honest-member bit slices. -/
private theorem committeeAttesters_eq_honest_pq {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {bits : Array Bool} {before after : List Bool}
    (split : bits.toList = before ++ ((List.ofFn fun seat : Fin committee.size =>
      decide (committee[seat] ∈ honest)) ++ after)) :
    committeeAttesters bits before.length committee =
      .ok (committee.toList.filter (· ∈ honest)) := by
  have sized : before.length + committee.size ≤ bits.size := by
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.length_append, List.length_ofFn] at lengths
    omega
  have read : ∀ seat (inside : seat < committee.size),
      bits.getD (before.length + seat) false = decide (committee[seat] ∈ honest) := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, split,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
    simp [inside]
  unfold committeeAttesters
  rw [dite_eq_right (by omega)]
  congr 1
  rw [List.filterMap_congr (g := (fun member =>
      if decide (member ∈ honest) then some member else none) ∘ (fun i => i.val.1))
      fun pair _ => by
    obtain ⟨⟨member, seat⟩, mem⟩ := pair
    obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp mem)
    simp only [Array.length_toList] at inside
    have hget : bits[before.length + seat]'(by omega) = decide (committee[seat] ∈ honest) := by
      have h := read seat inside
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at h
      simpa using h
    simp only [Array.getElem_toList] at found
    simp only [Function.comp_apply, hget, found]]
  rw [← List.filterMap_map, List.attach_map_val, List.zipIdx_map_fst,
    ← List.filterMap_eq_filter]
  rfl

/-- From Electra, honest-member bits across selected committees pass `attestationCommitteesSize`. -/
private theorem attestationCommitteesSize_honest_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} {state : BeaconState preset fork} (within : state.RegistryWithinLimit)
    {honest : Finset ValidatorIndex} {data : AttestationData}
    -- Hypothesis for this step.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot) {bits : Array Bool}
    (selected : List (Nat × Array ValidatorIndex))
    -- Hypothesis for this step.
    (good : ∀ pair ∈ selected,
      pair.1 < (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ [])
    {before : List Bool}
    -- Hypothesis for this step.
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    -- Property established by this step.
    attestationCommitteesSize config state data bits fork (selected.map (·.1.toUInt64))
      before.length = .ok bits.size := by
  induction selected generalizing before with
  | nil =>
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.flatMap_nil, List.append_nil] at lengths
    rw [List.map_nil, attestationCommitteesSize_nil, lengths]
  | cons pair rest ih =>
    obtain ⟨below, committeeOk, someHonest⟩ := good pair List.mem_cons_self
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨attesters, attestersOk, members⟩ :=
      committeeAttesters_honest_pq (List.append_assoc _ _ _ ▸ split)
    have someAttester : attesters ≠ [] := by
      obtain ⟨index, member⟩ := List.exists_mem_of_ne_nil _ someHonest
      exact List.ne_nil_of_mem ((members index).mpr member)
    have rest' := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at rest'
    rw [List.map_cons, attestationCommitteesSize_cons,
      getCommitteeCountPerSlotChecked_of_within within, slotEpoch, committeeOk]
    simp only [liftAccessor, mapError_ok_bind, ensure, Uint64.toUInt64_lt_of_lt below, ↓reduceIte,
      ok_bind, attestersOk, ne_eq, someAttester, not_false_eq_true, rest']

/-- Honest-member bits across selected committees yield the honest attesters. -/
private theorem committeesAttestersOf_honest_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {slot : Slot}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- Hypothesis for this step.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    {bits : Array Bool} (selected : List (Nat × Array ValidatorIndex))
    -- Hypothesis for this step.
    (good : ∀ pair ∈ selected, getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2)
    {before : List Bool}
    -- Hypothesis for this step.
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    -- Property established by this step.
    ∃ attesters, committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)) active shuffled
        (selected.map (·.1.toUInt64)) before.length = .ok attesters ∧
      -- Property established by this step.
      ∀ index, index ∈ attesters ↔ ∃ pair ∈ selected, index ∈ honestSigners honest pair.2 := by
  induction selected generalizing before with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons pair rest ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨here, hereOk, members⟩ :=
      committeeAttesters_honest_pq (List.append_assoc _ _ _ ▸ split)
    obtain ⟨there, thereOk, others⟩ :=
      ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at thereOk
    refine ⟨here ++ there, ?_, fun index => ?_⟩
    · rw [List.map_cons, committeesAttestersOf_cons_of_attesterShuffle shuffleOk,
        good pair List.mem_cons_self]
      simp only [bind, Except.bind, hereOk, thereOk, pure, Except.pure]
    · rw [List.mem_append, members, others]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- Honest-member bits across selected committees yield committee-ordered attester groups. -/
private theorem committeesAttesterGroupsOf_honest_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {slot : Slot} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- Hypothesis for this step.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    {bits : Array Bool} (selected : List (Nat × Array ValidatorIndex))
    -- Hypothesis for this step.
    (good : ∀ pair ∈ selected, getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2)
    {before : List Bool}
    -- Hypothesis for this step.
    (split : bits.toList = before ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) :
    -- Property established by this step.
    committeesAttesterGroupsOf preset slot bits
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)) active shuffled
        (selected.map (·.1.toUInt64)) before.length =
      .ok (selected.map fun pair => pair.2.toList.filter (· ∈ honest)) := by
  induction selected generalizing before with
  | nil => rfl
  | cons pair rest ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at split
    have here := committeeAttesters_eq_honest_pq (List.append_assoc _ _ _ ▸ split)
    have there := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    rw [List.length_append, List.length_ofFn] at there
    have committeeOf := good pair List.mem_cons_self
    rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk] at committeeOf
    simp only [List.map_cons, committeesAttesterGroupsOf, committeeOf, here, there, bind,
      Except.bind, pure, Except.pure]

/-- Committee bits marking strictly increasing positions recover those positions. -/
private theorem getCommitteeIndices_ofFn_contains_pq {count : UInt64} {positions : List Nat}
    (increasing : positions.Pairwise (· < ·))
    (inside : ∀ position ∈ positions, position < count.toNat) :
    getCommitteeIndices (⟨Vector.ofFn fun index : Fin count.toNat =>
      (positions.map Nat.toUInt64).contains index.val.toUInt64⟩ : Bitvector count.toNat) =
      positions.map Nat.toUInt64 := by
  have small := count.toNat_lt
  unfold getCommitteeIndices
  refine List.Pairwise.eq_of_mem_iff
    (filterMap_zipIdx_increasing _ 0 (by simpa using small.le)).1 ?_ fun index => ?_
  · refine List.pairwise_map.mpr (increasing.imp_of_mem fun first second lt => ?_)
    have below := Nat.lt_trans (inside _ second) small
    exact (UInt64.ofNat_lt_iff_lt (Nat.lt_trans lt below) below).mpr lt
  · simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
      List.mem_zipIdx_iff_getElem?, Prod.exists, Vector.toList_ofFn, List.getElem?_ofFn,
      List.mem_map]
    constructor
    · rintro ⟨bit, position, found, set, rfl⟩
      subst set
      split at found
      · simpa [List.contains_iff_mem] using found.symm
      · cases found
    · rintro ⟨position, member, rfl⟩
      exact ⟨true, position, by simp [inside position member]; exact ⟨position, member, rfl⟩,
        rfl, rfl⟩

/-- Aggregates each naming one committee map under `committeeOfAggregate` to keyed pairs. -/
private theorem mapM_committeeOfAggregate_pq {preset : Preset} {fork : Fork}
    {electra : .pectra ≤ fork} {keys : List CommitteeIndex}
    {aggregates : List (Attestation preset fork)}
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits electra) = [key]) keys aggregates) :
    aggregates.mapM (committeeOfAggregate electra) = .ok (keys.zip aggregates) := by
  induction named with
  | nil => rfl
  | cons head _ ih =>
    rw [List.mapM_cons, committeeOfAggregate, head, List.head?_cons]
    simp only [ih, List.zip_cons_cons]
    rfl

/-- BLS-free PQ `computeOnChainAggregate` on committee-ordered aggregates. -/
private theorem computeOnChainAggregate_pq_of_ordered {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    (pq : .pq ≤ fork) {keys : List CommitteeIndex} {aggregates : List (Attestation preset fork)}
    {attestation : Attestation preset fork}
    -- Hypothesis for this step.
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [key])
      keys aggregates)
    -- Hypothesis for this step.
    (ordered : keys.Pairwise (· ≤ ·))
    -- Hypothesis for this step.
    (joined : computeOnChainAggregate (Nat.le_trans (by decide) pq) aggregates =
      .ok (some attestation)) :
    -- Property established by this step.
    attestation.aggregationBits.bits =
        (aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[] ∧
      -- Property established by this step.
      (∃ first ∈ aggregates, attestation.data = first.data) ∧
      -- Property established by this step.
      attestation.committeeBits (Nat.le_trans (by decide) pq) =
        ⟨Vector.ofFn fun index : Fin (maxCommitteesPerSlot preset fork).toNat =>
          keys.contains index.val.toUInt64⟩ := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have lengths := named.length_eq
  have pzip : (keys.zip aggregates).Pairwise fun a b => decide (a.1 ≤ b.1) = true := by
    simpa only [decide_eq_true_eq] using pairwise_zip_of_pairwise ordered aggregates
  have sndMap : (keys.zip aggregates).map (fun pair => pair.2.aggregationBits.bits) =
      aggregates.map (·.aggregationBits.bits) := by
    simpa [List.map_map, Function.comp_def] using
      congrArg (List.map (·.aggregationBits.bits))
        (List.map_snd_zip (l₁ := keys) (l₂ := aggregates) lengths.ge)
  unfold computeOnChainAggregate at joined
  rw [mapM_committeeOfAggregate_pq named, ok_bind, List.mergeSort_of_pairwise pzip] at joined
  simp only [List.map_fst_zip lengths.le] at joined
  rw [sndMap] at joined
  cases headed : (keys.zip aggregates).head? with
  | none =>
    rw [headed] at joined
    simp [throw, throwThe, MonadExceptOf.throw] at joined
  | some first =>
    rw [headed] at joined
    have chosen := (List.of_mem_zip (List.mem_of_head? headed)).2
    by_cases hFits :
        ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
          maxAttesters preset fork
    · dsimp only at joined
      rw [dite_eq_left hFits] at joined
      simp only [notBefore, ↓reduceDIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Option.some.injEq] at joined
      subst joined
      exact ⟨rfl, ⟨first.2, chosen, rfl⟩, rfl⟩
    · dsimp only at joined
      rw [dite_eq_right hFits] at joined
      simp [throw, throwThe, MonadExceptOf.throw] at joined

/-- BLS-free PQ existence of `computeOnChainAggregate` on committee-ordered aggregates. -/
private theorem computeOnChainAggregate_pq_exists_ok {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    (pq : .pq ≤ fork) {keys : List CommitteeIndex} {aggregates : List (Attestation preset fork)}
    -- Hypothesis for this step.
    (named : List.Forall₂ (fun key aggregate =>
      getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [key])
      keys aggregates)
    -- Hypothesis for this step.
    (ordered : keys.Pairwise (· ≤ ·)) (nonempty : aggregates ≠ [])
    -- Hypothesis for this step.
    (fits : ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
      maxAttesters preset fork) :
    -- Property established by this step.
    ∃ attestation, computeOnChainAggregate (Nat.le_trans (by decide) pq) aggregates =
      .ok (some attestation) := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have lengths := named.length_eq
  have pzip : (keys.zip aggregates).Pairwise fun a b => decide (a.1 ≤ b.1) = true := by
    simpa only [decide_eq_true_eq] using pairwise_zip_of_pairwise ordered aggregates
  have sndMap : (keys.zip aggregates).map (fun pair => pair.2.aggregationBits.bits) =
      aggregates.map (·.aggregationBits.bits) := by
    simpa [List.map_map, Function.comp_def] using
      congrArg (List.map (·.aggregationBits.bits))
        (List.map_snd_zip (l₁ := keys) (l₂ := aggregates) lengths.ge)
  obtain ⟨first, headed⟩ : ∃ first, (keys.zip aggregates).head? = some first := by
    cases keys with
    | nil => exact absurd (List.length_eq_zero_iff.mp lengths.symm) nonempty
    | cons key rest =>
      cases aggregates with
      | nil => exact absurd rfl nonempty
      | cons aggregate others => exact ⟨_, rfl⟩
  unfold computeOnChainAggregate
  rw [mapM_committeeOfAggregate_pq named, ok_bind, List.mergeSort_of_pairwise pzip]
  simp only [List.map_fst_zip lengths.le, notBefore, ↓reduceDIte]
  rw [sndMap, headed]
  dsimp only
  rw [dite_eq_left fits]
  exact ⟨_, rfl⟩

/-- Filtering out empty lists does not change `flatMap`. -/
private theorem flatMap_filter_nonempty_pq {α β : Type} (f : α → List β) (l : List α) :
    (l.filter fun x => !(f x).isEmpty).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases empty : (f x).isEmpty
    · simp [ih]
    · simp [List.isEmpty_iff.mp empty, ih]

/-- Selected committees of a slot with at least one honest member. -/
private theorem selected_exists_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {slot : Slot}
    {committees : List (Array ValidatorIndex)}
    -- Hypothesis for this step.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees) :
    -- Property established by this step.
    ∃ selected : List (Nat × Array ValidatorIndex),
      honestCommittees config state honest slot = .ok (selected.map (·.1.toUInt64)) ∧
      -- Property established by this step.
      (∀ pair ∈ selected,
        pair.1 < (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat ∧
        getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ []) ∧
      -- Property established by this step.
      (selected.map (·.1)).Pairwise (· < ·) ∧
      -- Property established by this step.
      (selected.map (·.1.toUInt64)).Pairwise (· ≤ ·) ∧
      -- Property established by this step.
      selected.flatMap (fun pair => honestSigners honest pair.2) =
        committees.flatMap (honestSigners honest) ∧
      -- Property established by this step.
      (selected.map (·.2)).Sublist committees := by
  obtain ⟨lengths, each⟩ := mapM_eq_ok_iff.mp committeesOk
  rw [List.length_range] at lengths
  have firsts : ((List.range
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).zip
        committees).map (·.1) =
      List.range (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat :=
    List.map_fst_zip (by simp [lengths])
  have seconds : ((List.range
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).zip
        committees).map (·.2) = committees :=
    List.map_snd_zip (by simp [lengths])
  let sel := ((List.range
    (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).zip
      committees).filter fun pair => !(honestSigners honest pair.2).isEmpty
  have covered : honestCommittees config state honest slot = .ok (sel.map (·.1.toUInt64)) := by
    unfold honestCommittees
    dsimp only
    rw [committeesOk]
    rfl
  have good : ∀ pair ∈ sel,
      pair.1 < (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat ∧
      getBeaconCommittee config state slot pair.1.toUInt64 = .ok pair.2 ∧
      honestSigners honest pair.2 ≠ [] := by
    intro pair member
    obtain ⟨zipped, kept⟩ := List.mem_filter.mp member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem zipped
    simp only [List.length_zip, List.length_range, lengths, Nat.min_self] at inside
    simp only [List.getElem_zip, List.getElem_range]
    have read := each i (by rw [List.length_range]; exact inside)
    rw [List.getElem_range] at read
    exact ⟨inside, read, by simpa [List.getElem_zip] using kept⟩
  have increasing : (sel.map (·.1)).Pairwise (· < ·) := by
    have sub := (List.filter_sublist (p := fun pair : Nat × Array ValidatorIndex =>
      !(honestSigners honest pair.2).isEmpty)
      (l := (List.range (getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset slot)).toNat).zip committees)).map (·.1)
    rw [firsts] at sub
    exact List.pairwise_lt_range.sublist sub
  have ordered : (sel.map (·.1.toUInt64)).Pairwise (· ≤ ·) := by
    refine List.pairwise_map.mpr ((List.pairwise_map.mp increasing).imp_of_mem
      fun first second lt => ?_)
    have below := Nat.lt_trans (good _ second).1 (UInt64.toNat_lt _)
    exact UInt64.le_of_lt ((UInt64.ofNat_lt_iff_lt (Nat.lt_trans lt below) below).mpr lt)
  have flat : sel.flatMap (fun pair => honestSigners honest pair.2) =
      committees.flatMap (honestSigners honest) := by
    rw [flatMap_filter_nonempty_pq (fun pair : Nat × Array ValidatorIndex =>
      honestSigners honest pair.2), List.flatMap, List.flatMap]
    conv_rhs => rw [← seconds, List.map_map]
    rfl
  have sub : (sel.map (·.2)).Sublist committees := by
    have s := (List.filter_sublist (p := fun pair : Nat × Array ValidatorIndex =>
      !(honestSigners honest pair.2).isEmpty)
      (l := (List.range (getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset slot)).toNat).zip committees)).map (·.2)
    rwa [seconds] at s
  exact ⟨sel, covered, good, increasing, ordered, flat, sub⟩

/-- BLS-free PQ specification of honest committee attestations across selected committees. -/
private theorem honestAttestations_pq_spec {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {selected : List (Nat × Array ValidatorIndex)} {aggregates : List (Attestation preset fork)}
    -- Hypothesis for this step.
    (good : ∀ pair ∈ selected,
      getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2)
    -- Hypothesis for this step.
    (made : List.Forall₂ (fun pair aggregate =>
      honestAttestation config state honest key prover xmssKey xmssLeaf data pair.1.toUInt64 =
        .ok aggregate) selected aggregates) :
    -- Property established by this step.
    List.Forall₂ (fun key aggregate =>
        getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [key])
      (selected.map (·.1.toUInt64)) aggregates ∧
    -- Property established by this step.
    (∀ aggregate ∈ aggregates, aggregate.data = data) ∧
    -- Property established by this step.
    aggregates.map (·.aggregationBits.bits) = selected.map (fun pair =>
      Array.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) := by
  have described : List.Forall₂ (fun pair aggregate =>
      getCommitteeIndices (aggregate.committeeBits (Nat.le_trans (by decide) pq)) =
        [pair.1.toUInt64] ∧
      aggregate.data = data ∧
      aggregate.aggregationBits.bits =
        Array.ofFn (fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)))
      selected aggregates := by
    refine ((List.forall₂_and_left _ _).mpr ⟨good, made⟩).imp fun pair aggregate facts => ?_
    obtain ⟨committeeOk, built⟩ := facts
    obtain ⟨committee, otherOk, named, sameData, bits⟩ := honestAttestation_pq_spec pq built
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    exact ⟨named, sameData, bits⟩
  refine ⟨List.forall₂_map_left_iff.mpr (described.imp fun _ _ facts => facts.1),
    fun aggregate member => ?_, ?_⟩
  · obtain ⟨pair, -, facts⟩ := exists_mem_of_forall₂ described.flip member
    exact facts.2.1
  · have same : List.Forall₂ (· = ·) (aggregates.map (·.aggregationBits.bits))
        (selected.map (fun pair =>
          Array.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest))) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact described.flip.imp fun _ _ facts => facts.2.2
    rwa [List.forall₂_eq_eq_eq] at same

/-- BLS-free PQ existence of an honest slot aggregate. -/
private theorem honestSlotAggregate_pq_exists_ok {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (valid : config.CommitteeCountsValid preset) (pq : .pq ≤ fork)
    -- Hypothesis for this step.
    (positive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    -- Hypothesis for this step.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- Hypothesis for this step.
    (fits : (committees.map Array.size).sum ≤ maxAttesters preset fork)
    -- Hypothesis for this step.
    (someHonest : ∃ committee ∈ committees, honestSigners honest committee ≠ []) :
    -- Property established by this step.
    ∃ attestation,
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation := by
  have countBelow := toNat_getCommitteeCountPerSlot_le valid state
    (computeEpochAtSlot preset data.slot)
    (by simpa only [maxCommitteesPerSlot, pq, ↓reduceIte] using positive)
  obtain ⟨selected, covered, good, -, ordered, flat, sub⟩ :=
    selected_exists_pq (honest := honest) committeesOk
  have within : ∀ pair ∈ selected, pair.2 ∈ committees := fun pair member =>
    sub.subset (List.mem_map_of_mem member)
  have sized : ∀ pair ∈ selected, pair.2.size ≤ (committees.map Array.size).sum :=
    fun pair member => List.le_sum_of_mem (List.mem_map_of_mem (within pair member))
  obtain ⟨aggregates, aggregatesOk⟩ := mapM_exists_ok
    (f := honestAttestation config state honest key prover xmssKey xmssLeaf data)
    (xs := selected.map (·.1.toUInt64))
    fun committeeIndex member => by
      obtain ⟨pair, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨below, committeeOk, someSigner⟩ := good pair kept
      exact honestAttestation_pq_exists_ok pq committeeOk ((sized pair kept).trans fits)
        (Uint64.toUInt64_lt_of_lt (Nat.lt_of_lt_of_le below countBelow)) someSigner
  have made := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp aggregatesOk)
  obtain ⟨named, -, bitsEq⟩ :=
    honestAttestations_pq_spec pq (fun pair member => (good pair member).2.1) made
  have someSelected : selected ≠ [] := by
    obtain ⟨committee, member, someSigner⟩ := someHonest
    obtain ⟨signer, signerMember⟩ := List.exists_mem_of_ne_nil _ someSigner
    intro empty
    have joinedMember : signer ∈ committees.flatMap (honestSigners honest) :=
      List.mem_flatMap.mpr ⟨committee, member, signerMember⟩
    rw [← flat, empty] at joinedMember
    simp at joinedMember
  have nonempty : aggregates ≠ [] := by
    intro empty
    subst empty
    exact someSelected (List.forall₂_nil_right_iff.mp made)
  have bitsFit : ((aggregates.map (·.aggregationBits.bits)).foldl (· ++ ·) #[]).size ≤
      maxAttesters preset fork := by
    have total : ((selected.map (·.2)).map Array.size).sum ≤ (committees.map Array.size).sum :=
      (sub.map Array.size).sum_le_sum fun _ _ => Nat.zero_le _
    rw [← Array.length_toList, bitsEq, foldl_append_toList]
    simp only [List.nil_append, List.length_flatMap, Array.toList_ofFn, List.length_ofFn]
    simpa [List.map_map, Function.comp_def] using total.trans fits
  obtain ⟨attestation, joinedOk⟩ :=
    computeOnChainAggregate_pq_exists_ok pq named ordered nonempty bitsFit
  refine ⟨attestation, ?_⟩
  unfold honestSlotAggregate
  rw [covered, mapError_ok_bind, aggregatesOk, mapError_ok_bind, joinedOk]
  rfl

/-- BLS-free PQ specification of an honest slot aggregate. -/
private theorem honestSlotAggregate_pq_spec {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    {attestation : Attestation preset fork}
    -- Hypothesis for this step.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- Hypothesis for this step.
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation) :
    -- Property established by this step.
    attestation.data = data ∧
      -- Property established by this step.
      ∃ selected : List (Nat × Array ValidatorIndex),
      (∀ pair ∈ selected,
        pair.1 < (getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2 ∧
        honestSigners honest pair.2 ≠ []) ∧
      -- Property established by this step.
      selected.flatMap (fun pair => honestSigners honest pair.2) =
        committees.flatMap (honestSigners honest) ∧
      -- Property established by this step.
      getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) =
        selected.map (·.1.toUInt64) ∧
      -- Property established by this step.
      attestation.aggregationBits.bits.toList = selected.flatMap (fun pair =>
        List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest)) ∧
      -- Property established by this step.
      (∃ indices, getAttestingIndices config state attestation = .ok indices ∧
        ∀ index, index ∈ indices ↔ index ∈ committees.flatMap (honestSigners honest)) ∧
      -- Property established by this step.
      selected ≠ [] ∧
      -- Property established by this step.
      honestCommittees config state honest data.slot = .ok (selected.map (·.1.toUInt64)) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨selected, covered, good, increasing, ordered, flat, -⟩ :=
    selected_exists_pq (honest := honest) committeesOk
  unfold honestSlotAggregate at built
  obtain ⟨keys, keysOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff, covered, Except.ok.injEq] at keysOk
  subst keysOk
  obtain ⟨aggregates, aggregatesOk, built⟩ := bind_ok_iff.mp built
  obtain ⟨onChain, onChainOk, built⟩ := bind_ok_iff.mp built
  cases onChain with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at built
  | some onChain =>
  simp only [pure, Except.pure, Except.ok.injEq] at built
  rw [built] at onChainOk
  have made := List.forall₂_map_left_iff.mp
    (List.mapM_eq_ok_iff_forall₂.mp (mapError_ok_iff.mp aggregatesOk))
  obtain ⟨named, datas, bitsEq⟩ :=
    honestAttestations_pq_spec pq (fun pair member => (good pair member).2.1) made
  obtain ⟨bitsOf, ⟨first, firstMember, dataOf⟩, committeeBitsOf⟩ :=
    computeOnChainAggregate_pq_of_ordered pq named ordered onChainOk
  have sameData : attestation.data = data := dataOf.trans (datas first firstMember)
  have split : attestation.aggregationBits.bits.toList = [] ++ selected.flatMap fun pair =>
      List.ofFn fun seat : Fin pair.2.size => decide (pair.2[seat] ∈ honest) := by
    rw [bitsOf, bitsEq, foldl_append_toList]
    simp
  have inside : ∀ position ∈ selected.map (·.1),
      position < (maxCommitteesPerSlot preset fork).toNat := by
    intro position member
    obtain ⟨pair, kept, rfl⟩ := List.mem_map.mp member
    obtain ⟨aggregate, -, one⟩ := exists_mem_of_forall₂ named
      (List.mem_map_of_mem (f := fun pair : Nat × Array ValidatorIndex => pair.1.toUInt64) kept)
    have below := lt_of_mem_getCommitteeIndices (one ▸ List.mem_singleton_self _)
    rwa [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans (good pair kept).1 (UInt64.toNat_lt _))] at below
  have indices : getCommitteeIndices (attestation.committeeBits electra) =
      selected.map (·.1.toUInt64) := by
    rw [committeeBitsOf]
    have same : selected.map (·.1.toUInt64) = (selected.map (·.1)).map Nat.toUInt64 := by
      rw [List.map_map]
      rfl
    rw [same]
    exact getCommitteeIndices_ofFn_contains_pq increasing inside
  have nonempty : selected ≠ [] := fun empty => by
    subst empty
    rw [List.forall₂_nil_left_iff.mp made] at firstMember
    cases firstMember
  refine ⟨sameData, selected, good, flat, indices, by rw [split, List.nil_append], ?_, nonempty,
    covered⟩
  rcases selected with _ | ⟨pair, rest⟩
  · cases nonempty rfl
  obtain ⟨signer, signerMem⟩ :=
    List.exists_mem_of_ne_nil _ (good pair List.mem_cons_self).2.2
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee (good pair List.mem_cons_self).2.1
      (Array.size_pos_of_mem (mem_honestSigners.mp signerMem).1)
  obtain ⟨attesters, attestersOk, members⟩ := committeesAttestersOf_honest_pq shuffleOk
    (pair :: rest) (fun pair member => (good pair member).2.1) split
  refine ⟨sortedSet attesters, ?_, fun index => ?_⟩
  · rw [getAttestingIndices_of_attesterShuffle (sameData ▸ shuffleOk)]
    unfold attestingIndicesOf
    rw [dite_eq_left electra, indices, sameData]
    simp only [List.length_nil] at attestersOk
    simp only [attestersOk, bind, Except.bind, pure, Except.pure]
  · rw [mem_sortedSet, members, ← flat, List.mem_flatMap]

/-- BLS-free PQ signers of an honest slot aggregate. -/
private theorem honestSlotAggregate_pq_signers {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {attestation : Attestation preset fork}
    -- Hypothesis for this step.
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation) :
    -- Property established by this step.
    attestation.data = data ∧ ∀ indices, getAttestingIndices config state attestation =
      .ok indices →
      ∀ index ∈ indices, index ∈ honest ∧ ∃ committeeIndex committee,
        committeeIndex < getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset data.slot) ∧
        -- Property established by this step.
        getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
        -- Property established by this step.
        index ∈ committee := by
  obtain ⟨committees, committeesOk⟩ :=
    committees_of_honestSlotAggregate (Nat.le_trans (by decide) pq) built
  obtain ⟨sameData, selected, good, flat, -, -, ⟨found, computed, membersAll⟩, -⟩ :=
    honestSlotAggregate_pq_spec pq committeesOk built
  refine ⟨sameData, fun indices indicesOk index member => ?_⟩
  rw [computed, Except.ok.injEq] at indicesOk
  subst indicesOk
  have signer := (membersAll index).mp member
  rw [← flat, List.mem_flatMap] at signer
  obtain ⟨pair, kept, signer⟩ := signer
  obtain ⟨below, committeeOk, -⟩ := good pair kept
  obtain ⟨seated, honestMember⟩ := mem_honestSigners.mp signer
  exact ⟨honestMember, pair.1.toUInt64, pair.2, Uint64.toUInt64_lt_of_lt below, committeeOk, seated⟩

/-- BLS-free PQ `getAttestationStatements` for an honest slot aggregate. -/
private theorem getAttestationStatements_honestSlotAggregate_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {attestation : Attestation preset fork}
    -- Hypothesis for this step.
    (registered : ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator, getValidator state index = .ok validator)
    -- Hypothesis for this step.
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation) :
    -- Property established by this step.
    ∃ (selected : List (Nat × Array ValidatorIndex)) (domain : Domain) (root : Root)
      (statements : List XMSSAggregateStatement),
      honestCommittees config state honest data.slot = .ok (selected.map (·.1.toUInt64)) ∧
      -- Property established by this step.
      (∀ pair ∈ selected,
        pair.1 <
          (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2) ∧
      -- Property established by this step.
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      -- Property established by this step.
      computeSigningRoot data domain = .ok root ∧
      -- Property established by this step.
      getAttestationStatements config state pq attestation = .ok statements.toArray ∧
      -- Property established by this step.
      List.Forall₂ (fun pair statement => statement.message = padToMessage root ∧
          List.Forall₂ (fun index pubkey => ∃ validator,
              getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
            (pair.2.toList.filter (· ∈ honest)) statement.pubkeys.toList)
        selected statements := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra built
  obtain ⟨sameData, selected, good, -, indices, split, -, nonempty, covered⟩ :=
    honestSlotAggregate_pq_spec pq committeesOk built
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨signer, signerMem⟩ :=
    List.exists_mem_of_ne_nil _ (good first List.mem_cons_self).2.2
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee (good first List.mem_cons_self).2.1
      (Array.size_pos_of_mem (mem_honestSigners.mp signerMem).1)
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ := computeSigningRoot_total data (AlwaysSized.sized _) domain
  have groups := committeesAttesterGroupsOf_honest_pq shuffleOk (first :: rest)
    (fun pair member => (good pair member).2.1) (before := []) (by rw [split, List.nil_append])
  rw [getAttestationStatements_of_attesterShuffle pq (by rw [sameData]; exact shuffleOk)]
  unfold attestationStatementsOf
  rw [indices, sameData]
  simp only [List.length_nil] at groups
  simp only [liftAccessor, liftSsz, domained, rooted, groups, Except.mapError, bind, Except.bind]
  have eachOk : ∀ pair ∈ first :: rest,
      ∃ statement : XMSSAggregateStatement,
        (do
          let pubkeys ← (pair.2.toList.filter (· ∈ honest)).toArray.mapM fun index => do
            let validator ← liftAccessor (getValidator state index)
            return validator.xmssPubkey
          return ({ pubkeys, message := padToMessage root } : XMSSAggregateStatement)) =
          .ok statement ∧
        statement.message = padToMessage root ∧
        List.Forall₂ (fun index pubkey => ∃ validator,
            getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
          (pair.2.toList.filter (· ∈ honest)) statement.pubkeys.toList := by
    intro pair member
    have each : ∀ index ∈ pair.2.toList.filter (· ∈ honest), ∃ validator,
        getValidator state index = .ok validator :=
      fun index listed => registered pair.1.toUInt64 pair.2
        (Uint64.toUInt64_lt_of_lt (good pair member).1) (good pair member).2.1 index
        (Array.mem_toList_iff.mp (List.mem_filter.mp listed).1)
        (by simpa using (List.mem_filter.mp listed).2)
    obtain ⟨pubkeysList, mapped⟩ := mapM_exists_ok (xs := pair.2.toList.filter (· ∈ honest))
      (f := fun index => do
        let validator ← liftAccessor (getValidator state index)
        return validator.xmssPubkey)
      fun index listed => by
        obtain ⟨validator, found⟩ := each index listed
        exact ⟨validator.xmssPubkey, by simp [liftAccessor, found, Except.mapError]⟩
    have arrMapped : (pair.2.toList.filter (· ∈ honest)).toArray.mapM
        (fun index => do
          let validator ← liftAccessor (getValidator state index)
          return validator.xmssPubkey) = .ok pubkeysList.toArray := by
      rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapped]
      rfl
    refine ⟨{ pubkeys := pubkeysList.toArray, message := padToMessage root }, by
      rw [arrMapped]; rfl, rfl, ?_⟩
    have pairs := List.mapM_eq_ok_iff_forall₂.mp mapped
    refine forall₂_imp_of_mem pairs fun index pubkey listed read => ?_
    obtain ⟨validator, found⟩ := each index listed
    simp only [liftAccessor, found, Except.mapError, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at read
    exact ⟨validator, found, read⟩
  obtain ⟨statements, mapped⟩ := mapM_exists_ok
    (xs := (first :: rest).map fun pair => pair.2.toList.filter (· ∈ honest))
    (f := fun group => do
      let pubkeys ← group.toArray.mapM fun index => do
        let validator ← liftAccessor (getValidator state index)
        return validator.xmssPubkey
      return ({ pubkeys, message := padToMessage root } : XMSSAggregateStatement))
    fun group member => by
      obtain ⟨pair, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨st, stOk, -⟩ := eachOk pair listed
      exact ⟨st, stOk⟩
  have arrOk : ((first :: rest).map fun pair => pair.2.toList.filter (· ∈ honest)).toArray.mapM
      (fun group => do
        let pubkeys ← group.toArray.mapM fun index => do
          let validator ← liftAccessor (getValidator state index)
          return validator.xmssPubkey
        return ({ pubkeys, message := padToMessage root } : XMSSAggregateStatement)) =
      .ok statements.toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapped]
    rfl
  refine ⟨first :: rest, domain, root, statements, covered,
    fun pair member => ⟨(good pair member).1, (good pair member).2.1⟩, rfl, rooted, arrOk, ?_⟩
  have pairs := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp mapped)
  refine forall₂_imp_of_mem pairs fun pair st listed read => ?_
  obtain ⟨st', st'Ok, msg, ks⟩ := eachOk pair listed
  rw [read, Except.ok.injEq] at st'Ok
  exact st'Ok ▸ ⟨msg, ks⟩

/-- Two lists of keys held by validators at the same indices agree. -/
private theorem eq_of_forall₂_xmssPubkey_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} {indices : List ValidatorIndex} :
    -- Property established by this step.
    ∀ {first second : List XMSSPubkey},
      List.Forall₂ (fun index pubkey => ∃ validator,
        getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey) indices first →
      List.Forall₂ (fun index pubkey => ∃ validator,
        getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey) indices second →
      first = second := by
  induction indices with
  | nil =>
    intro first second one two
    rw [List.forall₂_nil_left_iff.mp one, List.forall₂_nil_left_iff.mp two]
  | cons index rest ih =>
    intro first second one two
    cases one with
    | cons headOne tailOne =>
    cases two with
    | cons headTwo tailTwo =>
    obtain ⟨validator, found, rfl⟩ := headOne
    obtain ⟨other, otherFound, rfl⟩ := headTwo
    rw [found, Except.ok.injEq] at otherFound
    rw [otherFound, ih tailOne tailTwo]

/-- BLS-free PQ `honestSlotProofs_spec`. -/
private theorem honestSlotProofs_pq_spec {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {checks : XMSSChecks}
    {data : AttestationData} {attestation : Attestation preset fork}
    {proofs : List (AttestationProof preset)}
    -- Hypothesis for this step.
    (keyPairs : ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks)
    -- Hypothesis for this step.
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation)
    -- Hypothesis for this step.
    (proven : honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data =
      .ok proofs) :
    -- Property established by this step.
    ∃ parts : List (Array XMSSAggregateStatement × AttestationProof preset),
      getAttestationStatements config state pq attestation =
        .ok (parts.flatMap (·.1.toList)).toArray ∧
      -- Property established by this step.
      (∀ part ∈ parts, checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
      -- Property established by this step.
      parts.map (·.2) = proofs := by
  obtain ⟨selected, domain, root, statements, covered, good, domained, rooted, stated, related⟩ :=
    getAttestationStatements_honestSlotAggregate_pq pq
      (fun committeeIndex committee below committeeOk index member honestIndex =>
        (keyPairs committeeIndex committee below committeeOk index member honestIndex).imp
          fun _ found => found.1) built
  unfold honestSlotProofs at proven
  rw [covered, mapError_ok_bind, mapError_ok_iff] at proven
  have made := List.forall₂_map_left_iff.mp (List.mapM_eq_ok_iff_forall₂.mp proven)
  have aux : ∀ {sel : List (Nat × Array ValidatorIndex)} {sts : List XMSSAggregateStatement}
      {pfs : List (AttestationProof preset)},
      (∀ pair ∈ sel,
        pair.1 <
          (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat ∧
        getBeaconCommittee config state data.slot pair.1.toUInt64 = .ok pair.2) →
      List.Forall₂ (fun pair statement => statement.message = padToMessage root ∧
          List.Forall₂ (fun index pubkey => ∃ validator,
              getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
            (pair.2.toList.filter (· ∈ honest)) statement.pubkeys.toList) sel sts →
      List.Forall₂ (fun pair proof => honestAttestationProof pq config state honest key prover
          xmssKey xmssLeaf aggregator data pair.1.toUInt64 = .ok proof) sel pfs →
      ∃ parts : List (Array XMSSAggregateStatement × AttestationProof preset),
        parts.flatMap (·.1.toList) = sts ∧
        (∀ part ∈ parts, checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
        parts.map (·.2) = pfs := by
    intro sel
    induction sel with
    | nil =>
      intro sts pfs _ rel mk
      rw [List.forall₂_nil_left_iff.mp rel, List.forall₂_nil_left_iff.mp mk]
      exact ⟨[], rfl, nofun, rfl⟩
    | cons pair rest ih =>
      intro sts pfs gd rel mk
      cases rel with
      | cons hdRel tlRel =>
      cases mk with
      | cons hdMk tlMk =>
      rename_i statement statements proof proofs
      obtain ⟨parts, flat, verified, proved⟩ :=
        ih (fun other member => gd other (List.mem_cons_of_mem _ member)) tlRel tlMk
      obtain ⟨committee, domain', root', statement', committeeOk, domained', rooted', message',
        keys', verifies, -⟩ := honestAttestationProof_spec pq
          (fun committee => keyPairs _ committee
            (Uint64.toUInt64_lt_of_lt (gd pair List.mem_cons_self).1)) proves hdMk
      rw [(gd pair List.mem_cons_self).2, Except.ok.injEq] at committeeOk
      subst committeeOk
      rw [domained, Except.ok.injEq] at domained'
      subst domained'
      rw [rooted, Except.ok.injEq] at rooted'
      subst rooted'
      have same : statement' = statement := by
        obtain ⟨pubkeys', messageOf'⟩ := statement'
        obtain ⟨pubkeys, messageOf⟩ := statement
        have keysEq := eq_of_forall₂_xmssPubkey_pq keys' hdRel.2
        have hdMsg : messageOf = padToMessage root := hdRel.1
        simp only at message' keysEq
        rw [Array.toList_inj.mp keysEq, hdMsg, message']
      subst same
      refine ⟨(#[statement'], proof) :: parts, by simp [flat], fun part member => ?_,
        by rw [List.map_cons, proved]⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact verifies
      · exact verified part member
  obtain ⟨parts, flat, verified, proved⟩ := aux good related made
  exact ⟨parts, by rw [stated, flat], verified, proved⟩

/-- From PQ, the statements of a block are those of its attestations, one after another. -/
private theorem getBlockStatements_eq_of_forall₂_pq {preset : Preset} {fork : Fork}
    {config : Config} (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {groups : List (Array XMSSAggregateStatement)}
    (stated : List.Forall₂ (fun attestation statements =>
      getAttestationStatements config state pq attestation = .ok statements)
        body.attestations.data.toList groups) :
    getBlockStatements config state body pq = .ok (groups.flatMap (·.toList)).toArray := by
  unfold getBlockStatements
  rw [← Array.foldlM_toList]
  suffices folded : ∀ (start : Array XMSSAggregateStatement)
      {attestations : List (Attestation preset fork)}
      {groups : List (Array XMSSAggregateStatement)},
      List.Forall₂ (fun attestation statements =>
        getAttestationStatements config state pq attestation = .ok statements)
          attestations groups →
      attestations.foldlM (fun statements attestation => do
          return statements ++ (← getAttestationStatements config state pq attestation)) start =
        .ok (start ++ (groups.flatMap (·.toList)).toArray) by
    simpa using folded #[] stated
  intro start attestations groups stated
  induction stated generalizing start with
  | nil => simp; rfl
  | @cons attestation statements rest restGroups head tail ih =>
    simp only [bind, Except.bind, pure, Except.pure] at ih
    simp only [List.foldlM_cons, head, bind, Except.bind, pure, Except.pure, ih]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- BLS-free PQ `processStark` over honest slot aggregates. -/
private theorem processStark_of_honestSlotAggregates_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} (pq : .pq ≤ fork) {checks : SignatureChecks}
    {state other : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator merger : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {body : BeaconBlockBody preset fork} {datas : List AttestationData}
    {proofs : List (List (AttestationProof preset))}
    (proves : aggregator.ProveCompleteOn checks.xmss) (merges : merger.MergeSoundOn checks.xmss)
    -- Hypothesis for this step.
    (keyPairs : ∀ data ∈ datas, ∀ committeeIndex committee, committeeIndex <
        getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    -- Hypothesis for this step.
    (built : List.Forall₂ (fun data attestation => honestSlotAggregate (Nat.le_trans (by decide) pq)
      config state honest key prover xmssKey xmssLeaf data = .ok attestation)
      datas body.attestations.data.toList)
    -- Hypothesis for this step.
    (aggregated : List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key
      prover xmssKey xmssLeaf aggregator data = .ok slotProofs) datas proofs)
    -- Hypothesis for this step.
    (same : getBlockStatements config other body pq = getBlockStatements config state body pq)
    -- Hypothesis for this step.
    (merged : getBlockProof merger proofs.flatten.toArray = .ok (body.proof pq)) :
    -- Property established by this step.
    processStark config checks other body pq = .ok () := by
  have groupsAux : ∀ {ds : List AttestationData} {atts : List (Attestation preset fork)}
      {pfs : List (List (AttestationProof preset))},
      (∀ data ∈ ds, ∀ committeeIndex committee, committeeIndex <
          getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
        getBeaconCommittee config state data.slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root,
            checks.xmss.verify validator.xmssPubkey root
              (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true) →
      List.Forall₂ (fun data attestation => honestSlotAggregate (Nat.le_trans (by decide) pq)
        config state honest key prover xmssKey xmssLeaf data = .ok attestation) ds atts →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key prover
        xmssKey xmssLeaf aggregator data = .ok slotProofs) ds pfs →
      ∃ groups : List (List (Array XMSSAggregateStatement × AttestationProof preset)),
        List.Forall₂ (fun attestation group =>
          getAttestationStatements config state pq attestation =
            .ok (group.flatMap (·.1.toList)).toArray) atts groups ∧
        (∀ group ∈ groups, ∀ part ∈ group,
          checks.xmss.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
        (∀ group ∈ groups, group ≠ []) ∧
        (groups.map (·.map (·.2))).flatten = pfs.flatten := by
    intro ds
    induction ds with
    | nil =>
      intro atts pfs _ b p
      rw [List.forall₂_nil_left_iff.mp b, List.forall₂_nil_left_iff.mp p]
      exact ⟨[], .nil, nofun, nofun, rfl⟩
    | cons data rest ih =>
      intro atts pfs kp b p
      cases b with
      | cons made bRest =>
      cases p with
      | cons proofsMade pRest =>
      rename_i attestation attestations slotProofs proofs
      obtain ⟨groups, stated, verified, filled, proved⟩ :=
        ih (fun other listed => kp other (List.mem_cons_of_mem _ listed)) bRest pRest
      obtain ⟨parts, statementsOf, verifies, partsProofs⟩ :=
        honestSlotProofs_pq_spec pq (kp data List.mem_cons_self) proves made proofsMade
      refine ⟨parts :: groups, .cons statementsOf stated, fun group member => ?_,
        fun group member => ?_, by simp [proved, partsProofs]⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact verifies
        · exact verified group member
      · rcases List.mem_cons.mp member with rfl | member
        · rintro rfl
          have emptySlot : slotProofs = [] := by simpa using partsProofs.symm
          subst emptySlot
          unfold honestSlotProofs at proofsMade
          unfold honestSlotAggregate at made
          obtain ⟨committees, committeesOk, proven'⟩ := bind_ok_iff.mp proofsMade
          have none := List.forall₂_nil_right_iff.mp
            (List.mapM_eq_ok_iff_forall₂.mp (mapError_ok_iff.mp proven'))
          subst none
          rw [committeesOk] at made
          simp [computeOnChainAggregate, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
            Except.mapError, pure, Except.pure] at made
        · exact filled group member
  obtain ⟨groups, stated, proved, filled, proofsOf⟩ := groupsAux keyPairs built aggregated
  have merged' : getBlockProof merger (groups.map (·.map (·.2))).flatten.toArray =
      .ok (body.proof pq) := by
    rw [proofsOf]
    exact merged
  have statementsEq : getBlockStatements config state body pq =
      .ok (groups.flatten.flatMap (·.1.toList)).toArray := by
    rw [getBlockStatements_eq_of_forall₂_pq pq (List.forall₂_map_right_iff.mpr stated)]
    congr 1
    apply Array.toList_inj.mp
    clear stated proved merged merged' same filled proofsOf
    induction groups with
    | nil => rfl
    | cons group rest ih => simpa using congrArg (group.flatMap (·.1.toList) ++ ·) ih
  refine processStark_ok_of_getBlockProof pq merges groups.flatten.toArray
    (fun part member => ?_) ?_ ?_ ?_
  · obtain ⟨group, listed, inside⟩ := List.mem_flatten.mp (List.mem_toArray.mp member)
    exact proved group listed part inside
  · rw [← Array.length_toList, stated.length_eq, List.size_toArray, List.length_eq_zero_iff,
      List.length_eq_zero_iff, List.flatten_eq_nil_iff]
    exact ⟨fun none => by simp [none], fun empty => List.eq_nil_iff_forall_not_mem.mpr
      fun group member => filled group member (empty group member)⟩
  · rw [same, statementsEq]
    congr 1
    apply Array.toList_inj.mp
    simp only [Array.toList_flatMap]
  · rw [← merged']
    congr 1
    simp [List.map_flatten]

/-- BLS-free PQ `processAttestation` on one honest slot aggregate. -/
private theorem processAttestation_honestSlotAggregate_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} {checks : SignatureChecks} {state : BeaconState preset fork}
    -- Hypothesis for this step.
    {budget scoreBound : Nat} (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committees : List (Array ValidatorIndex)}
    {attestation : Attestation preset fork} (parentSlot : Slot)
    (roots : preset.RootsReachPreviousEpoch)
    -- Hypothesis for this step.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis for this step.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Hypothesis for this step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    (paid : PaymentRoom state)
    -- Hypothesis for this step.
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Hypothesis for this step.
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- Hypothesis for this step.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Hypothesis for this step.
    (past : data.slot.toNat < state.slot.toNat)
    -- Hypothesis for this step.
    (earlyPq : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Hypothesis for this step.
    (indexed : data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- Hypothesis for this step.
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees)
    -- Hypothesis for this step.
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Hypothesis for this step.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- Hypothesis for this step.
    (built : honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover
      xmssKey xmssLeaf data = .ok attestation) :
    -- Property established by this step.
    ∃ after, processAttestation config checks state parentSlot attestation = .ok after ∧
      -- Property established by this step.
      (getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committee ∈ committees, ∀ index ∈ committee, index ∈ honest →
          TargetFlagAt (recentParticipation after (Nat.le_trans (by decide) pq)
            (data.target.epoch == getCurrentEpoch state)) index.toNat) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_ge pq
  obtain ⟨sameData, selected, good, flat, indices, split, ⟨found, computed, membersAll⟩, -⟩ :=
    honestSlotAggregate_pq_spec pq committeesOk built
  have committeesChecked : checkAttestationCommittees config state attestation = .ok () := by
    have size := attestationCommitteesSize_honest_pq holds.within (sameData ▸ slotEpoch) selected
      (sameData ▸ good) (bits := attestation.aggregationBits.bits) (before := [])
      (split.trans (List.nil_append _).symm)
    rw [sameData, List.length_nil] at size
    refine (checkAttestationCommittees_eq_ok_iff_of_electra electra).mpr ⟨?_, ?_⟩
    · have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
      rw [sameData]
      simp only [gloas, ↓reduceIte]
      exact indexed.1
    · rw [indices, sameData]
      exact size
  have deadline : fork < .dencun →
      state.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := fun dencun =>
    absurd (Nat.le_trans (by decide : Fork.dencun ≤ .pq) pq) (Nat.not_le_of_lt dencun)
  subst sameData
  obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok (checks := checks)
    altair parentSlot roots (fun _ => gloasRoots) slotRoom increment
    scaled holds participation room recent slotEpoch past
    (fun before => absurd before notBefore) (fun _ => earlyPq) deadline committeesChecked
    source (fun _ => indexed.2) paid (fun before => absurd before notBefore)
    (fun _ => ⟨found, computed⟩) proposer
  refine ⟨after, processed, fun rooted committee member index seated honestMember =>
    flags _ computed rooted index ((membersAll index).mpr ?_)⟩
  exact List.mem_flatMap.mpr ⟨committee, member, mem_honestSigners.mpr ⟨seated, honestMember⟩⟩

/-- From Altair, one attestation step writes only balances, participation flags, and payments. -/
private theorem processAttestation_shape {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {parentSlot : Slot} {state after : BeaconState preset fork}
    {attestation : Attestation preset fork} (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  obtain ⟨inside, -, raised⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
  rw [run.result_writes, raised]
  simp only [setEpochParticipation_eq]
  exact ⟨_, _, _, _, rfl⟩

/-- From Altair, folding attestation steps writes only balances, flags, and payments. -/
private theorem foldlM_processAttestation_shape {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {checks : SignatureChecks} {parentSlot : Slot} {state after : BeaconState preset fork}
    -- Hypothesis for this step.
    {attestations : List (Attestation preset fork)} (altair : .altair ≤ fork)
    -- Hypothesis for this step.
    (computed : attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after) :
    -- Property established by this step.
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  refine foldlM_ok_invariant (fun now : BeaconState preset fork =>
    ∃ balances previous current payments, now = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments }) ?_
    ⟨state.balances, state.previousEpochParticipation, state.currentEpochParticipation,
      state.builderPendingPayments, rfl⟩
    computed
  rintro _ _ _ ⟨_, _, _, _, rfl⟩ ok
  obtain ⟨balances, previous, current, payments, rfl⟩ := processAttestation_shape altair ok
  exact ⟨balances, previous, current, payments, rfl⟩

/-- Writing one entry of a list raises a zipped sum by at most that entry's raise. -/
private theorem sum_zipWith_set_le_pq {α β : Type} (f : α → β → Nat) (value : β) (raise : Nat) :
    ∀ (first : List α) (second : List β) (index : Nat),
      (∀ a (inside : index < second.length), f a value ≤ f a second[index] + raise) →
      (first.zipWith f (second.set index value)).sum ≤ (first.zipWith f second).sum + raise
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: _, _ :: _, 0, bounded => by
    have := bounded a (by simp)
    simp only [List.set_cons_zero, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_zero] at this ⊢
    omega
  | _ :: first, _ :: second, index + 1, bounded => by
    have := sum_zipWith_set_le_pq f value raise first second index fun a inside =>
      bounded a (by simpa using inside)
    simp only [List.set_cons_succ, List.zipWith_cons_cons, List.sum_cons]
    omega

/-- Raising one balance raises `stakeSum` by at most `delta`. -/
private theorem stakeSum_increaseBalance_le_pq {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    stakeSum after ≤ stakeSum state + delta.toNat := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  unfold stakeSum
  simp only [BeaconState.putBalance, Array.toList_set]
  refine sum_zipWith_set_le_pq _ _ _ _ _ _ fun validator _ => ?_
  rw [Uint64.toNat_add_of_lt fits]
  simp only [Array.getElem_toList]
  omega

/-- One attestation step spends at most one reward share of the budget and keeps shape. -/
private theorem processAttestation_budgetStep_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {checks : SignatureChecks} {budget scoreBound spent rest : Nat} {parentSlot : Slot}
    {attestation : Attestation preset fork} {state first middle : BeaconState preset fork}
    -- Hypothesis for this step.
    (altair : .altair ≤ fork) (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Hypothesis for this step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (positive : 0 < state.validators.data.size) (validators : first.validators = state.validators)
    (holds : WithinBudget (budget + spent * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448)) scoreBound first)
    (participation : ParticipationMatches first)
    -- Hypothesis for this step.
    (room : budget + (spent + (rest + 1)) * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Hypothesis for this step.
    (processed : processAttestation config checks first parentSlot attestation = .ok middle) :
    -- Property established by this step.
    middle.validators = state.validators ∧
      -- Property established by this step.
      WithinBudget (budget + (spent + 1) * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448)) scoreBound middle ∧
      -- Property established by this step.
      ParticipationMatches middle ∧
      -- Property established by this step.
      ((∃ b p c pm, first = { state with
          balances := b, previousEpochParticipation := p,
          currentEpochParticipation := c, builderPendingPayments := pm }) →
        ∃ b p c pm, middle = { state with
          balances := b, previousEpochParticipation := p,
          currentEpochParticipation := c, builderPendingPayments := pm }) := by
  have ceilingLe : 64 * preset.baseRewardCeiling ≤
      state.validators.data.size * (64 * preset.baseRewardCeiling) :=
    Nat.le_mul_of_pos_left _ positive
  have spentLe : spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) ≤
      (spent + (rest + 1)) * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) :=
    Nat.mul_le_mul_right _ (by omega)
  have baseFits : preset.baseRewardCeiling < 2 ^ 64 := by omega
  have localRoom : budget + spent * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        first.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 := by
    rw [validators]
    omega
  rw [processAttestation_of_altair altair] at processed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps processed
  have inside := lt_size_of_getAttestingIndices run.attestersOk
  have counted := Nat.mul_le_mul_right (64 * preset.baseRewardCeiling)
    (length_le_of_toNat_nodup (getAttestingIndices_nodup run.attestersOk) inside)
  obtain ⟨other, otherOk, low, -⟩ := getTotalActiveBalance_exists_ok holds.within
    (Nat.lt_of_le_of_lt holds.effectiveBalanceSum_le (by omega))
  rw [run.totalOk, Except.ok.injEq] at otherOk
  subst otherOk
  have baseOk := getBaseReward_exists_le altair holds increment scaled baseFits low
  obtain ⟨previousSize, currentSize⟩ := participation altair
  have sized : (if (attestation.data.target.epoch == getCurrentEpoch first) = true then
      first.currentEpochParticipation altair
    else first.previousEpochParticipation altair).data.size = first.validators.data.size := by
    split <;> assumption
  obtain ⟨updated', numerator', folded', numeratorLe⟩ :=
    foldlM_addAttesterFlags_exists_ok (earned := run.earned) baseOk run.attesters _ 0 sized
      inside (by simp only [UInt64.toNat_zero]; omega)
  rw [run.foldedOk, Except.ok.injEq, Prod.mk.injEq] at folded'
  obtain ⟨rfl, rfl⟩ := folded'
  have updatedSized : run.updated.data.size = first.validators.data.size :=
    (foldlM_addAttesterFlags_zero run.foldedOk).1.trans sized
  have rewardLe : (run.numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT)).toNat ≤
      state.validators.data.size * (64 * preset.baseRewardCeiling) / 448 := by
    have denominator : ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
        PROPOSER_WEIGHT).toNat = 448 := by decide
    rw [validators] at counted
    rw [UInt64.toNat_div, denominator]
    exact Nat.div_le_div_right (by simp only [UInt64.toNat_zero] at numeratorLe; omega)
  have shareStep : (spent + 1) *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) =
      spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) / 448 :=
    Nat.succ_mul _ _
  have summed := stakeSum_increaseBalance_le_pq run.raisedOk
  obtain ⟨_, -, raisedEq⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
  have final := run.result_writes
  have sameStake : stakeSum (setEpochParticipation first
      (attestation.data.target.epoch == getCurrentEpoch first) run.updated) = stakeSum first := by
    simp only [setEpochParticipation_eq]
    rfl
  have raisedVals : run.raised.validators = state.validators := by
    rw [raisedEq]
    simp only [BeaconState.putBalance, setEpochParticipation_eq]
    exact validators
  have raisedHolds : WithinBudget (budget + (spent + 1) * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448)) scoreBound run.raised := by
    have funded := holds.funded
    have slashed := holds.slashed
    have matched := holds.matched
    have samePending : pendingDepositSum run.raised = pendingDepositSum first := by
      rw [raisedEq]
      simp only [pendingDepositSum, BeaconState.putBalance, setEpochParticipation_eq]
    have sameSlashed : slashedBalanceSum run.raised = slashedBalanceSum first := by
      rw [raisedEq]
      simp only [slashedBalanceSum, BeaconState.putBalance, setEpochParticipation_eq]
    have sameScored := holds.scored
    rw [← show run.raised.inactivityScores = first.inactivityScores by
      rw [raisedEq]; simp only [BeaconState.putBalance, setEpochParticipation_eq]] at sameScored
    have sameWithin : run.raised.RegistryWithinLimit := by
      rw [raisedEq]
      simpa only [BeaconState.RegistryWithinLimit, BeaconState.putBalance,
        setEpochParticipation_eq] using holds.within
    have sameMatched : BalancesMatch run.raised := by
      rw [raisedEq]
      simpa only [BalancesMatch, BeaconState.putBalance, setEpochParticipation_eq,
        Array.size_set] using matched
    have sameCapped : EffectiveBalancesCapped run.raised := by
      rw [raisedEq]
      simpa only [EffectiveBalancesCapped, BeaconState.putBalance,
        setEpochParticipation_eq] using holds.capped
    refine ⟨sameWithin, sameMatched, sameCapped, by omega, by omega, sameScored, fun electra => ?_⟩
    rw [raisedEq]
    simp only [BeaconState.putBalance, setEpochParticipation_eq]
    exact ⟨Nat.le_trans (holds.carried electra).1 (by omega),
      Nat.le_trans (holds.carried electra).2 (by omega)⟩
  have raisedPart : ParticipationMatches run.raised := by
    rw [raisedEq]
    intro altair'
    obtain ⟨pS, cS⟩ := participation altair'
    simp only [BeaconState.putBalance, setEpochParticipation_eq]
    cases (attestation.data.target.epoch == getCurrentEpoch first)
    · exact ⟨updatedSized, cS⟩
    · exact ⟨pS, updatedSized⟩
  refine ⟨by rw [final]; exact raisedVals,
    by rw [final]; exact ⟨raisedHolds.within, raisedHolds.matched, raisedHolds.capped,
      raisedHolds.funded, raisedHolds.slashed, raisedHolds.scored, raisedHolds.carried⟩,
    by rw [final]; exact raisedPart, ?_⟩
  rintro ⟨b, p, c, pm, rfl⟩
  rw [final, raisedEq]
  simp only [BeaconState.putBalance, setEpochParticipation_eq]
  exact ⟨_, _, _, _, rfl⟩

/-- BLS-free PQ `foldlM` of `processAttestation` over honest slot aggregates. -/
private theorem foldlM_processAttestation_honestSlotAggregate_pq {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} {checks : SignatureChecks} {budget scoreBound : Nat} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    -- Hypothesis for this step.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis for this step.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Hypothesis for this step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    -- Hypothesis for this step.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    {datas : List AttestationData}
    -- Hypothesis for this step.
    (room : budget + datas.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Hypothesis for this step.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- Hypothesis for this step.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Hypothesis for this step.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- Hypothesis for this step.
    (earlyPq : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Hypothesis for this step.
    (indexed : ∀ data ∈ datas,
      data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- Hypothesis for this step.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Hypothesis for this step.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    {attestations : List (Attestation preset fork)}
    -- Hypothesis for this step.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation) datas attestations) :
    -- Property established by this step.
    ∃ after, attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after ∧
      -- Property established by this step.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
          ∀ index ∈ committee, index ∈ honest →
            TargetFlagAt (recentParticipation after (Nat.le_trans (by decide) pq)
              (data.target.epoch == getCurrentEpoch state)) index.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have positive : 0 < state.validators.data.size := by
    obtain ⟨index, -, inside⟩ := proposer
    omega
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  have slotsPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have slotsFit : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by omega
  have initPaid : PaymentRoom state := paymentRoom_of_weight holds paymentRoom
  have foldAux : ∀ {items : List AttestationData} {atts : List (Attestation preset fork)},
      List.Forall₂ (fun data attestation =>
        ∀ (funds : Nat) (first : BeaconState preset fork),
          (∃ b p c pm, first = { state with
            balances := b, previousEpochParticipation := p,
            currentEpochParticipation := c, builderPendingPayments := pm }) →
          WithinBudget funds scoreBound first → ParticipationMatches first → PaymentRoom first →
          funds + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
          ∃ middle, processAttestation config checks first parentSlot attestation = .ok middle ∧
            (getBlockRoot state data.target.epoch = .ok data.target.root →
              ∀ committeeIndex committee,
                committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
                getBeaconCommittee config state data.slot committeeIndex = .ok committee →
                ∀ index ∈ committee, index ∈ honest →
                  TargetFlagAt (recentParticipation middle altair
                    (data.target.epoch == getCurrentEpoch state)) index.toNat)) items atts →
      ∀ (first : BeaconState preset fork) (spent : Nat),
        (∃ b p c pm, first = { state with
          balances := b, previousEpochParticipation := p,
          currentEpochParticipation := c, builderPendingPayments := pm }) →
        WithinBudget (budget + spent * (state.validators.data.size *
          (64 * preset.baseRewardCeiling) / 448)) scoreBound first →
        ParticipationMatches first → PaymentRoom first →
        budget + (spent + items.length) * (state.validators.data.size *
          (64 * preset.baseRewardCeiling) / 448) +
            state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
        ∃ after, atts.foldlM (processAttestation config checks · parentSlot ·) first = .ok after ∧
          ∀ data ∈ items, getBlockRoot state data.target.epoch = .ok data.target.root →
            ∀ committeeIndex committee,
              committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
              getBeaconCommittee config state data.slot committeeIndex = .ok committee →
              ∀ index ∈ committee, index ∈ honest →
                TargetFlagAt (recentParticipation after altair
                  (data.target.epoch == getCurrentEpoch state)) index.toNat := by
    intro items atts accepted
    induction accepted with
    | nil =>
      intro first _ _ _ _ _ _
      exact ⟨first, rfl, nofun⟩
    | @cons item att items atts head tail ih =>
      intro first spent shaped holdsF partF paidF roomF
      rw [List.length_cons] at roomF
      have spentLe : spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) ≤
          (spent + (items.length + 1)) *
            (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) :=
        Nat.mul_le_mul_right _ (by omega)
      have valsF : first.validators = state.validators := by
        obtain ⟨_, _, _, _, rfl⟩ := shaped
        rfl
      obtain ⟨middle, processed, flagged⟩ := head _ first shaped holdsF partF paidF (by omega)
      obtain ⟨-, raisedHolds, raisedPart, raisedShape⟩ :=
        processAttestation_budgetStep_pq altair increment scaled positive valsF holdsF partF
          roomF processed
      obtain ⟨after, folded, rest⟩ := ih middle (spent + 1) (raisedShape shaped) raisedHolds
        raisedPart (processAttestation_paymentRoom slotsPos slotsFit processed paidF)
        (by rw [show spent + 1 + items.length = spent + (items.length + 1) by omega]; exact roomF)
      refine ⟨after, by rw [List.foldlM_cons, processed]; exact folded, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · intro rooted committeeIndex committee below committeeOk index seated honestIndex
        exact foldlM_processAttestation_targetFlag altair _ _ folded
          (flagged rooted committeeIndex committee below committeeOk index seated honestIndex)
      · exact rest other member
  have eachAccepted : List.Forall₂ (fun data attestation =>
      ∀ (funds : Nat) (first : BeaconState preset fork),
        (∃ b p c pm, first = { state with
          balances := b, previousEpochParticipation := p,
          currentEpochParticipation := c, builderPendingPayments := pm }) →
        WithinBudget funds scoreBound first → ParticipationMatches first → PaymentRoom first →
        funds + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
        ∃ middle, processAttestation config checks first parentSlot attestation = .ok middle ∧
          (getBlockRoot state data.target.epoch = .ok data.target.root →
            ∀ committeeIndex committee,
              committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
              getBeaconCommittee config state data.slot committeeIndex = .ok committee →
              ∀ index ∈ committee, index ∈ honest →
                TargetFlagAt (recentParticipation middle altair
                  (data.target.epoch == getCurrentEpoch state))
                  index.toNat)) datas attestations := by
    refine forall₂_imp_of_mem built fun data attestation member made => ?_
    intro funds first shaped holdsF partF paidF roomF
    obtain ⟨b, p, c, pm, rfl⟩ := shaped
    obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra made
    have sameAgg : honestSlotAggregate electra config
        { state with
          balances := b, previousEpochParticipation := p,
          currentEpochParticipation := c, builderPendingPayments := pm }
        honest key prover xmssKey xmssLeaf data = .ok attestation := by
      have attEq : honestAttestation config
          { state with
            balances := b, previousEpochParticipation := p,
            currentEpochParticipation := c, builderPendingPayments := pm }
          honest key prover xmssKey xmssLeaf data =
          honestAttestation config state honest key prover xmssKey xmssLeaf data :=
        funext fun _ => honestAttestation_eq_of_committees rfl rfl rfl (fun _ => rfl)
      unfold honestSlotAggregate honestCommittees
      simp only [attEq]
      exact made
    obtain ⟨middle, processed, flagged⟩ :=
      processAttestation_honestSlotAggregate_pq (checks := checks)
      (state := { state with
        balances := b, previousEpochParticipation := p,
        currentEpochParticipation := c, builderPendingPayments := pm })
      pq parentSlot roots gloasRoots slotRoom increment scaled holdsF partF paidF roomF
      (recent data member) (slotEpoch data member) (past data member) (earlyPq data member)
      (indexed data member) committeesOk (source data member) proposer sameAgg
    refine ⟨middle, processed, fun rooted committeeIndex committee below committeeOk index seated
      honestIndex => ?_⟩
    have memC : committee ∈ committees :=
      mem_of_mapM_getBeaconCommittee committeesOk
        (by rw [← slotEpoch data member]; exact UInt64.lt_iff_toNat_lt.mp below) committeeOk
    exact flagged rooted committee memC index seated honestIndex
  exact foldAux eachAccepted state 0 ⟨state.balances, state.previousEpochParticipation,
    state.currentEpochParticipation, state.builderPendingPayments, rfl⟩ (by simpa using holds)
    participation initPaid (by simpa using room)

/-- Pending payment weight bounds transfer across pointwise non-increasing weights. -/
private theorem paymentRoom_of_le {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {state input : BeaconState preset fork} {budget : Nat}
    -- Hypothesis for this step.
    (lower : ∀ (gloas : .glamsterdam ≤ fork) (position : Nat)
      (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      (input.builderPendingPayments gloas)[position].weight.toNat ≤
        (state.builderPendingPayments gloas)[position].weight.toNat)
    -- Hypothesis for this step.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64) :
    -- Property established by this step.
    ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (input.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64 := by
  intro gloas payment member
  obtain ⟨position, inside, rfl⟩ := List.getElem_of_mem member
  simp only [Vector.length_toList] at inside
  have bound := paymentRoom gloas (state.builderPendingPayments gloas).elements[position]
    (by simp)
  simp only [Vector.getElem_toList]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (lower gloas position inside) _) bound

/-- From Electra, the honest slot aggregate agrees on two states sharing committees and domains. -/
private theorem honestSlotAggregate_eq_of_committees {preset : Preset} {fork : Fork}
    -- Preconditions and conclusion for this step.
    {config : Config} (electra : .pectra ≤ fork) {state input : BeaconState preset fork}
    -- Hypothesis for this step.
    (slot : input.slot = state.slot) (forkVersions : input.forkVersions = state.forkVersions)
    -- Hypothesis for this step.
    (genesis : input.genesisValidatorsRoot = state.genesisValidatorsRoot)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- Hypothesis for this step.
    (count : getCommitteeCountPerSlot config input (computeEpochAtSlot preset data.slot) =
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot))
    -- Hypothesis for this step.
    (committees : ∀ index, getBeaconCommittee config input data.slot index =
      getBeaconCommittee config state data.slot index) :
    -- Property established by this step.
    honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data =
      honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data := by
  have attestations : honestAttestation config input honest key prover xmssKey xmssLeaf data =
      honestAttestation config state honest key prover xmssKey xmssLeaf data :=
    funext fun _ =>
      honestAttestation_eq_of_committees slot forkVersions genesis committees
  unfold honestSlotAggregate honestCommittees
  simp only [count, committees, attestations]

/-- From PQ, the operations of an honest block pass once attestations and STARK proof pass. -/
private theorem processOperations_honest_pq {preset : Preset} {fork : Fork} {config : Config}
    -- Preconditions and conclusion for this step.
    {checks : SignatureChecks} {state input attested : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- Hypothesis for this step.
    {parentSlot : Slot} (pq : .pq ≤ fork)
    (honestBlock : HonestBlock config state key vrfSeed block)
    -- Hypothesis for this step.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) input = .ok attested)
    -- Hypothesis for this step.
    (stark : processStark config checks attested block.body pq = .ok ()) :
    -- Property established by this step.
    processOperations config checks input block.body parentSlot = .ok attested := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have changesEmpty := BeaconBlockBody.credentialChanges_eq_empty honestBlock.changes
  have votesEmpty : block.body.payloadVotes = #[] := by
    unfold BeaconBlockBody.payloadVotes
    split
    · next during => exact honestBlock.payloadAttestations during
    · rfl
  let run : OperationsGloasRun config checks input block.body gloas parentSlot :=
    { proposerSlashed := input, attesterSlashed := input, attested := attested,
      exited := attested, changed := attested, payloadAttested := attested,
      proposerSlashedOk := by rw [honestBlock.proposerSlashings]; rfl
      attesterSlashedOk := by rw [honestBlock.attesterSlashings]; rfl
      attestedOk := attestedOk
      starkOk := fun _ => stark
      exitedOk := by rw [honestBlock.voluntaryExits]; rfl
      changedOk := by rw [changesEmpty]; rfl
      payloadAttestedOk := by rw [votesEmpty]; rfl }
  simp only [processOperations, gloas, ↓reduceDIte]
  exact processOperationsGloas_eq_result run

/-! ## Part 1: PQ honest slot-aggregate blocks after arbitrary parent execution requests -/

/-- From PQ, an honest block with slot aggregates passes after any passing parent payload. -/
private theorem processBlock_honestBlock_honestSlotAggregate_of_pq_le {preset : Preset}
    -- Preconditions and conclusion for this step.
    {fork : Fork} {config : Config} [LawfulSszType (BeaconBlockBody preset fork)]
    -- Hypothesis for this step.
    {budget scoreBound : Nat} (pq : .pq ≤ fork)
    -- Hypothesis for this step.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    (honestBlock : HonestBlock config state (key block.proposerIndex) vrfSeed block)
    -- Hypothesis for this step.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator)
    -- Hypothesis for this step.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- Hypothesis for this step.
    (committed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.vrfRoot = computeVrfRoot vrfSeed)
    -- Hypothesis for this step.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- Hypothesis for this step.
    (fresh : state.latestBlockHeader.slot < state.slot)
    (sized : Sized block.body)
    -- Hypothesis for this step.
    (paid : processParentExecutionPayload config checks state (Nat.le_trans (by decide) pq)
      block.body = .ok parented)
    -- Hypothesis for this step.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) pq)
        (fun before => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before)) =
          .ok withdrawn)
    (roots : preset.RootsReachPreviousEpoch)
    -- Hypothesis for this step.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis for this step.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Hypothesis for this step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Hypothesis for this step.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- Hypothesis for this step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    -- Hypothesis for this step.
    (paymentRoom : ∀ payment ∈
      (state.builderPendingPayments (Nat.le_trans (by decide) pq)).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    {datas : List AttestationData}
    -- Hypothesis for this step.
    (room : budget + blockDepositAmount block.body + datas.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Hypothesis for this step.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- Hypothesis for this step.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Hypothesis for this step.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- Hypothesis for this step.
    (earlyPq : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Hypothesis for this step.
    (indexed : ∀ data ∈ datas,
      data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- Hypothesis for this step.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Hypothesis for this step.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation)
      datas block.body.attestations.data.toList)
    {aggregator merger : XMSSProver}
    -- Hypothesis for this step.
    (keyPairs : ∀ data ∈ datas, ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks.xmss)
    (merges : merger.MergeSoundOn checks.xmss)
    {proofs : List (List (AttestationProof preset))}
    -- Hypothesis for this step.
    (aggregated : List.Forall₂ (fun data slotProofs =>
      honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data =
        .ok slotProofs) datas proofs)
    -- Hypothesis for this step.
    (merged : getBlockProof merger proofs.flatten.toArray = .ok (block.body.proof pq)) :
    -- Property established by this step.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- Property established by this step.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) pq) (data.target.epoch == getCurrentEpoch state))
              index.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have notBefore : ¬ fork < .pq := Nat.not_lt.mpr pq
  obtain ⟨proposer, found⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  obtain ⟨input, computed, proposerI, kept, mixesI⟩ :=
    stateBeforeOperations_honestBlock_pq_nobls (engine := engine) pq apart honestBlock
      ⟨proposer, found, unslashed _ found, committed _ found⟩ inTree fresh sized paid withdraws
  have fits : budget + blockDepositAmount block.body < 2 ^ 64 := by omega
  obtain ⟨holdsP, participationP, sizeP, paymentsP⟩ :=
    processParentExecutionPayload_withinBudget caps fits minChurn incrementLe holds participation
      paid
  have activeP := (stepKeeps_processParentExecutionPayload paid).2.2
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have frameP := frame_processParentExecutionPayload paid
  have recordsP := signingRecordsKept_processParentExecutionPayload paid
  have slotP : parented.slot = state.slot := inputsP.slot
  have slotI : input.slot = state.slot := kept.slot.trans slotP
  have currentP : getCurrentEpoch parented = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotP]
  have currentI : getCurrentEpoch input = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotI]
  have previousP : getPreviousEpoch parented = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentP]
  have previousI : getPreviousEpoch input = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentI]
  have rootsI : input.blockRoots = state.blockRoots := kept.blockRoots.trans frameP.blockRoots
  have versionsI : input.forkVersions = state.forkVersions :=
    kept.forkVersions.trans frameP.forkVersions
  have genesisI : input.genesisValidatorsRoot = state.genesisValidatorsRoot :=
    kept.genesisValidatorsRoot.trans frameP.genesisValidatorsRoot
  have sizeI : input.validators.data.size = state.validators.data.size := by
    rw [kept.validators]
    exact sizeP
  have activeI : ∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
      getActiveValidatorIndices input epoch = getActiveValidatorIndices state epoch ∧
        getActiveValidatorIndicesChecked input epoch =
          getActiveValidatorIndicesChecked state epoch := by
    intro epoch _ high
    have le : epoch ≤ activityFixedEpoch state :=
      UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)
    refine ⟨?_, ?_⟩
    · rw [← activeP.getActiveValidatorIndices_eq le]
      unfold getActiveValidatorIndices
      rw [kept.validators]
    · rw [← activeP.getActiveValidatorIndicesChecked_eq le]
      unfold getActiveValidatorIndicesChecked
      rw [kept.validators]
  have committeesI : ∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
      CommitteesKept config epoch state input := by
    intro epoch low high
    have le : epoch ≤ activityFixedEpoch state :=
      UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)
    have paidCommittees : CommitteesKept config epoch state parented :=
      CommitteesKept.of_seed Iff.rfl (activeP.getActiveValidatorIndicesChecked_eq le)
        (by unfold getSeed getRandaoMix; rw [inputsP.randaoMixes])
    exact paidCommittees.trans
      (kept.committees epoch (by rw [previousP]; exact low) (by rw [currentP]; exact high))
  have bounds : ∀ data ∈ datas,
      getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot ∧
        computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state := by
    intro data member
    rw [← slotEpoch data member]
    have := getPreviousEpoch_le state
    rcases recent data member with same | same <;> rw [same]
    · exact ⟨UInt64.le_refl _, this⟩
    · exact ⟨this, UInt64.le_refl _⟩
  have committeesD : ∀ data ∈ datas, ∀ index,
      getBeaconCommittee config input data.slot index =
        getBeaconCommittee config state data.slot index :=
    fun data member index =>
      committeesI _ (bounds data member).1 (bounds data member).2 _ index rfl
  have countSlotI : ∀ data ∈ datas,
      getCommitteeCountPerSlot config input (computeEpochAtSlot preset data.slot) =
        getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) := by
    intro data member
    unfold getCommitteeCountPerSlot
    rw [(activeI _ (bounds data member).1 (bounds data member).2).1]
  have countI : ∀ data ∈ datas, getCommitteeCountPerSlot config input data.target.epoch =
      getCommitteeCountPerSlot config state data.target.epoch := by
    intro data member
    rw [slotEpoch data member]
    exact countSlotI data member
  have builtI : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data
        = .ok attestation) datas block.body.attestations.data.toList :=
    forall₂_imp_of_mem built fun data _ member made => by
      rw [honestSlotAggregate_eq_of_committees electra slotI versionsI genesisI
        (countSlotI data member) (committeesD data member)]
      exact made
  have paymentRoomI := paymentRoom_of_le
    (fun gloas' position inside => Nat.le_trans (kept.payments gloas' position inside)
      (paymentsP position inside))
    (fun _ => paymentRoom)
  obtain ⟨attested, attestedOk, flagged⟩ := foldlM_processAttestation_honestSlotAggregate_pq
    (checks := checks) (state := input) pq (honest := honest) (key := key)
    state.latestBlockHeader.slot roots gloasRoots (by rw [slotI]; exact slotRoom) increment scaled
    (kept.budget _ _ holdsP)
    (fun altair' => by
      rw [kept.previousParticipation, kept.currentParticipation, kept.validators]
      exact participationP altair')
    paymentRoomI (by rw [sizeI]; exact room)
    (fun data member => by rw [previousI, currentI]; exact recent data member) slotEpoch
    (fun data member => by rw [slotI]; exact past data member)
    (fun data member => by rw [slotI]; exact earlyPq data member)
    (fun data member => by
      rw [isAttestationSameSlot_congr slotI rootsI]
      exact indexed data member)
    (fun data member => by
      rw [currentI, kept.currentJustified, kept.previousJustified, frameP.currentJustified,
        frameP.previousJustified]
      exact source data member)
    ⟨block.proposerIndex, proposerI, by
      rw [sizeI]
      exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1⟩ builtI
  obtain ⟨balances, previous, current, payments, attestedEq⟩ :=
    foldlM_processAttestation_shape altair attestedOk
  have recentB : ∀ attestation ∈ block.body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    intro attestation member
    obtain ⟨data, dataMember, made⟩ := exists_mem_of_forall₂ built.flip member
    rw [(honestSlotAggregate_pq_signers pq made).1]
    exact bounds data dataMember
  have same : getBlockStatements config attested block.body pq =
      getBlockStatements config state block.body pq := by
    refine getBlockStatements_eq_of_xmssPubkeys apart pq (by rw [attestedEq]; exact slotI)
      (by rw [attestedEq]; exact versionsI) (by rw [attestedEq]; exact genesisI)
      (fun other far => ?_) (fun epoch low high => ?_) (fun position => ?_) recentB
    · rw [attestedEq]
      show readCircular input.randaoMixes.elements other = _
      rw [mixesI other (by rw [currentP]; exact far), inputsP.randaoMixes]
    · rw [attestedEq]
      exact activeI epoch low high
    · rw [attestedEq]
      show (input.validators.data[position]?).map (·.xmssPubkey) = _
      rw [kept.validators]
      cases atState : state.validators.data[position]? with
      | none =>
        rw [Array.getElem?_eq_none_iff.mpr
          (by rw [sizeP]; exact Array.getElem?_eq_none_iff.mp atState)]
      | some old =>
        obtain ⟨new, newOk, -, -, keyEq⟩ := recordsP position old atState
        rw [newOk]
        exact congrArg some keyEq
  have stark : processStark config checks attested block.body pq = .ok () :=
    processStark_of_honestSlotAggregates_pq pq proves merges keyPairs built aggregated same merged
  have operated := processOperations_honest_pq pq honestBlock attestedOk stark
  have notAltair : ¬ (.altair ≤ fork ∧ fork < .pq) := fun during => notBefore during.2
  refine ⟨attested, ?_, fun data member rooted committeeIndex committee below committeeOk index
    inside honestIndex => ?_⟩
  · simp only [processBlock, notAltair, ↓reduceDIte, computed, operated, bind, Except.bind]
  · have flag := flagged data member
      (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI rootsI]; exact rooted)
      committeeIndex committee (by rw [countI data member]; exact below)
      (by rw [committeesD data member]; exact committeeOk) index inside honestIndex
    rw [currentI] at flag
    exact flag

/-! ## Part 2: PQ honest block vote-gathering with arbitrary parent execution requests -/

/-- The slots of the window form a list in increasing order, of length at most the gap. -/
private theorem exists_includable {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (late : Slot → Prop) (gap : Nat) :
    ∃ window : List Slot, (∀ slot, slot ∈ window ↔ IncludableSlot late gap state slot) ∧
      window.length ≤ gap ∧ window.Pairwise (· < ·) := by
  classical
  have small : state.slot.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have size : UInt64.size = 2 ^ 64 := rfl
  refine ⟨((List.range' (state.slot.toNat - gap)
      (state.slot.toNat - (state.slot.toNat - gap))).map Nat.toUInt64).filter
    (fun slot => decide (IncludableSlot late gap state slot)), fun slot => ?_, ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_map, List.mem_range'_1, decide_eq_true_eq]
    constructor
    · exact fun ⟨_, includable⟩ => includable
    · intro includable
      refine ⟨⟨slot.toNat, ?_, by simp⟩, includable⟩
      have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
      have within := includable.2.2.2
      omega
  · refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_map, List.length_range']
    omega
  · refine List.Pairwise.filter _ (List.pairwise_map.mpr ?_)
    refine (List.pairwise_lt_range' (s := state.slot.toNat - gap)
      (n := state.slot.toNat - (state.slot.toNat - gap))).imp_of_mem ?_
    intro a b memberA memberB lt
    rw [List.mem_range'_1] at memberA memberB
    rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, Nat.toUInt64_eq,
      UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
    exact lt

/-- From PQ, an honest proposer builds a `ProposesIncluded` block after any parent payload. -/
private theorem exists_honestBlock_gathersIncludedVotes_of_pq_requests {preset : Preset}
    -- Preconditions and conclusion for this step.
    {fork : Fork} {config : Config} {checks : SignatureChecks} {signing : XmssSigning}
    [LawfulSszType (BeaconBlockBody preset fork)] [LawfulSszProjection (BeaconState preset fork)]
    (valid : config.CommitteeCountsValid preset)
    -- Hypothesis for this step.
    {budget scoreBound gap : Nat} (pq : .pq ≤ fork)
    -- Hypothesis for this step.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    -- Hypothesis for this step.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis for this step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Hypothesis for this step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Hypothesis for this step.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- Hypothesis for this step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- Hypothesis for this step.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {proposer : ValidatorIndex} {late : Slot → Prop}
    (signersRoom : signing.Room honest)
    -- Hypothesis for this step.
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    -- Hypothesis for this step.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Hypothesis for this step.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- Hypothesis for this step.
    (registered : ∀ index ∈ honest, ∃ validator, getValidator state index = .ok validator)
    -- Hypothesis for this step.
    (unslashed : ∀ validator, getValidator state proposer = .ok validator →
      validator.slashed = false)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    -- Hypothesis for this step.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (capacity : gap ≤ preset.MAX_ATTESTATIONS_PQ.toNat)
    -- Hypothesis for this step.
    (windowPayloadVotes : ∀ slot : Slot, IncludableSlot late gap state slot →
      payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
        getBlockRootAtSlot state slot = .ok data.beaconBlockRoot →
        isAttestationSameSlot state data = .ok true → payloadVote slot = 0)
    -- Hypothesis for this step.
    (windowShuffleRoom : ∀ slot : Slot, IncludableSlot late gap state slot →
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
        ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- Hypothesis for this step.
    (windowCommitteeSizes : ∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (index : CommitteeIndex) committee,
        index < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot index = .ok committee →
          committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed signing late gap state
      proposer)
    -- Hypothesis for this step.
    (complete : ∀ attestations : List (Attestation preset fork),
      attestations.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
      ∀ proof : AttestationProof preset,
      ∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
        (parented : BeaconState preset fork),
        HonestBlock config state (key proposer) (vrfSeed proposer) block ∧
        block.body.attestations.data.toList = attestations ∧
        block.body.proof pq = proof ∧
        Sized block.body ∧
        processParentExecutionPayload config checks state (Nat.le_trans (by decide) pq)
          block.body = .ok parented ∧
        (∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
          processWithdrawals headed (Nat.le_trans (by decide) pq)
            (fun before => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before)) =
              .ok withdrawn) ∧
        (∀ after, processBlock config checks engine state block = .ok after → Sized after) ∧
        (∀ payment ∈
          (state.builderPendingPayments (Nat.le_trans (by decide) pq)).elements.toList,
          payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64) ∧
        budget + blockDepositAmount block.body + preset.MAX_ATTESTATIONS_PQ.toNat *
          (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
          state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- Property established by this step.
    ProposesIncluded config checks honest payloadVote key vrfSeed signing late gap state := by
  classical
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have reach := roots.reach
  have most : maxCommitteesPerSlot preset fork = preset.MAX_COMMITTEES_PER_SLOT_PQ := by
    simp only [maxCommitteesPerSlot, pq, ↓reduceIte]
  have epochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨window, windowMem, windowLength, windowOrdered⟩ := exists_includable state late gap
  have near : ∀ slot, IncludableSlot late gap state slot →
      (computeEpochAtSlot preset slot).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat ∧
        state.slot.toNat < (computeEpochAtSlot preset slot).toNat *
          preset.SLOTS_PER_EPOCH.toNat + 2 * preset.SLOTS_PER_EPOCH.toNat := by
    intro slot includable
    have close : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1 := by
      rcases includable.1 with same | ⟨same, -⟩ <;> rw [same]
      · omega
      · rw [getPreviousEpoch_toNat]
        omega
    rw [getCurrentEpoch_toNat, epochNat] at close
    rw [epochNat]
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high : state.slot.toNat < state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      have := Nat.lt_mul_div_succ state.slot.toNat positive
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm preset.SLOTS_PER_EPOCH.toNat] at this
      exact this
    have stretched := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat close
    rw [Nat.add_mul, Nat.one_mul] at stretched
    omega
  have headOk : ∀ slot, IncludableSlot late gap state slot →
      getBlockRootAtSlot state slot =
        .ok ((getBlockRootAtSlot state slot).toOption.getD default) := by
    intro slot includable
    have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
    obtain ⟨low, high⟩ := near slot includable
    obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot) before
      (by omega) (by omega) (by omega)
    rw [read]
    rfl
  have targetOk : ∀ slot, IncludableSlot late gap state slot →
      getBlockRoot state (computeEpochAtSlot preset slot) =
        .ok ((getBlockRoot state (computeEpochAtSlot preset slot)).toOption.getD default) := by
    intro slot includable
    have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
    obtain ⟨low, high⟩ := near slot includable
    obtain ⟨root, read⟩ := getBlockRoot_exists (state := state)
      (epoch := computeEpochAtSlot preset slot) (by omega) (by omega) (by omega)
    rw [read]
    rfl
  obtain ⟨voteData, voteDataEq⟩ : ∃ voteData : Slot → AttestationData,
      ∀ slot, voteData slot =
        { slot, index := payloadVote slot,
          beaconBlockRoot := (getBlockRootAtSlot state slot).toOption.getD default,
          source := if computeEpochAtSlot preset slot = getCurrentEpoch state then
              state.currentJustifiedCheckpoint
            else state.previousJustifiedCheckpoint,
          target := ⟨computeEpochAtSlot preset slot,
            (getBlockRoot state (computeEpochAtSlot preset slot)).toOption.getD default⟩ } :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨datas, datasMem, datasLength, datasOrdered⟩ : ∃ datas : List AttestationData,
      (∀ data, data ∈ datas ↔ ∃ slot, IncludableSlot late gap state slot ∧
        (∃ committeeIndex : CommitteeIndex, ∃ members, ∃ index,
          committeeIndex <
            getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
          index ∈ honest) ∧ data = voteData slot) ∧ datas.length ≤ gap ∧
        datas.Pairwise (fun one two => one.slot < two.slot) := by
    refine ⟨(window.filter fun slot => decide (∃ committeeIndex : CommitteeIndex,
        ∃ members, ∃ index,
          committeeIndex <
            getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
          index ∈ honest)).map voteData, fun data => ?_, ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, windowMem]
      constructor
      · rintro ⟨slot, ⟨includable, seated⟩, rfl⟩
        exact ⟨slot, includable, seated, rfl⟩
      · rintro ⟨slot, includable, seated, rfl⟩
        exact ⟨slot, ⟨includable, seated⟩, rfl⟩
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans windowLength
    · refine List.pairwise_map.mpr ((windowOrdered.filter _).imp fun lt => ?_)
      rw [voteDataEq, voteDataEq]
      exact lt
  have datasIncludable : ∀ data ∈ datas, IncludableSlot late gap state data.slot := by
    intro data listed
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
    rw [voteDataEq]
    exact includable
  have countBelow : ∀ epoch, (getCommitteeCountPerSlot config state epoch).toNat ≤
      (maxCommitteesPerSlot preset fork).toNat :=
    fun epoch => toNat_getCommitteeCountPerSlot_le valid state epoch (most ▸ committeesPositive)
  have fitsAt : ∀ slot, IncludableSlot late gap state slot → ∀ committees, (List.range
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) =
          .ok committees →
      (committees.map (·.size)).sum ≤ maxAttesters preset fork := by
    intro slot includable committees listedOk
    have total := Base.sum_map_le (xs := committees) (f := Array.size)
        (high := preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) fun committee committeeListed => by
      obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
      exact windowCommitteeSizes slot includable _ committee
        (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read
    rw [mapM_ok_length listedOk, List.length_range] at total
    simp only [maxAttesters, electra, ↓reduceIte]
    exact total.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (countBelow _))
  obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
      (f := honestSlotAggregate electra config state honest key signing.prover signing.sinceKey
          (drawnAttestationLeaf signing))
      (xs := datas)
      fun data listed => by
    obtain ⟨slot, includable, ⟨committeeIndex, members, index, below, committeeOk, seated,
      honestIndex⟩, rfl⟩ := (datasMem data).mp listed
    obtain ⟨committees, listedOk⟩ :=
      committees_exists_ok committeeOk seated positive (windowShuffleRoom slot includable)
    exact honestSlotAggregate_pq_exists_ok valid pq committeesPositive
      (committees := committees) (by rw [voteDataEq]; exact listedOk)
      (fitsAt slot includable committees listedOk)
      ⟨members, mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
        committeeOk, List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestIndex⟩)⟩
  have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
  have attestationsLength : attestations.length = datas.length := mapM_ok_length attestationsOk
  have countedPq : datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat := datasLength.trans capacity
  obtain ⟨voters, ⟨proposalListed, -⟩, proves, merges, aggregated, merged⟩ := pqConditions.provers
  obtain ⟨proofs, proofsOk⟩ := mapM_exists_ok
      (f := honestSlotProofs pq config state honest key signing.prover signing.sinceKey
          (drawnAttestationLeaf signing) signing.prover)
      (xs := datas)
      fun data listed => by
    obtain ⟨attestation, -, built⟩ := exists_mem_of_forall₂ made listed
    exact aggregated data attestation (datasIncludable data listed) built
  have proven := List.mapM_eq_ok_iff_forall₂.mp proofsOk
  obtain ⟨proof, proofOk⟩ := merged datas proofs datasIncludable datasOrdered countedPq proven
  obtain ⟨engine, block, parented, honestBlock, carried, proofEq, bodySized, paid, withdraws,
      afterSized, paymentRoom, blockRoom⟩ :=
    complete attestations (by rw [attestationsLength]; exact countedPq) proof
  have proposerIs : block.proposerIndex = proposer :=
    Except.ok.inj (honestBlock.proposer.symm.trans proposed)
  have honestBlock' : HonestBlock config state (key block.proposerIndex)
      (vrfSeed block.proposerIndex) block := by
    rw [proposerIs]
    exact honestBlock
  have scaledLe := Nat.mul_le_mul_right
    (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) countedPq
  obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock_honestSlotAggregate_of_pq_le
    (datas := datas) (aggregator := signing.prover) (merger := signing.prover) (proofs := proofs)
    pq apart honestBlock'
    (by
      rw [proposerIs, Finset.insert_eq_of_mem honestProposer]
      exact registered)
    (by rw [proposerIs]; exact unslashed)
    (by rw [proposerIs]; exact pqConditions.committed)
    pqConditions.inTree fresh bodySized paid withdraws roots gloasRoots slotRoom increment scaled
    caps minChurn incrementLe holds participation paymentRoom (by omega)
    (fun data listed => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact includable.1.symm.imp_left (·.1))
    (fun data listed => by
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq])
    (fun data listed => UInt64.lt_iff_toNat_lt.mp (datasIncludable data listed).2.1)
    (fun data listed => by
      have delayed := (datasIncludable data listed).2.2.1
      rw [minAttestationInclusionDelay_of_pq_le pq] at delayed
      exact delayed)
    (fun data listed => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      obtain ⟨small, sameSlot⟩ := windowPayloadVotes slot includable
      exact ⟨small, sameSlot _ rfl (headOk slot includable)⟩)
    (fun data listed => by
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq])
    (by rw [carried]; exact made)
    (fun data listed committeeIndex committee below committeeOk index seated honestIndex => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq] at below committeeOk ⊢
      exact pqConditions.voters_verify signersRoom slot includable committeeIndex committee below
        committeeOk index seated honestIndex)
    proves merges proven (by rw [proofEq]; exact proofOk)
  obtain ⟨root, signature, -, signatureOk, applied⟩ := applySignedBlock_of_processBlock_of_pq_le
    (prover := signing.prover) (key := signing.key proposer)
    (leaf := signing.leaf proposer (.proposal state.slot)) pq honestBlock'.slot
    (by rw [proposerIs]; exact pqConditions.proposer_verify signersRoom honestProposer)
    processed (afterSized after processed)
  refine ⟨after, engine, _, notDue, applied,
    ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, datas, proofs, ?_, proven, ?_⟩⟩, ?_⟩
  · show block.proposerIndex ∈ honest
    rw [proposerIs]
    exact honestProposer
  · refine ⟨?_, honestBlock'.eth1, honestBlock'.deposits, honestBlock'.requests,
      honestBlock'.noParentRequestsBeforePq⟩
    cases honestBlock'.toHonestBlockWithRequests
    constructor <;> assumption
  · rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
    have listed' : attestation ∈ attestations := by
      rw [← carried]
      exact Array.mem_toList_iff.mpr listed
    obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem vote).mp voteListed
    obtain ⟨dataEq, signers⟩ := honestSlotAggregate_pq_signers pq built
    obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
      signers indices indicesOk index attesting
    dsimp only at sameData
    rw [sameData, dataEq]
    rw [voteDataEq] at below committeeOk ⊢
    refine ⟨honestIndex, rfl, includable.1, headOk slot includable, rfl,
      targetOk slot includable, ⟨committeeIndex, committee, below, committeeOk, seated, ?_⟩⟩
    simp only [gloas, ↓reduceIte]
  · change .proposal state.slot ∈ signing.duties block.proposerIndex
    rw [proposerIs]
    exact proposalListed
  · change getBlockXmssSignature config state signing.prover { block with stateRoot := root }
      (signing.key block.proposerIndex) (signing.leaf block.proposerIndex (.proposal state.slot)) =
        .ok signature
    rw [← proposerIs] at signatureOk
    exact signatureOk
  · rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
    have listed' : attestation ∈ attestations := by
      rw [← carried]
      exact Array.mem_toList_iff.mpr listed
    obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem vote).mp voteListed
    obtain ⟨dataEq, signers⟩ := honestSlotAggregate_pq_signers pq built
    obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
      signers indices indicesOk index attesting
    dsimp only at sameData
    rw [sameData, dataEq]
    rw [voteDataEq] at below committeeOk ⊢
    exact (voters slot includable committeeIndex committee below committeeOk index seated
      honestIndex).1
  · change List.Forall₂ _ datas block.body.attestations.data.toList
    rw [carried]
    exact made
  · change getBlockProof signing.prover proofs.flatten.toArray = .ok (block.body.proof _)
    rw [proofEq]
    exact proofOk
  · intro altair slot includable committeeIndex members below committeeOk member seated
      honestMember
    have listed := (datasMem (voteData slot)).mpr
      ⟨slot, includable, ⟨committeeIndex, members, member, below, committeeOk, seated,
        honestMember⟩, rfl⟩
    have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot includable)
      committeeIndex members (by rw [voteDataEq]; exact below)
      (by rw [voteDataEq]; exact committeeOk) member seated honestMember
    rw [voteDataEq] at flag
    exact flag

/-! ## Main theorem -/

/-- From PQ, an honest proposer gathers honest votes after any passing parent payload.

The parent payload may carry arbitrary execution requests. -/
theorem proposesIncluded_of_pq_parentRequests {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    -- Preconditions and conclusion for this step.
    {signing : XmssSigning} {fork : Fork} [LawfulSszType (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)] {budget scoreBound gap : Nat}
    -- Hypothesis for this step.
    (pq : .pq ≤ fork) (gloas : .glamsterdam ≤ fork)
    (valid : config.CommitteeCountsValid preset)
    (apart : Nat.lt (Nat.add preset.MIN_SEED_LOOKAHEAD.toNat 2)
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : Nat.le (Nat.mul 2 preset.SLOTS_PER_EPOCH.toNat)
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Hypothesis for this step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : Nat.lt (Nat.mul preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      preset.BASE_REWARD_FACTOR.toNat) (Nat.pow 2 64))
    (caps : UInt64.le preset.MIN_ACTIVATION_BALANCE preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (minChurn : Nat.le config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat budget)
    (incrementLe : Nat.le preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)
    (committeesPositive : UInt64.lt 0 preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {proposer : ValidatorIndex} {late : Slot → Prop}
    (signersRoom : signing.Room honest)
    -- Hypothesis for this step.
    (proposed : getBeaconProposerIndex state = .ok proposer)
    -- Hypothesis for this step.
    (honestProposer : proposer ∈ honest)
    (fresh : UInt64.lt state.latestBlockHeader.slot state.slot)
    -- Hypothesis for this step.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- Hypothesis for this step.
    (registered : ∀ index ∈ honest, ∃ validator, getValidator state index = .ok validator)
    -- Hypothesis for this step.
    (unslashed : ∀ validator, getValidator state proposer = .ok validator →
      validator.slashed = false)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    (slotRoom : Nat.lt (Nat.add state.slot.toNat preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
      (Nat.pow 2 64))
    (capacity : Nat.le gap preset.MAX_ATTESTATIONS_PQ.toNat)
    -- Hypothesis for this step.
    (windowPayloadVotes : ∀ slot : Slot, IncludableSlot late gap state slot →
      UInt64.lt (payloadVote slot) 2 ∧ ∀ data : AttestationData, data.slot = slot →
        getBlockRootAtSlot state slot = .ok data.beaconBlockRoot →
        isAttestationSameSlot state data = .ok true → payloadVote slot = 0)
    (windowShuffleRoom : ∀ slot : Slot, IncludableSlot late gap state slot →
      Nat.lt (Nat.mul (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length
        (Nat.mul (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat
          preset.SLOTS_PER_EPOCH.toNat)) (Nat.pow 2 64))
    -- Hypothesis for this step.
    (windowCommitteeSizes : ∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (index : CommitteeIndex) committee,
        UInt64.lt index (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)) →
        getBeaconCommittee config state slot index = .ok committee →
          Nat.le committee.size preset.MAX_VALIDATORS_PER_COMMITTEE.toNat)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed signing late gap state
      proposer)
    -- Hypothesis for this step.
    (complete : ∀ attestations : List (Attestation preset fork),
      Nat.le attestations.length preset.MAX_ATTESTATIONS_PQ.toNat →
      ∀ proof : AttestationProof preset,
      ∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
        (parented : BeaconState preset fork),
        HonestBlock config state (key proposer) (vrfSeed proposer) block ∧
        block.body.attestations.data.toList = attestations ∧
        block.body.proof pq = proof ∧
        Sized block.body ∧
        processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
        (∀ headed, processBlockHeader parented block = .ok headed →
          ∀ capella payload, ∃ withdrawn, processWithdrawals headed capella payload =
            .ok withdrawn) ∧
        (∀ after, processBlock config checks engine state block = .ok after → Sized after) ∧
        (∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
          Nat.lt (Nat.add payment.weight.toNat (Nat.add budget (blockDepositAmount block.body)))
            (Nat.pow 2 64)) ∧
        Nat.lt (Nat.add (Nat.add (Nat.add budget (blockDepositAmount block.body))
          (Nat.mul preset.MAX_ATTESTATIONS_PQ.toNat (Nat.div (Nat.mul state.validators.data.size
            (Nat.mul 64 preset.baseRewardCeiling)) 448)))
          (Nat.mul state.validators.data.size (Nat.mul 64 preset.baseRewardCeiling)))
          (Nat.pow 2 64)) :
    -- Property established by this step.
    ProposesIncluded config checks honest payloadVote key vrfSeed signing late gap state :=
  exists_honestBlock_gathersIncludedVotes_of_pq_requests valid pq apart roots gloasRoots
    increment scaled caps minChurn incrementLe committeesPositive signersRoom proposed
    honestProposer fresh notDue registered unslashed holds participation slotRoom capacity
    windowPayloadVotes windowShuffleRoom windowCommitteeSizes pqConditions
    fun attestations fits proof => by
      obtain ⟨engine, block, parented, hb, atts, pf, sz, paid, wd, szAfter, payRoom, rm⟩ :=
        complete attestations fits proof
      exact ⟨engine, block, parented, hb, atts, pf, sz, paid,
        fun headed hdr => wd headed hdr _ _, szAfter, payRoom, rm⟩

end EthLib.Consensus
