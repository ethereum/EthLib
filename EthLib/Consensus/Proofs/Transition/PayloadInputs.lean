module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Proofs: what the checks of a payload and of a bid read

The checks of a payload and of a bid read a few fields of the state.

Most steps of a block keep all of these fields, when they succeed.

From Gloas, the steps of a block after its withdrawals keep what it records for the payload.

The latest bid after a block from Gloas has a block hash other than its parent hash.

A block from Gloas on an empty parent builds its bid on the latest block hash before it.

From Gloas, the step on the parent's payload sets only the availability bit of a full parent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork}

/-- Two states that agree on what the checks of a payload and of a bid read of them. -/
structure PayloadInputs (state after : BeaconState preset fork) : Prop where
  -- They have one slot.
  slot : after.slot = state.slot
  -- They have one genesis time.
  genesisTime : after.genesisTime = state.genesisTime
  -- They have one buffer of RANDAO mixes.
  randaoMixes : after.randaoMixes = state.randaoMixes
  -- They have one buffer of block roots.
  blockRoots : after.blockRoots = state.blockRoots
  -- They also have one latest payload header.
  latestExecutionPayloadHeader :
    after.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader
  -- They also have one latest block header.
  latestBlockHeader : after.latestBlockHeader = state.latestBlockHeader
  -- From Gloas they have one latest block hash.
  latestBlockHash : after.latestBlockHash = state.latestBlockHash
  -- From Gloas they have one latest bid.
  latestExecutionPayloadBid : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid
  -- From Fulu they have one proposer lookahead, which the header step reads.
  proposerLookahead : after.proposerLookahead = state.proposerLookahead

theorem PayloadInputs.refl (state : BeaconState preset fork) : PayloadInputs state state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PayloadInputs.trans {first second third : BeaconState preset fork}
    (one : PayloadInputs first second) (two : PayloadInputs second third) :
    PayloadInputs first third :=
  ⟨two.slot.trans one.slot, two.genesisTime.trans one.genesisTime,
    two.randaoMixes.trans one.randaoMixes, two.blockRoots.trans one.blockRoots,
    two.latestExecutionPayloadHeader.trans one.latestExecutionPayloadHeader,
    two.latestBlockHeader.trans one.latestBlockHeader,
    two.latestBlockHash.trans one.latestBlockHash,
    two.latestExecutionPayloadBid.trans one.latestExecutionPayloadBid,
    two.proposerLookahead.trans one.proposerLookahead⟩

/-- A step that writes only what the registry mutators write keeps the inputs of a payload. -/
theorem PayloadInputs.of_writes (step : WritesRegistry state after) : PayloadInputs state after :=
  step.keeps fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Mutators -/

theorem payloadInputs_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : PayloadInputs state after :=
  .of_writes (writesRegistry_setValidatorAt set)

theorem payloadInputs_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : PayloadInputs state after :=
  .of_writes (writesRegistry_setValidator set)

theorem payloadInputs_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : PayloadInputs state after :=
  .of_writes (writesRegistry_setBalance set)

theorem payloadInputs_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : PayloadInputs state after :=
  .of_writes (writesRegistry_increaseBalance computed)

theorem payloadInputs_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : PayloadInputs state after :=
  .of_writes (writesRegistry_decreaseBalance computed)

theorem payloadInputs_exitEpochAndUpdateChurnAtFork {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitEpochAndUpdateChurnAtFork config state exitBalance = .ok (after, exitEpoch)) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_exitEpochAndUpdateChurnAtFork computed)

theorem payloadInputs_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_initiateValidatorExit computed)

/-- Adding a validator keeps the inputs of a payload. -/
theorem payloadInputs_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_addValidatorToRegistry computed)

/-- Slashing a validator keeps the inputs of a payload. -/
theorem payloadInputs_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_slashValidator computed)

/-! ## Steps of an epoch -/

/-- The inputs of a payload satisfy the frame base laws of the epoch steps.

Those laws leave out a write of the mixes or of the lookahead, which would change these inputs. -/
theorem payloadInputsLaws : EpochFrameBaseLaws (@PayloadInputs preset fork) where
  refl := PayloadInputs.refl
  trans := PayloadInputs.trans
  setValidatorAt set _ _ _ _ _ := payloadInputs_setValidatorAt set
  increaseBalance := payloadInputs_increaseBalance
  decreaseBalance := payloadInputs_decreaseBalance
  initiateValidatorExit := payloadInputs_initiateValidatorExit
  eth1DataVotes _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  addValidatorToRegistry added _ := payloadInputs_addValidatorToRegistry added
  pendingDeposits _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A fold whose every step keeps the inputs of a payload keeps them. -/
theorem PayloadInputs.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (kept : ∀ s x s', step s x = .ok s' → PayloadInputs s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : PayloadInputs state after :=
  payloadInputsLaws.foldlM kept computed

/-- An epoch stage keeps the inputs of a payload.

The exceptions are the reset of a RANDAO mix and the move of the lookahead. -/
theorem EpochStage.Edge.payloadInputs {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .randaoReset ∧ stage ≠ .proposerLookahead) : PayloadInputs s t := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case randaoReset | proposerLookahead => simp at other
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case rewards => exact payloadInputsLaws.processRewardsAndPenalties edge
  case registry => exact payloadInputsLaws.processRegistryUpdates edge
  case slashings => exact payloadInputsLaws.processSlashings edge
  case effectiveBalances => exact payloadInputsLaws.processEffectiveBalanceUpdates edge
  case slashingsReset => exact payloadInputsLaws.processSlashingsReset edge
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact edge ▸ PayloadInputs.refl _
  case history =>
    split at edge
    · exact payloadInputsLaws.processHistoricalSummariesUpdate edge
    · exact payloadInputsLaws.processHistoricalRootsUpdate edge
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact payloadInputsLaws.processParticipationRecordUpdates edge
  all_goals
    split at edge
    · first
        | exact payloadInputsLaws.processInactivityUpdates edge
        | exact payloadInputsLaws.processEth1DataReset edge
        | exact payloadInputsLaws.processPendingDeposits edge
        | exact payloadInputsLaws.processPendingConsolidations edge
        | exact payloadInputsLaws.processSyncCommitteeUpdates edge
        | exact payloadInputsLaws.processPtcWindow edge
    · exact edge ▸ PayloadInputs.refl _

/-- The stages of an epoch before the RANDAO reset keep the inputs of a payload. -/
theorem payloadInputs_epochPrefix {config : Config} {checks : SignatureChecks}
    {state cleared : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.prefixStages ++ [.payments, .effectiveBalances, .slashingsReset]) state cleared) :
    PayloadInputs state cleared := by
  apply trace.transport PayloadInputs PayloadInputs.refl (fun one two => one.trans two)
  intro k member a b ok
  exact (EpochStage.action_cases.mp ok).payloadInputs
    ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide)⟩

/-- Empty slots keep the latest execution payload header, even across an epoch boundary. -/
theorem processSlots_latestExecutionPayloadHeader {slot : Slot}
    (advanced : processSlots config checks state slot = .ok after) :
    after.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader := by
  refine relation_of_processSlots (fun s t => t.latestExecutionPayloadHeader =
    s.latestExecutionPayloadHeader) (fun _ => rfl) (fun a b => b.trans a) ?_ advanced
  intro s t step
  obtain ⟨run, rfl⟩ := advanceSlot_steps step
  have cached : run.cached.latestExecutionPayloadHeader = s.latestExecutionPayloadHeader := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
  change run.epoched.latestExecutionPayloadHeader = _
  refine Eq.trans ?_ cached
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · refine (processEpoch_trace epoch).transport
      (fun a b : BeaconState preset fork =>
        b.latestExecutionPayloadHeader = a.latestExecutionPayloadHeader)
      (fun _ => rfl) (fun one two => Eq.trans two one) ?_
    intro stage _ a b ok
    have edge := EpochStage.action_cases.mp ok
    -- The reset and the lookahead change other inputs of a payload.
    by_cases reset : stage = .randaoReset
    · subst stage
      obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
      rfl
    by_cases look : stage = .proposerLookahead
    · subst stage
      simp only [EpochStage.Edge] at edge
      split at edge
      · rw [processProposerLookahead_frame edge]
      · rw [edge]
    exact (edge.payloadInputs ⟨reset, look⟩).latestExecutionPayloadHeader
  · rw [same]

/-! ## The requests of a parent payload -/

theorem payloadInputs_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_processDepositRequest computed)

theorem payloadInputs_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_requestPartialWithdrawal computed)

theorem payloadInputs_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_processWithdrawalRequest computed)

theorem payloadInputs_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_switchToCompoundingValidator computed)

theorem payloadInputs_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_queueConsolidation computed)

theorem payloadInputs_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_processConsolidationRequest computed)

/-- From Electra to Fulu, the requests of the execution layer keep the inputs of a payload. -/
theorem payloadInputs_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_processExecutionRequests computed)

theorem payloadInputs_processBuilderDepositRequest {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    PayloadInputs state after := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem payloadInputs_processBuilderExitRequest {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    PayloadInputs state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact PayloadInputs.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem payloadInputs_settleParentPayment
    (computed : settleParentPayment state gloas = .ok after) : PayloadInputs state after := by
  rw [settleParentPayment_eq computed]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The payment and the requests of a full parent keep the inputs of a payload. -/
theorem payloadInputs_parentSteps {requests : ExecutionRequests preset fork}
    -- The states between the steps on the parent payload.
    {settled deposited withdrawn consolidated builderDeposited exited : BeaconState preset fork}
    -- From Gloas, settling the payment of the parent takes `state` to `settled`.
    (settledOk : settleParentPayment state gloas = .ok settled)
    -- The deposit requests take `settled` to `deposited`.
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `consolidated`.
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    -- The builder deposit requests take `consolidated` to `builderDeposited`.
    (buildersOk : (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    -- The builder exit requests take `builderDeposited` to `exited`.
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited)
    -- Any PQ registrations, availability bits and block hash that the last steps record.
    {validatorRegistrations : Since .heze fork ValidatorPQRegistrations}
    {builderRegistrations : Since .heze fork BuilderPQRegistrations}
    {bits : Vector Bool preset.SLOTS_PER_HISTORICAL_ROOT.toNat} {hash : Hash32} :
    -- With those written, and the latest block hash of `state` kept, the inputs agree.
    PayloadInputs state { { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => hash } with latestBlockHash := state.latestBlockHash } := by
  have kept := (payloadInputs_settleParentPayment settledOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processDepositRequest ok)
      depositsOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processBuilderDepositRequest ok)
      buildersOk).trans <|
    PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processBuilderExitRequest ok) exitsOk
  exact ⟨kept.slot, kept.genesisTime, kept.randaoMixes, kept.blockRoots,
    kept.latestExecutionPayloadHeader, kept.latestBlockHeader, rfl,
    kept.latestExecutionPayloadBid, kept.proposerLookahead⟩

/-- A full parent changes only the latest block hash among the inputs of a payload.

Its payment and its requests keep them, and it then records the hash of the latest bid. -/
theorem payloadInputs_applyParentExecutionPayload {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    PayloadInputs state { after with latestBlockHash := state.latestBlockHash } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
    buildersOk, exitsOk, -, -, rfl⟩ := applyParentExecutionPayload_ok computed
  exact payloadInputs_parentSteps settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
    exitsOk

/-- A full parent keeps the latest bid.

Its payment and its requests leave the bid as it was. -/
theorem applyParentExecutionPayload_latestExecutionPayloadBid
    {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestExecutionPayloadBid = state.latestExecutionPayloadBid :=
  (payloadInputs_applyParentExecutionPayload computed).latestExecutionPayloadBid

/-- The parent step changes only the latest block hash among the inputs of a payload. -/
theorem payloadInputs_processParentExecutionPayload {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    PayloadInputs state { after with latestBlockHash := state.latestBlockHash } := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · exact PayloadInputs.refl _
  · exact payloadInputs_parentSteps settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk

/-- From Gloas, the parent step keeps the proposer of the slot of the state.

From Fulu that proposer is read from the proposer lookahead.

It sits at the position of the slot in its epoch. -/
theorem getBeaconProposerIndex_processParentExecutionPayload
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state := by
  have kept := payloadInputs_processParentExecutionPayload computed
  have slot : after.slot = state.slot := kept.slot
  have lookahead : after.proposerLookahead = state.proposerLookahead := kept.proposerLookahead
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) gloas
  simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, slot, lookahead]

/-! ## Withdrawals -/

/-- A withdrawal changes a balance, and none of the inputs of a payload. -/
theorem payloadInputs_applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : PayloadInputs state after := by
  rw [applyWithdrawal_eq computed]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Applying the expected withdrawals changes none of the inputs of a payload. -/
theorem payloadInputs_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    PayloadInputs state after := by
  apply applyExpectedWithdrawals_of_setters PayloadInputs PayloadInputs.refl PayloadInputs.trans
    payloadInputs_applyWithdrawal (computed := computed)
  all_goals exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The withdrawal step changes none of the inputs of a payload. -/
theorem payloadInputs_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    PayloadInputs state after :=
  processWithdrawals_of PayloadInputs (PayloadInputs.refl _)
    (fun _ => payloadInputs_applyExpectedWithdrawals) computed

/-! ## The operations of a block -/

theorem payloadInputs_processProposerSlashing {slashing : ProposerSlashing}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    PayloadInputs state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact payloadInputs_slashValidator slashed

theorem payloadInputs_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    PayloadInputs step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (PayloadInputs.refl _) fun _ _ slashed =>
    payloadInputs_slashValidator slashed

theorem payloadInputs_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    PayloadInputs state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => PayloadInputs state step.1)
    (fun _ _ _ before ok => before.trans (payloadInputs_slashIfSlashable ok))
    (show PayloadInputs state (state, false).1 from PayloadInputs.refl state) folded

theorem payloadInputs_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    PayloadInputs state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : PayloadInputs run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        PayloadInputs state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (flags _ _).trans ((payloadInputs_increaseBalance run.raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A deposit keeps the inputs of a payload. -/
theorem payloadInputs_processDeposit {before : fork < .heze} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    PayloadInputs state after :=
  .of_writes (writesRegistry_processDeposit computed)

/-- The operations of a block keep the inputs of a payload, at every fork. -/
theorem payloadInputs_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    PayloadInputs state after := by
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of PayloadInputs PayloadInputs.refl (fun one two => one.trans two)
      (fun ok => payloadInputs_processDeposit ok)
      (fun ok => payloadInputsLaws.processVoluntaryExit ok)
      (fun ok => payloadInputsLaws.processBlsToExecutionChange ok)
      (fun ok => payloadInputs_processExecutionRequests ok) computed
  exact (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processProposerSlashing ok)
      proposersOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processAttesterSlashing ok)
      attestersOk).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processAttestation ok)
      attestedOk).trans rest

/-- The vote on the deposit contract keeps the inputs of a payload. -/
theorem payloadInputs_processEth1Data {before : fork < .heze}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : PayloadInputs state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## A block before Gloas -/

/-- Before Gloas, a block step that succeeds passes the header step, on the state that it runs on.

From Gloas the parent payload step runs first, and the header step runs on the state after it. -/
theorem processBlock_header_of_lt_gloas (before : fork < .glamsterdam)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨run, -⟩ := processBlock_ok computed
  -- Before Gloas no parent payload runs, so the header runs on the state before the block.
  have headedOk := run.input.headedOk
  rw [run.input.parentedBefore before] at headedOk
  exact ⟨run.input.headed, headedOk⟩

/-! ## A block from Capella to Fulu -/

/-- From Capella to Fulu, a successful block runs its header, withdrawal and payload steps. -/
theorem processBlock_steps_of_lt_gloas
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The states after the three steps exist.
    ∃ headed withdrawn paid,
      -- The header runs on `state` and gives `headed`.
      processBlockHeader state block = .ok headed ∧
      -- The withdrawals, read from the payload of the block, take `headed` to `withdrawn`.
      processWithdrawals headed capella
        (fun _ => block.body.executionPayload ⟨Nat.le_trans (by decide) capella, before⟩) =
        .ok withdrawn ∧
      -- The payload takes `withdrawn` to `paid`.
      processExecutionPayload config engine withdrawn block.body
        ⟨Nat.le_trans (by decide) capella, before⟩ = .ok paid := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨run, -⟩ := processBlock_ok computed
  -- Before Gloas no parent step comes first.
  have headedOk := run.input.headedOk
  rw [run.input.parentedBefore before] at headedOk
  -- From Capella the withdrawals precede the payload.
  obtain ⟨execution, -⟩ := run.exists_execution bellatrix
  exact ⟨run.input.headed, execution.withdrawn, execution.result, headedOk,
    execution.withdrawnOk capella, execution.payloadOk _ (.inl capella)⟩

/-! ## A block from Gloas -/

/-- The header step changes only the latest block header among the inputs of a payload. -/
theorem payloadInputs_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) :
    PayloadInputs state { after with latestBlockHeader := state.latestBlockHeader } := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact PayloadInputs.refl _

/-- The RANDAO step changes only the mixes among the inputs of a payload. -/
theorem payloadInputs_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) :
    PayloadInputs state { after with randaoMixes := state.randaoMixes } := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact PayloadInputs.refl _

/-- The bid step changes only the latest bid among the inputs of a payload. -/
theorem payloadInputs_processExecutionPayloadBid {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    PayloadInputs state
      { after with latestExecutionPayloadBid := state.latestExecutionPayloadBid } := by
  obtain ⟨_, recorded, recordedOk, rfl⟩ := processExecutionPayloadBid_ok computed
  by_cases paid : 0 < signed.message.value
  · obtain ⟨_, _, _, _, rfl⟩ := recordBidPayment_of_pos paid recordedOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at recordedOk
    subst recordedOk
    exact PayloadInputs.refl _

/-- The execution part of a block keeps the mixes. -/
theorem randaoMixes_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    after.randaoMixes = state.randaoMixes :=
  processBlockExecution_of_writes (fun s t => t.randaoMixes = s.randaoMixes) rfl
    (fun one two => two.trans one) (fun ok => (payloadInputs_processWithdrawals ok).randaoMixes)
    (fun _ _ => rfl) computed

/-- From Gloas, a block that succeeds runs each of its steps, each on the state of the last one. -/
theorem processBlock_gloas_ok
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The states after the steps, and the payload the withdrawals read, exist.
    ∃ parented headed withdrawn bidded revealed voted operated, ∃ payload,
      -- The step on the parent payload runs first and takes `state` to `parented`.
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed ∧
      -- The withdrawals take `headed` to `withdrawn`.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- The bid of the block takes `withdrawn` to `bidded`.
      processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded ∧
      -- The RANDAO reveal takes `bidded` to `revealed`.
      processRandao config checks bidded block.body = .ok revealed ∧
      -- Before Heze the vote on the deposit contract takes `revealed` to `voted`.
      (∀ before : fork < .heze, processEth1Data before revealed block.body = .ok voted) ∧
      -- From Heze no step runs in its place.
      (.heze ≤ fork → voted = revealed) ∧
      -- The operations, with the latest header slot of `state`, take `voted` to `operated`.
      processOperations config checks voted block.body state.latestBlockHeader.slot =
        .ok operated ∧
      -- The sync aggregate runs last and takes `operated` to `after`.
      processSyncAggregate config checks operated (Nat.le_trans (by decide) gloas)
        (block.body.syncAggregate (Nat.le_trans (by decide) gloas)) = .ok after := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The execution part runs the withdrawals, then the bid step, which gives its result.
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution bellatrix
  exact ⟨run.input.parented, run.input.headed, execution.withdrawn, execution.result,
    run.input.revealed, run.input.voted, run.operated, _, run.input.parentedOk gloas,
    run.input.headedOk, execution.withdrawnOk _, execution.bidOk gloas, revealedOk,
    run.input.votedOk, run.input.votedSkipped, run.operatedOk, run.syncedOk _⟩

/-- From Gloas, a block runs its parent, header, withdrawal and bid steps in that order. -/
theorem processBlock_steps
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The states after the steps, and the payload the withdrawals read, exist.
    ∃ parented headed withdrawn bidded, ∃ payload,
      -- The step on the parent payload takes `state` to `parented`.
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed ∧
      -- The withdrawals take `headed` to `withdrawn`.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- The bid of the block takes `withdrawn` to `bidded`.
      processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded ∧
      -- The slot of `after` is that of `bidded`.
      after.slot = bidded.slot ∧
      -- The latest block header of `after` is that of `bidded`.
      after.latestBlockHeader = bidded.latestBlockHeader ∧
      -- The latest block hash of `after` is that of `bidded`.
      after.latestBlockHash = bidded.latestBlockHash ∧
      -- The latest bid of `after` is that of `bidded`.
      after.latestExecutionPayloadBid = bidded.latestExecutionPayloadBid := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The execution part runs the withdrawals, then the bid step, which gives its result.
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution bellatrix
  have randao := payloadInputs_processRandao revealedOk
  have voting : PayloadInputs run.input.revealed run.input.voted := by
    by_cases before : fork < .heze
    · exact payloadInputs_processEth1Data (run.input.votedOk before)
    · rw [run.input.votedSkipped (Nat.le_of_not_lt before)]
      exact PayloadInputs.refl _
  have rest := voting.trans <| (payloadInputs_processOperations run.operatedOk).trans <|
    -- The sync aggregate from Altair keeps the inputs too.
    run.syncedStep_of PayloadInputs PayloadInputs.refl fun _ ok =>
      payloadInputsLaws.processSyncAggregate ok
  exact ⟨run.input.parented, run.input.headed, execution.withdrawn, execution.result, _,
    run.input.parentedOk gloas, run.input.headedOk, execution.withdrawnOk _, execution.bidOk gloas,
    rest.slot.trans randao.slot, rest.latestBlockHeader.trans randao.latestBlockHeader,
    rest.latestBlockHash.trans randao.latestBlockHash,
    rest.latestExecutionPayloadBid.trans randao.latestExecutionPayloadBid⟩

/-- From Gloas, a block step that succeeds runs an operations step that succeeds.

The operations read the slot of the parent from the latest block header before the block. -/
theorem processBlock_operations (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ voted operated, processOperations config checks voted block.body
      state.latestBlockHeader.slot = .ok operated := by
  obtain ⟨-, -, -, -, -, voted, operated, -, -, -, -, -, -, -, -, operatedOk, -⟩ :=
    processBlock_gloas_ok gloas computed
  exact ⟨voted, operated, operatedOk⟩

/-- From Gloas, a block leaves its own bid as the latest bid. -/
theorem latestExecutionPayloadBid_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.latestExecutionPayloadBid gloas =
      (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨_, _, _, _, _, _, _, _, bid, -, -, -, kept⟩ := processBlock_steps gloas computed
  rw [kept]
  exact latestExecutionPayloadBid_processExecutionPayloadBid bid

/-- From Gloas, the latest block hash after a block is the parent hash of the latest bid. -/
theorem latestBlockHash_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.latestBlockHash gloas = (after.latestExecutionPayloadBid gloas).parentBlockHash := by
  obtain ⟨_, _, withdrawn, _, _, _, _, _, bid, -, -, hash, kept⟩ :=
    processBlock_steps gloas computed
  obtain ⟨-, -, -, -, parentHash, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bid).1
  rw [hash, kept, latestExecutionPayloadBid_processExecutionPayloadBid bid, parentHash]
  exact congrFun (payloadInputs_processExecutionPayloadBid bid).latestBlockHash gloas

/-- From Gloas, the latest bid after a block has a block hash other than its parent hash. -/
theorem blockHash_ne_parentBlockHash_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    (after.latestExecutionPayloadBid gloas).blockHash ≠
      (after.latestExecutionPayloadBid gloas).parentBlockHash := by
  obtain ⟨_, _, _, _, _, -, -, -, bid, -, -, -, -⟩ := processBlock_steps gloas computed
  -- The bid step rejects a bid whose block hash repeats its parent hash.
  obtain ⟨-, -, -, -, -, distinct, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bid).1
  rw [latestExecutionPayloadBid_processBlock gloas computed]
  exact distinct

/-- From Gloas, a block on an empty parent builds its bid on the latest block hash before it.

The parent is empty when the bid of the block does not build on the block hash of the latest bid. -/
theorem latestBlockHash_of_parentEmpty_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (empty : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash) :
    state.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  obtain ⟨_, _, _, _, _, parentOk, headedOk, withdrawnOk, bidOk, -⟩ :=
    processBlock_steps gloas computed
  -- The bid step asks the bid to build on the latest block hash.
  obtain ⟨-, -, -, -, parentHash, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bidOk).1
  -- On an empty parent the parent step leaves the state as it is.
  rcases processParentExecutionPayload_ok parentOk with ⟨-, -, rfl⟩ | ⟨full, -⟩
  · rw [parentHash]
    exact (congrFun (payloadInputs_processBlockHeader headedOk).latestBlockHash gloas).symm.trans
      (congrFun (payloadInputs_processWithdrawals withdrawnOk).latestBlockHash gloas).symm
  · exact absurd full empty

/-- Two states with one record of the withdrawals that the next payload must carry. -/
private def ExpectedWithdrawalsKept (state after : BeaconState preset fork) : Prop :=
  after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals

private theorem ExpectedWithdrawalsKept.of_writes (step : WritesRegistry state after) :
    ExpectedWithdrawalsKept state after :=
  step.keeps fun _ _ => rfl

/-- Only the withdrawal step writes the record of the expected withdrawals.

So the record satisfies the frame laws of the epoch steps. -/
private theorem expectedWithdrawalsKeptLaws :
    EpochFrameBaseLaws (@ExpectedWithdrawalsKept preset fork) where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := .of_writes (writesRegistry_setValidatorAt set)
  increaseBalance computed := .of_writes (writesRegistry_increaseBalance computed)
  decreaseBalance computed := .of_writes (writesRegistry_decreaseBalance computed)
  initiateValidatorExit computed := .of_writes (writesRegistry_initiateValidatorExit computed)
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  ptcWindow _ _ := rfl
  addValidatorToRegistry added _ := .of_writes (writesRegistry_addValidatorToRegistry added)
  pendingDeposits _ _ _ := rfl

/-- The operations of a block keep the record of the expected withdrawals, at every fork. -/
private theorem expectedWithdrawalsKept_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ExpectedWithdrawalsKept state after := by
  have laws := expectedWithdrawalsKeptLaws (preset := preset) (fork := fork)
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of ExpectedWithdrawalsKept laws.refl (fun one two => laws.trans one two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => laws.processVoluntaryExit ok) (fun ok => laws.processBlsToExecutionChange ok)
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  -- A proposer slashing slashes one validator.
  have proposers := laws.foldlM (fun _ _ _ ok =>
    .of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
    proposersOk
  -- An attester slashing slashes each validator that it can, in turn.
  have attesters := laws.foldlM (fun s _ _ ok => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
    exact foldlM_ok_invariant (fun step => ExpectedWithdrawalsKept s step.1)
      (fun step _ _ before stepOk => by
        obtain ⟨_, slashedAny⟩ := step
        obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepOk
        exact laws.trans before (run.result_of slashedAny (laws.refl _) fun _ _ slashed =>
          .of_writes (writesRegistry_slashValidator slashed)))
      (show ExpectedWithdrawalsKept s (s, false).1 from laws.refl s) folded) attestersOk
  -- An attestation writes flags and a reward from Altair, and a pending attestation before.
  have attested := laws.foldlM (fun s attestation _ ok => by
    by_cases altair : Fork.altair ≤ fork
    · rw [processAttestation_of_altair altair] at ok
      obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
      have last : ExpectedWithdrawalsKept run.raised run.result := by
        rw [run.result_writes]
        rfl
      have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
          ExpectedWithdrawalsKept s (setEpochParticipation s current participation) := by
        intro current participation
        rw [setEpochParticipation_eq]
        rfl
      exact laws.trans (flags _ _) (laws.trans (laws.increaseBalance run.raisedOk) last)
    obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      rw [← rest]
      rfl) attestedOk
  exact laws.trans proposers (laws.trans attesters (laws.trans attested rest))

/-- From Gloas, a block keeps what its withdrawal step records for the payload. -/
theorem payloadExpectedWithdrawals_processBlock
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The states after the steps, and the payload the withdrawals read, exist.
    ∃ parented headed withdrawn, ∃ payload,
      -- The step on the parent payload takes `state` to `parented`.
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed ∧
      -- The withdrawals take `headed` to `withdrawn`.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- The slot of `after` is that of `withdrawn`.
      after.slot = withdrawn.slot ∧
      -- The genesis time of `after` is that of `withdrawn`.
      after.genesisTime = withdrawn.genesisTime ∧
      -- The withdrawals recorded for the payload are those of `withdrawn`.
      after.payloadExpectedWithdrawals = withdrawn.payloadExpectedWithdrawals := by
  have laws := expectedWithdrawalsKeptLaws (preset := preset) (fork := fork)
  obtain ⟨parented, headed, withdrawn, bidded, revealed, voted, operated, payload, parentOk,
    headedOk, withdrawnOk, bidOk, revealedOk, votedOk, votedSkipped, operatedOk, syncedOk⟩ :=
    processBlock_gloas_ok gloas computed
  -- The bid step records the bid and the payment of its builder.
  have bidKept : ExpectedWithdrawalsKept withdrawn bidded := by
    obtain ⟨_, recorded, recordedOk, rfl⟩ := processExecutionPayloadBid_ok bidOk
    by_cases paid : 0 < (block.body.signedExecutionPayloadBid gloas).message.value
    · obtain ⟨_, _, _, _, rfl⟩ := recordBidPayment_of_pos paid recordedOk
      rfl
    · simp only [recordBidPayment, paid, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
        at recordedOk
      subst recordedOk
      rfl
  -- The RANDAO step writes a mix.
  have randaoKept : ExpectedWithdrawalsKept bidded revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq revealedOk
    rfl
  -- Before Heze the vote on the deposit contract writes the votes and the deposit data.
  have voteKept : ExpectedWithdrawalsKept revealed voted := by
    by_cases before : fork < .heze
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (votedOk before)
      rw [← rest]
      rfl
    · rw [votedSkipped (Nat.le_of_not_lt before)]
      exact laws.refl _
  have kept := laws.trans bidKept <| laws.trans randaoKept <| laws.trans voteKept <|
    laws.trans (expectedWithdrawalsKept_processOperations operatedOk)
      (laws.processSyncAggregate syncedOk)
  -- The same steps keep the slot and the genesis time, which the inputs of a payload include.
  have bidInputs := payloadInputs_processExecutionPayloadBid bidOk
  have randaoInputs := payloadInputs_processRandao revealedOk
  have voteInputs : PayloadInputs revealed voted := by
    by_cases before : fork < .heze
    · exact payloadInputs_processEth1Data (votedOk before)
    · rw [votedSkipped (Nat.le_of_not_lt before)]
      exact PayloadInputs.refl _
  have rest := voteInputs.trans <| (payloadInputs_processOperations operatedOk).trans
    (payloadInputsLaws.processSyncAggregate syncedOk)
  exact ⟨parented, headed, withdrawn, payload, parentOk, headedOk, withdrawnOk,
    rest.slot.trans (randaoInputs.slot.trans bidInputs.slot),
    rest.genesisTime.trans (randaoInputs.genesisTime.trans bidInputs.genesisTime), kept⟩

/-- The execution part of a block keeps the latest block header. -/
private theorem latestBlockHeader_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    after.latestBlockHeader = state.latestBlockHeader :=
  processBlockExecution_of_writes (fun s t => t.latestBlockHeader = s.latestBlockHeader) rfl
    (fun one two => two.trans one)
    (fun ok => (payloadInputs_processWithdrawals ok).latestBlockHeader) (fun _ _ => rfl) computed

/-- A block runs its header step on a state with the slot and latest header of the state before it.

Only the parent payload of a block can come first, from Gloas, and it keeps both.

No later step changes the latest block header, so the result has the one that the header step set.
-/
private theorem processBlock_header_split {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ parented headed, parented.slot = state.slot ∧
      parented.latestBlockHeader = state.latestBlockHeader ∧
      processBlockHeader parented block = .ok headed ∧
      after.latestBlockHeader = headed.latestBlockHeader := by
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨parented, headed, withdrawn, _, _, parentOk, headedOk, withdrawnOk, bid, -, header, -,
      -⟩ := processBlock_steps gloas computed
    have kept := payloadInputs_processParentExecutionPayload parentOk
    exact ⟨parented, headed, kept.slot, kept.latestBlockHeader, headedOk,
      header.trans ((payloadInputs_processExecutionPayloadBid bid).latestBlockHeader.trans
        (payloadInputs_processWithdrawals withdrawnOk).latestBlockHeader)⟩
  · obtain ⟨run, rfl⟩ := processBlock_ok computed
    -- Before Gloas no parent payload runs, so the header runs on the state before the block.
    have headedOk := run.input.headedOk
    rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)] at headedOk
    -- Before Bellatrix no execution part runs.
    have executedKept :
        run.input.executed.latestBlockHeader = run.input.headed.latestBlockHeader := by
      by_cases bellatrix : .bellatrix ≤ fork
      · exact latestBlockHeader_processBlockExecution (run.input.executedOk bellatrix)
      · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
    -- From Heze no vote runs.
    have votedKept : run.input.voted.latestBlockHeader = run.input.revealed.latestBlockHeader := by
      by_cases early : fork < .heze
      · exact (payloadInputs_processEth1Data (run.input.votedOk early)).latestBlockHeader
      · rw [run.input.votedSkipped (Nat.le_of_not_lt early)]
    -- Before Altair no sync aggregate runs.
    have syncedKept : run.result.latestBlockHeader = run.operated.latestBlockHeader :=
      run.syncedStep_of (fun s t => t.latestBlockHeader = s.latestBlockHeader) (fun _ => rfl)
        fun _ ok => (payloadInputsLaws.processSyncAggregate ok).latestBlockHeader
    exact ⟨state, run.input.headed, rfl, rfl, headedOk, syncedKept.trans <|
      (payloadInputs_processOperations run.operatedOk).latestBlockHeader.trans <|
        votedKept.trans <|
          (payloadInputs_processRandao run.input.revealedOk).latestBlockHeader.trans executedKept⟩

/-- At every fork, a block leaves its header as the latest block header.

The header holds the slot, the proposer and the parent root of the block, and the root of its body.

Its state root is zero. -/
theorem latestBlockHeader_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ bodyRoot, Serialization.Ssz.SszType.hashTreeRoot block.body = .ok bodyRoot ∧
      after.latestBlockHeader =
        { slot := block.slot, proposerIndex := block.proposerIndex,
          parentRoot := block.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot } := by
  obtain ⟨_, _, -, -, headedOk, header⟩ := processBlock_header_split computed
  obtain ⟨bodyRoot, rooted, rfl⟩ := processBlockHeader_eq headedOk
  exact ⟨bodyRoot, rooted, header⟩

/-- At every fork, a block names the latest block header before it as its parent.

The block is at the slot of the state, after the slot of that header.

Its parent root is the root of that header. -/
theorem processBlock_parentRoot {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    block.slot = state.slot ∧ state.latestBlockHeader.slot < block.slot ∧
      Serialization.Ssz.SszType.hashTreeRoot state.latestBlockHeader = .ok block.parentRoot := by
  obtain ⟨_, _, slot, header, headedOk, -⟩ := processBlock_header_split computed
  obtain ⟨atSlot, newer, -, parent, -⟩ := processBlockHeader_checks headedOk
  rw [header] at newer parent
  exact ⟨atSlot.trans slot, newer, parent⟩

/-- A full parent's payload writes the bit of its slot; the payment and requests keep the record. -/
private theorem applyParentExecutionPayload_writeAvailability
    {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    writeCircular (state.executionPayloadAvailability gloas).bits
      state.latestBlockHeader.slot true = .ok (after.executionPayloadAvailability gloas).bits := by
  obtain ⟨settled, _, _, _, _, exited, _, _, _, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, -, written, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  let laws := KeptLaws.eq (σ := BeaconState preset fork) BeaconState.executionPayloadAvailability
  -- A step that writes only the registry keeps the record of payload availability.
  have viaRegistry : ∀ {s t : BeaconState preset fork}, WritesRegistry s t →
      t.executionPayloadAvailability = s.executionPayloadAvailability :=
    fun step => step.keeps (R := fun s t => t.executionPayloadAvailability =
      s.executionPayloadAvailability) fun _ _ => rfl
  -- The payment keeps the record, and so does each list of requests in turn.
  have kept : exited.executionPayloadAvailability = state.executionPayloadAvailability :=
    laws.trans (show settled.executionPayloadAvailability = state.executionPayloadAvailability by
      rw [settleParentPayment_eq settledOk]) <|
    laws.trans (laws.foldlM (fun _ _ _ s => viaRegistry (writesRegistry_processDepositRequest s))
      depositsOk) <|
    laws.trans (laws.foldlM (fun _ _ _ s => viaRegistry (writesRegistry_processWithdrawalRequest s))
      withdrawalsOk) <|
    laws.trans (laws.foldlM (fun _ _ _ s =>
      viaRegistry (writesRegistry_processConsolidationRequest s)) consolidationsOk) <|
    laws.trans (laws.foldlM (fun _ _ _ s => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders s; rfl) buildersOk)
    (laws.foldlM (fun _ _ _ s => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders s; rfl) exitsOk)
  exact kept ▸ written

/-- From Gloas, the step on the parent payload sets the bit of the slot of a full parent. -/
theorem processParentExecutionPayload_executionPayloadAvailability
    {body : BeaconBlockBody preset fork}
    -- The step on the parent payload takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after)
    -- Any slot.
    (query : Slot) :
    -- The bit of `after` at the slot, taken modulo the length of the record, is as follows.
    (after.executionPayloadAvailability gloas).bits[
        (query % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? =
      -- The bit is set when the bid of the body builds on the payload of the parent.
      if (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (state.latestExecutionPayloadBid gloas).blockHash ∧
        -- And the slot of the parent sits at the same position as the slot.
        state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT =
          query % preset.SLOTS_PER_HISTORICAL_ROOT then some true
      -- Otherwise the bit keeps its value.
      else (state.executionPayloadAvailability gloas).bits[
        (query % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · next empty =>
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst after
    rw [ite_eq_right (fun agrees => empty agrees.1)]
  · next notEmpty =>
    simp only [bind_ok_iff, ensure_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    rw [getElem?_writeCircular_eq_ite (applyParentExecutionPayload_writeAvailability applied)]
    simp only [Decidable.of_not_not notEmpty, true_and]

end EthLib.Consensus
