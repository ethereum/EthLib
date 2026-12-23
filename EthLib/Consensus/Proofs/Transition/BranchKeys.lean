module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: two branches of a chain register validators in one order

From Electra a new validator comes from the queue of pending deposits, as EIP-7251 specifies.

An epoch applies a queued deposit only once the slot of the deposit is finalized.

Take the keys of a registry, then add the new keys of the queue in order.

An epoch does not change that list, whatever part of the queue it applies or postpones.

A block only adds keys at its end.

So two branches with a common finalized prefix register keys of one list, each at its own pace.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls BlockLedger

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The keys that a queue registers -/

/-- Whether the deposit check accepts the signature of a pending deposit. -/
private def accepts (config : Config) (checks : SignatureChecks) (deposit : PendingDeposit) :
    Prop :=
  isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
    deposit.amount deposit.signature = .ok true

open scoped Classical in
/-- The keys after one deposit: a new key with a valid signature goes at the end. -/
private noncomputable def registerKey (config : Config) (checks : SignatureChecks)
    (keys : List BLSPubkey) (deposit : PendingDeposit) : List BLSPubkey :=
  if deposit.pubkey ∉ keys ∧ accepts config checks deposit then keys ++ [deposit.pubkey] else keys

/-- The keys after the deposits of a queue, in order. -/
private noncomputable def registerKeys (config : Config) (checks : SignatureChecks)
    (keys : List BLSPubkey) (queue : List PendingDeposit) : List BLSPubkey :=
  queue.foldl (registerKey config checks) keys

private theorem registerKey_prefix (keys : List BLSPubkey) (deposit : PendingDeposit) :
    keys <+: registerKey config checks keys deposit := by
  unfold registerKey
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private theorem registerKeys_prefix :
    ∀ (queue : List PendingDeposit) (keys : List BLSPubkey),
      keys <+: registerKeys config checks keys queue
  | [], _ => List.prefix_refl _
  | deposit :: rest, keys =>
    (registerKey_prefix keys deposit).trans (registerKeys_prefix rest _)

private theorem registerKeys_append (keys : List BLSPubkey) (one two : List PendingDeposit) :
    registerKeys config checks keys (one ++ two) =
      registerKeys config checks (registerKeys config checks keys one) two :=
  List.foldl_append

/-- Deposits to known keys register nothing, so a queue without them registers the same keys. -/
private theorem registerKeys_filter (keep : PendingDeposit → Bool) :
    ∀ (queue : List PendingDeposit) (keys : List BLSPubkey),
      (∀ deposit ∈ queue, keep deposit = false → deposit.pubkey ∈ keys) →
      registerKeys config checks keys (queue.filter keep) = registerKeys config checks keys queue
  | [], _, _ => rfl
  | deposit :: rest, keys, known => by
    have later := registerKeys_filter keep rest (registerKey config checks keys deposit)
      fun other member dropped => (registerKey_prefix keys deposit).subset
        (known other (List.mem_cons_of_mem _ member) dropped)
    cases kept : keep deposit with
    | true =>
      rw [List.filter_cons_of_pos kept]
      exact later
    | false =>
      have same : registerKey config checks keys deposit = keys :=
        ite_eq_right fun fresh => fresh.1 (known deposit List.mem_cons_self kept)
      rw [List.filter_cons_of_neg (by simp [kept])]
      rw [same] at later
      exact later.trans (congrArg (registerKeys config checks · rest) same.symm)

private theorem registerKeys_of_known {queue : List PendingDeposit} {keys : List BLSPubkey}
    (known : ∀ deposit ∈ queue, deposit.pubkey ∈ keys) :
    registerKeys config checks keys queue = keys := by
  have dropped := registerKeys_filter (config := config) (checks := checks) (fun _ => false) queue
    keys fun deposit member _ => known deposit member
  rw [List.filter_eq_nil_iff.mpr (by simp)] at dropped
  exact dropped.symm

/-- Applying a deposit registers its key as `registerKey` does. -/
private theorem validatorKeys_applyPendingDeposit {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    validatorKeys after = registerKey config checks (validatorKeys state) deposit := by
  cases found : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
  | some position =>
    -- A validator has the key, so the registry stays.
    obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have known : deposit.pubkey ∈ validatorKeys state :=
      List.mem_map.mpr
        ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside), by simpa using holds⟩
    rw [registerKey, ite_eq_right fun fresh => fresh.1 known]
    unfold validatorKeys
    rw [(applyPendingDeposit_known found computed).2]
  | none =>
    -- No validator has the key, so only the signature decides.
    have fresh : deposit.pubkey ∉ validatorKeys state := by
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at found
      simpa [validatorKeys, List.mem_map] using found
    unfold applyPendingDeposit at computed
    simp only [found, bind_ok_iff] at computed
    obtain ⟨verdict, checked, computed⟩ := computed
    cases verdict with
    | true =>
      rw [registerKey, ite_eq_left ⟨fresh, checked⟩]
      simp [validatorKeys, addValidatorToRegistry_validators_eq_push computed, validatorOfDeposit,
        validatorOfRounded]
    | false =>
      cases computed
      rw [registerKey, ite_eq_right fun valid => by
        have := checked.symm.trans valid.2
        simp at this]

private theorem validatorKeys_applyPendingDeposits :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset fork},
      deposits.foldlM (applyPendingDeposit config checks) state = .ok after →
      validatorKeys after = registerKeys config checks (validatorKeys state) deposits
  | [], _, _, computed => by
    cases computed
    rfl
  | _ :: _, _, _, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨_, first, rest⟩ := computed
    rw [validatorKeys_applyPendingDeposits rest, validatorKeys_applyPendingDeposit first]
    rfl

/-! ## The keys that a state registers in the end -/

/-- The keys of the registry, then the new keys of the ready front of the queue.

The front ends at the first deposit that is not ready. -/
private noncomputable def queuedKeys (config : Config) (checks : SignatureChecks)
    (ready : PendingDeposit → Bool) (electra : .pectra ≤ fork) (state : BeaconState preset fork) :
    List BLSPubkey :=
  registerKeys config checks (validatorKeys state)
    ((state.pendingDeposits electra).data.toList.takeWhile ready)

variable {ready : PendingDeposit → Bool} {electra : .pectra ≤ fork}
  {state after : BeaconState preset fork}

private theorem validatorKeys_prefix_queuedKeys :
    validatorKeys state <+: queuedKeys config checks ready electra state :=
  registerKeys_prefix _ _

/-- A front that ends earlier registers a prefix of the keys of the whole queue. -/
private theorem queuedKeys_prefix_all :
    queuedKeys config checks ready electra state <+:
      queuedKeys config checks (fun _ => true) electra state := by
  have whole (queue : List PendingDeposit) : queue.takeWhile (fun _ => true) = queue := by
    simpa using List.takeWhile_append_of_pos (p := fun _ => true) (l₁ := queue) (l₂ := [])
      fun _ _ => rfl
  unfold queuedKeys
  rw [whole]
  conv => rhs; rw [← List.takeWhile_append_dropWhile (p := ready)
    (l := (state.pendingDeposits electra).data.toList), registerKeys_append]
  exact registerKeys_prefix _ _

/-- Deposits added at the end of a queue only add keys at the end. -/
private theorem registerKeys_takeWhile_append_prefix (keys : List BLSPubkey)
    (queue added : List PendingDeposit) :
    registerKeys config checks keys (queue.takeWhile ready) <+:
      registerKeys config checks keys ((queue ++ added).takeWhile ready) := by
  rw [List.takeWhile_append]
  split
  · rename_i whole
    rw [(List.takeWhile_prefix ready).eq_of_length whole, registerKeys_append]
    exact registerKeys_prefix _ _
  · exact List.prefix_refl _

/-- Added deposits that are not ready, or are for known keys, add no key. -/
private theorem registerKeys_takeWhile_append (keys : List BLSPubkey)
    (queue added : List PendingDeposit)
    (idle : ∀ deposit ∈ added, ready deposit = true → deposit.pubkey ∈ keys) :
    registerKeys config checks keys ((queue ++ added).takeWhile ready) =
      registerKeys config checks keys (queue.takeWhile ready) := by
  rw [List.takeWhile_append]
  split
  · rename_i whole
    rw [(List.takeWhile_prefix ready).eq_of_length whole, registerKeys_append]
    exact registerKeys_of_known fun deposit member => (registerKeys_prefix _ _).subset
      (idle deposit ((List.takeWhile_prefix ready).subset member) 
        (List.all_eq_true.mp List.all_takeWhile deposit member))
  · rfl

/-! ## The deposits of an epoch -/

/-- The deposits of an epoch keep the queued keys, when each deposit that it may read is ready. -/
private theorem queuedKeys_processPendingDeposits
    (computed : processPendingDeposits config checks state electra = .ok after)
    (finalized : ∀ deposit : PendingDeposit, deposit.slot.toNat ≤
      state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
        ready deposit = true) :
    queuedKeys config checks ready electra after =
      queuedKeys config checks ready electra state := by
  obtain ⟨nextEpoch, _, _, waitSlot, pass, _, _, _, waitSlotOk, passed, validators, _, queue, _⟩ :=
    processPendingDeposits_pass computed
  obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied passed
  -- The pass reads only deposits up to the finalized slot, so the front holds all that it reads.
  have start := (computeStartSlotAtEpoch_ok_iff.mp (mapError_ok_iff.mp waitSlotOk)).2
  have readReady : ∀ deposit ∈ read, ready deposit = true := fun deposit member =>
    finalized deposit (start ▸ UInt64.le_iff_toNat_le.mp
      (depositWaits_eq_false_iff.mp (facts.noneStop deposit member)).1)
  -- A postponed deposit is for a validator that exits, so its key is known.
  have known : ∀ deposit ∈ read,
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption = some (true, false) →
        deposit.pubkey ∈ validatorKeys state := by
    intro deposit _ exits
    unfold depositTargetStatus at exits
    cases found : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
    | none => simp [found, pure, Except.pure, Except.toOption] at exits
    | some position =>
      obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      exact List.mem_map.mpr
        ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside), by simpa using holds⟩
  -- The registry after holds the keys that the whole read part registers.
  have keys : validatorKeys after = registerKeys config checks (validatorKeys state) read := by
    have same : validatorKeys after = validatorKeys pass.1.state := by
      unfold validatorKeys
      rw [validators]
    rw [same, validatorKeys_applyPendingDeposits facts.applies, facts.appliedFilter]
    exact registerKeys_filter _ _ _ fun deposit member dropped =>
      known deposit member (by simpa using dropped)
  have pending : (after.pendingDeposits electra).data.toList = pass.1.rest ++ moved := by
    rw [queue]
    simpa using facts.pushed
  -- The front before is the read part, then the front of the rest.
  have front : (state.pendingDeposits electra).data.toList.takeWhile ready =
      read ++ pass.1.rest.takeWhile ready :=
    (congrArg (List.takeWhile ready) facts.split).trans (List.takeWhile_append_of_pos readReady)
  unfold queuedKeys
  rw [front, pending, registerKeys_append, ← keys]
  refine registerKeys_takeWhile_append _ _ _ fun deposit member _ => ?_
  rw [facts.movedFilter, List.mem_filter] at member
  rw [keys]
  exact (registerKeys_prefix _ _).subset (known deposit member.1 (by simpa using member.2))

/-! ## The steps that keep the start of the deposit requests -/

/-- A step that keeps the index of the first deposit request. -/
private def StartKept (state after : BeaconState preset fork) : Prop :=
  after.depositRequestsStartIndex = state.depositRequestsStartIndex

private theorem StartKept.refl (state : BeaconState preset fork) : StartKept state state := rfl

private theorem StartKept.trans {first second third : BeaconState preset fork}
    (one : StartKept first second) (two : StartKept second third) : StartKept first third :=
  Eq.trans two one

private theorem startKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : StartKept state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem startKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : StartKept state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact startKept_setBalance set

private theorem startKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : StartKept state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact startKept_setBalance set

private theorem startKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : StartKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

private theorem startKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : StartKept state after :=
  startKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem startKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : StartKept state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact .refl _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

/-- The ordinary steps of an epoch keep the start of the deposit requests. -/
private theorem startKeptLaws : EpochStepLaws (@StartKept preset fork) where
  refl := .refl
  trans := .trans
  setValidatorAt set _ _ _ _ _ := startKept_setValidatorAt set
  increaseBalance := startKept_increaseBalance
  decreaseBalance := startKept_decreaseBalance
  initiateValidatorExit := startKept_initiateValidatorExit
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl

private theorem startKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    StartKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked : StartKept run.marked { run.marked with slashings := run.slashings } := rfl
  rw [run.result_writes]
  exact (startKept_initiateValidatorExit run.exitedOk).trans <|
    (startKept_setValidator run.markedOk).trans <| marked.trans <|
    (startKept_decreaseBalance run.loweredOk).trans <|
    (startKept_increaseBalance run.raisedOk).trans <|
    (startKept_increaseBalance run.whistleblowerPaidOk).trans rfl

private theorem startKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    StartKept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : StartKept run.raised run.result := by
      rw [run.result_writes]
      rfl
    refine StartKept.trans ?_ ((startKept_increaseBalance run.raisedOk).trans last)
    rw [setEpochParticipation_eq]
    rfl
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    rfl

private theorem startKept_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    StartKept state after := by
  refine processBlockExecution_of_writes StartKept (.refl _) .trans (fun withdrawn => ?_)
    (fun _ _ => rfl) computed
  refine processWithdrawals_of StartKept (.refl _) (fun _ applied => ?_) withdrawn
  refine applyExpectedWithdrawals_of_setters StartKept .refl .trans (fun ok => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq ok]
  rfl

/-! ## Quiet steps -/

/-- A step that keeps the slot, the keys, the queue and both indices of the old deposits. -/
private structure Quiet (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  keys : validatorKeys after = validatorKeys state
  queue : after.pendingDeposits = state.pendingDeposits
  index : IndexKept state after
  start : StartKept state after

private theorem Quiet.refl (state : BeaconState preset fork) : Quiet state state :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Quiet.trans {first second third : BeaconState preset fork}
    (one : Quiet first second) (two : Quiet second third) : Quiet first third :=
  ⟨two.slot.trans one.slot, two.keys.trans one.keys, two.queue.trans one.queue,
    one.index.trans two.index, one.start.trans two.start⟩

private theorem Quiet.of_frame (frame : Frame state after) (load : LoadKept state after)
    (index : IndexKept state after) (start : StartKept state after) : Quiet state after :=
  ⟨frame.slot, validatorKeys_eq_of_prefix_size frame.pubkeysPrefix load.1, load.2, index, start⟩

private theorem Quiet.foldlM {α : Type}
    {step : BeaconState preset fork → α → Except TransitionError _} {items : List α}
    (each : ∀ s x t, step s x = .ok t → Quiet s t)
    (computed : items.foldlM step state = .ok after) : Quiet state after :=
  foldlM_ok_rel Quiet .refl .trans each computed

/-- The laws that make the ordinary steps of an epoch and of a block quiet. -/
private theorem quietLaws : EpochStepLaws (fun s t : BeaconState preset fork =>
    BlockFrame s t ∧ LoadKept s t ∧ IndexKept s t ∧ StartKept s t) :=
  blockEpochFrameLaws.toEpochStepLaws.and
    (loadKeptLaws.and (indexKeptLaws.toEpochStepLaws.and startKeptLaws))

private theorem Quiet.of_laws
    (kept : BlockFrame state after ∧ LoadKept state after ∧ IndexKept state after ∧
      StartKept state after) : Quiet state after :=
  .of_frame kept.1.toFrame kept.2.1 kept.2.2.1 kept.2.2.2

/-- A quiet step keeps whether deposits of the old mechanism remain. -/
private theorem Quiet.bridge (quiet : Quiet state after) :
    bridgeDepositsPending after = bridgeDepositsPending state := by
  have index : after.eth1DepositIndex = state.eth1DepositIndex := quiet.index
  have start : after.depositRequestsStartIndex = state.depositRequestsStartIndex := quiet.start
  simp only [bridgeDepositsPending, index, start]

private theorem Quiet.queuedKeys (quiet : Quiet state after) :
    Consensus.queuedKeys config checks ready electra after =
      Consensus.queuedKeys config checks ready electra state := by
  unfold Consensus.queuedKeys
  rw [quiet.keys, quiet.queue]

private theorem quiet_processProposerSlashing {slashing : ProposerSlashing}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Quiet state after :=
  .of_frame (frame_processProposerSlashing computed).toFrame
    (loadKept_processProposerSlashing computed) (indexKept_processProposerSlashing computed)
    (startKept_slashValidator (slashValidator_of_processProposerSlashing computed))

private theorem quiet_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Quiet state after :=
  .of_frame (frame_processAttesterSlashing computed).toFrame
    (loadKept_processAttesterSlashing computed) (indexKept_processAttesterSlashing computed)
    (foldlM_slashIfSlashable_rel StartKept .refl .trans
      (fun _ _ slashed => startKept_slashValidator slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing computed))

private theorem quiet_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Quiet state after :=
  .of_frame (frame_processAttestation computed) (loadKept_processAttestation computed)
    (indexKept_processAttestation computed) (startKept_processAttestation computed)

private theorem quiet_processWithdrawalRequest {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Quiet state after := by
  suffices indices : IndexKept state after ∧ StartKept state after from
    .of_frame (frame_processWithdrawalRequest computed).toFrame
      (loadKept_processWithdrawalRequest computed) indices.1 indices.2
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨indexKeptLaws.initiateValidatorExit exited, startKept_initiateValidatorExit exited⟩
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      -- The result is a pair, so the equation is taken apart by its components.
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact ⟨rfl, rfl⟩
    · cases withdrawn
      exact ⟨rfl, rfl⟩

private theorem quiet_queueConsolidation {sourceIndex targetIndex : ValidatorIndex}
    {source : Validator} (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Quiet state after := by
  suffices indices : IndexKept state after ∧ StartKept state after from
    .of_frame (frame_queueConsolidation found computed).toFrame
      (loadKept_queueConsolidation computed) indices.1 indices.2
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  constructor
  · change run.written.eth1DepositIndex = state.eth1DepositIndex
    rw [written]
    rfl
  · change run.written.depositRequestsStartIndex = state.depositRequestsStartIndex
    rw [written]
    rfl

/-! ## Blocks -/

/-- What a block keeps when no deposit of the old mechanism remains.

None remains after it.

The queued keys only grow at the end.

They stay when a deposit of the slot of the state is not ready. -/
private structure Extends (config : Config) (checks : SignatureChecks)
    (ready : PendingDeposit → Bool) (electra : .pectra ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  bridge : bridgeDepositsPending state = false → bridgeDepositsPending after = false
  grows : queuedKeys config checks ready electra state <+:
    queuedKeys config checks ready electra after
  same : (∀ deposit : PendingDeposit, deposit.slot = state.slot → ready deposit = false) →
    queuedKeys config checks ready electra after = queuedKeys config checks ready electra state

private theorem Quiet.extends (quiet : Quiet state after) :
    Extends config checks ready electra state after :=
  ⟨quiet.slot, fun done => quiet.bridge.trans done, by rw [quiet.queuedKeys],
    fun _ => quiet.queuedKeys⟩

private theorem Extends.trans {first second third : BeaconState preset fork}
    (one : Extends config checks ready electra first second)
    (two : Extends config checks ready electra second third) :
    Extends config checks ready electra first third :=
  ⟨two.slot.trans one.slot, two.bridge ∘ one.bridge, one.grows.trans two.grows,
    fun late => (two.same (one.slot ▸ late)).trans (one.same late)⟩

private theorem Extends.foldlM {α : Type}
    {step : BeaconState preset fork → α → Except TransitionError _} {items : List α}
    (each : ∀ s x t, step s x = .ok t → Extends config checks ready electra s t)
    (computed : items.foldlM step state = .ok after) :
    Extends config checks ready electra state after :=
  foldlM_ok_rel (Extends config checks ready electra) (fun s => (Quiet.refl s).extends)
    .trans each computed

/-- A deposit request puts a deposit of the current slot at the end of the queue. -/
private theorem extends_processDepositRequest {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    Extends config checks ready electra state after := by
  obtain ⟨run, rfl⟩ := processDepositRequest_ok computed
  have queue : (run.result.pendingDeposits electra).data.toList =
      (state.pendingDeposits electra).data.toList ++ [_] :=
    (congrArg Array.toList run.pendingOk).trans Array.toList_push
  refine ⟨rfl, fun done => ?_, ?_, fun late => ?_⟩
  · -- A start index still unset is `2^64 - 1`, so the deposit index is then at least any index.
    unfold bridgeDepositsPending at done ⊢
    split
    · rename_i during
      rw [dite_eq_left during, decide_eq_false_iff_not, UInt64.not_lt] at done
      rw [decide_eq_false_iff_not, UInt64.not_lt]
      change run.depositRequestsStartIndex during.1 ≤ state.eth1DepositIndex
      rw [run.depositRequestsStartIndexBefore during.2]
      split
      · rename_i unset
        rw [unset, UInt64.le_iff_toNat_le] at done
        have top : UNSET_DEPOSIT_REQUESTS_START_INDEX.toNat = 2 ^ 64 - 1 := rfl
        have small := request.index.toNat_lt
        exact UInt64.le_iff_toNat_le.mpr (by omega)
      · exact done
    · rfl
  · unfold queuedKeys
    rw [queue]
    exact registerKeys_takeWhile_append_prefix _ _ _
  · unfold queuedKeys
    rw [queue]
    refine registerKeys_takeWhile_append _ _ _ fun deposit member isReady => ?_
    rw [List.mem_singleton.mp member, late _ rfl] at isReady
    cases isReady

/-- A switch to compounding credentials queues only a deposit for a key of the registry. -/
private theorem extends_switchToCompoundingValidator {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    Extends config checks ready electra state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have switched : Quiet state run.switched := by
    have keys := validatorKeys_setValidator run.switchedOk run.validatorOk rfl
    obtain ⟨_, written⟩ := setValidator_ok run.switchedOk
    refine ⟨?_, keys, ?_, ?_, ?_⟩
    all_goals
      rw [written]
      rfl
  refine switched.extends.trans ?_
  obtain ⟨queued, queuedEq⟩ := queueExcessActiveBalance_steps run.queuedOk
  change Extends config checks ready electra run.switched run.queued
  rw [queuedEq]
  have keys : validatorKeys queued.result = validatorKeys run.switched := by
    unfold validatorKeys
    rw [queued.result_writes]
  have slot : queued.result.slot = run.switched.slot := by rw [queued.result_writes]
  have bridge : bridgeDepositsPending queued.result = bridgeDepositsPending run.switched := by
    unfold bridgeDepositsPending
    rw [queued.result_writes]
  have same : queuedKeys config checks ready electra queued.result =
      queuedKeys config checks ready electra run.switched := by
    unfold queuedKeys
    rw [keys, queued.pendingDeposits_result]
    by_cases above : preset.MIN_ACTIVATION_BALANCE < queued.balance
    · rw [ite_eq_left above, appendWithinLimit_data (queued.pendingOk above), Array.toList_push]
      refine registerKeys_takeWhile_append _ _ _ fun deposit member _ => ?_
      rw [List.mem_singleton.mp member]
      exact List.mem_map.mpr ⟨queued.validator,
        Array.mem_toList_iff.mpr (mem_of_getValidator (queued.validatorOk above)), rfl⟩
    · rw [ite_eq_right above]
  exact ⟨slot, fun done => bridge.trans done, by rw [same], fun _ => same⟩

private theorem extends_processConsolidationRequest {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Extends config checks ready electra state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact (Quiet.refl _).extends
  · exact extends_switchToCompoundingValidator switched
  · exact (quiet_queueConsolidation accepted.sourceAt queued).extends

/-- Before Gloas, a block holds no deposit of the old mechanism when none remains. -/
private theorem expectedDepositCount_of_not_bridgeDepositsPending
    (electra : .pectra ≤ fork) (done : bridgeDepositsPending state = false) :
    expectedDepositCount state = .ok 0 := by
  by_cases fulu : .fusaka ≤ fork
  · exact expectedDepositCount_of_fusaka fulu
  unfold bridgeDepositsPending at done
  rw [dite_eq_left ⟨electra, Nat.lt_of_not_le fulu⟩, decide_eq_false_iff_not] at done
  -- The limit is at most the start index, which is at most the deposit index.
  have reached : ¬ state.eth1DepositIndex <
      min state.eth1Data.depositCount (state.depositRequestsStartIndex electra) := by
    rw [UInt64.lt_iff_toNat_lt] at done ⊢
    rw [UInt64.min_def]
    split
    · rename_i le
      have := UInt64.le_iff_toNat_le.mp le
      omega
    · exact done
  simp only [expectedDepositCount, fulu, electra, ↓reduceIte, ↓reduceDIte, reached]
  rfl

private theorem extends_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (early : fork < .glamsterdam)
    (done : bridgeDepositsPending state = false)
    (computed : processBlock config checks engine state block = .ok after) :
    Extends config checks ready electra state after := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations are quiet.
  have head : Quiet state run.input.result :=
    (OperationsInput.of_run run.input).step_of Quiet .refl .trans
      (fun gloas => absurd gloas notGloas)
      (fun headed => by
        have index := indexKept_processBlockHeader headed
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact ⟨rfl, rfl, rfl, index, rfl⟩)
      (fun _ executed => .of_frame (frame_processBlockExecution executed).toFrame
        (loadKept_processBlockExecution executed) (indexKept_processBlockExecution executed)
        (startKept_processBlockExecution executed))
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨_, _, _, attested, deposited, _, _, expected, count, proposersOk, slashingsOk,
    attestedOk, depositedOk, exitsOk, changesOk, requestsOk⟩ :=
    processOperations_preGloas_folds early run.operatedOk
  -- The block holds no deposit of the old mechanism.
  rw [expectedDepositCount_of_not_bridgeDepositsPending electra (head.bridge.trans done)]
    at expected
  cases expected
  rw [Array.eq_empty_of_size_eq_zero count] at depositedOk
  cases depositedOk
  have votes := (Quiet.foldlM (fun _ _ _ ok => quiet_processProposerSlashing ok) proposersOk).trans
    ((Quiet.foldlM (fun _ _ _ ok => quiet_processAttesterSlashing ok) slashingsOk).trans
      (Quiet.foldlM (fun _ _ _ ok => quiet_processAttestation ok) attestedOk))
  have exits := Quiet.foldlM (fun _ _ _ ok => .of_laws (quietLaws.processVoluntaryExit ok)) exitsOk
  have changes := processBlsToExecutionChanges_step_of Quiet .refl .trans
    (fun ok => .of_laws (quietLaws.processBlsToExecutionChange ok)) changesOk
  -- The requests extend the queue.
  rw [dite_eq_left electra] at requestsOk
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at requestsOk
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := requestsOk
  have requests := (Extends.foldlM (config := config) (checks := checks) (ready := ready)
      (fun _ _ _ ok => extends_processDepositRequest ok) depositsOk).trans
    ((Quiet.foldlM (fun _ _ _ ok => quiet_processWithdrawalRequest ok) withdrawalsOk).extends.trans
      (Extends.foldlM (fun _ _ _ ok => extends_processConsolidationRequest ok) consolidationsOk))
  -- The sync aggregate writes only balances.
  have sync : Quiet run.operated run.result :=
    run.syncedStep_of Quiet .refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact (head.trans (votes.trans (exits.trans changes))).extends.trans
    (requests.trans sync.extends)

/-! ## Slots -/

/-- An epoch keeps the queued keys when each deposit up to its finalized slot is ready. -/
private theorem queuedKeys_processEpoch (early : fork < .glamsterdam)
    (computed : processEpoch config checks state = .ok after)
    (finalized : ∀ deposit : PendingDeposit, deposit.slot.toNat ≤
      after.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
        ready deposit = true) :
    queuedKeys config checks ready electra after = queuedKeys config checks ready electra state ∧
      bridgeDepositsPending after = bridgeDepositsPending state := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  have trace := processEpoch_trace computed
  change EpochTrace _ (.justification :: _) _ _ at trace
  cases trace with
  | cons first rest =>
  rename_i justified
  -- Justification writes neither the registry nor the queue.
  have quiet : Quiet state justified := by
    have edge := EpochStage.action_cases.mp first
    simp only [EpochStage.Edge] at edge
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · have kept := weighJustificationAndFinalization_frame weighed
      rw [← kept]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- Each later stage keeps the finalized checkpoint, and keeps the queued keys below its bound.
  let Kept := fun s t : BeaconState preset fork =>
    t.finalizedCheckpoint = s.finalizedCheckpoint ∧
      bridgeDepositsPending t = bridgeDepositsPending s ∧
      ((∀ deposit : PendingDeposit, deposit.slot.toNat ≤
        s.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat → ready deposit = true) →
        queuedKeys config checks ready electra t = queuedKeys config checks ready electra s)
  have ofQuiet {s t : BeaconState preset fork} (frame : Frame s t) (quiet : Quiet s t) :
      Kept s t := ⟨frame.finalized, quiet.bridge, fun _ => quiet.queuedKeys⟩
  have kept : Kept justified after := by
    refine rest.transport Kept (fun s => ofQuiet (.refl s) (.refl s))
      (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1,
        fun bound => (two.2.2 (one.1 ▸ bound)).trans (one.2.2 bound)⟩)
      fun stage member s t ok => ?_
    have edge := EpochStage.action_cases.mp ok
    cases stage
    case justification => simp [EpochStage.middleStages, EpochStage.tailStages] at member
    case pendingDeposits =>
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
      refine ⟨(frame_processPendingDeposits edge).finalized, ?_,
        queuedKeys_processPendingDeposits edge⟩
      obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
      -- Applying deposits writes neither index of the old mechanism.
      have indices : IndexKept s run.next ∧ StartKept s run.next :=
        foldlM_ok_rel (fun a b => IndexKept a b ∧ StartKept a b) (fun _ => ⟨rfl, rfl⟩)
          (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
          (fun _ _ _ applied => by
            rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨_, added⟩
            · exact ⟨rfl, rfl⟩
            · exact ⟨indexKeptLaws.increaseBalance raised, startKept_increaseBalance raised⟩
            · refine ⟨(addValidatorToRegistry_eth1 added).1, ?_⟩
              obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
              rfl) run.applies
      have index : run.next.eth1DepositIndex = s.eth1DepositIndex := indices.1
      have start : run.next.depositRequestsStartIndex = s.depositRequestsStartIndex := indices.2
      simp only [bridgeDepositsPending, index, start]
    case payments =>
      simp only [EpochStage.Edge, notGloas, ↓reduceDIte] at edge
      exact edge ▸ ofQuiet (.refl _) (.refl _)
    case participation =>
      simp only [EpochStage.Edge] at edge
      split at edge
      · subst edge
        exact ofQuiet (frame_processParticipationFlagUpdates _ _).toFrame
          ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have laws := quietLaws.processParticipationRecordUpdates edge
        exact ofQuiet laws.1.toFrame (.of_laws laws)
    all_goals
      have laws := quietLaws.epochEdge (by simp) ok
      exact ofQuiet laws.1.toFrame (.of_laws laws)
  exact ⟨(kept.2.2 (kept.1 ▸ finalized)).trans quiet.queuedKeys, kept.2.1.trans quiet.bridge⟩

private theorem queuedKeys_advanceSlot (early : fork < .glamsterdam)
    (computed : advanceSlot config checks state = .ok after)
    (finalized : ∀ deposit : PendingDeposit, deposit.slot.toNat ≤
      after.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
        ready deposit = true) :
    queuedKeys config checks ready electra after = queuedKeys config checks ready electra state ∧
      bridgeDepositsPending after = bridgeDepositsPending state := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : Quiet state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have epoched : queuedKeys config checks ready electra run.epoched =
        queuedKeys config checks ready electra run.cached ∧
      bridgeDepositsPending run.epoched = bridgeDepositsPending run.cached := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact queuedKeys_processEpoch early epochedOk finalized
    · rw [same]
      exact ⟨rfl, rfl⟩
  exact ⟨epoched.1.trans cached.queuedKeys, epoched.2.trans cached.bridge⟩

/-! ## Chains -/

/-- What a chain keeps from a state `x` to a later state before Gloas. -/
private structure Reached (config : Config) (checks : SignatureChecks)
    (ready : PendingDeposit → Bool) (x : ForkedBeaconState preset) (electra : .pectra ≤ x.fork)
    (last : ForkedBeaconState preset) : Prop where
  late : .pectra ≤ last.fork
  slot : x.state.slot.toNat ≤ last.state.slot.toNat
  bridge : bridgeDepositsPending last.state = false
  grows : queuedKeys config checks ready electra x.state <+:
    queuedKeys config checks ready late last.state
  same : (∀ deposit : PendingDeposit, x.state.slot.toNat ≤ deposit.slot.toNat →
      ready deposit = false) →
    queuedKeys config checks ready late last.state = queuedKeys config checks ready electra x.state

/-- An upgrade between two forks from Electra to Fulu keeps the queued keys. -/
private theorem queuedKeys_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (electra : .pectra ≤ pre.fork)
    (early : post.val.fork < .glamsterdam) (late : .pectra ≤ post.val.fork) :
    queuedKeys config checks ready late post.val.state =
        queuedKeys config checks ready electra pre.state ∧
      bridgeDepositsPending post.val.state = false := by
  obtain ⟨fork, state⟩ := pre
  have electraFork : .pectra ≤ fork := electra
  -- An upgrade from Gloas or later ends past Gloas.
  have beforeGloas : ¬ .glamsterdam ≤ fork := fun gloas =>
    Nat.not_lt_of_le (Nat.le_trans gloas (Nat.le_of_lt post.property)) early
  cases fork <;> first
    | exact absurd electraFork (by decide)
    | exact absurd (by decide) beforeGloas
    | simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact ⟨rfl, rfl⟩
  case fusaka =>
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)

/-- Each chain before Gloas keeps the queued keys as a prefix.

It keeps them exactly when no deposit from the slot of `x` on is ready. -/
private theorem reached_of_chainSteps {x last : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x last)
    -- The state `x` has the properties that every step of a chain keeps.
    (invariant : Invariant x.state)
    -- It is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism can follow it.
    (bridgeDone : bridgeDepositsPending x.state = false) :
    -- The last state has those properties too.
    Invariant last.state ∧
      -- Assume that it is before Gloas, and that each deposit up to its finalized slot is ready.
      (last.fork < .glamsterdam →
      (∀ deposit : PendingDeposit, deposit.slot.toNat ≤
        last.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
          ready deposit = true) →
      -- Then the chain keeps the queued keys of `x` as a prefix.
      Reached config checks ready x electra last) := by
  induction steps with
  | refl => exact ⟨invariant, fun _ _ =>
      ⟨electra, Nat.le_refl _, bridgeDone, List.prefix_refl _, fun _ => rfl⟩⟩
  | @tail middle last _ step more =>
    obtain ⟨holds, reached⟩ := more
    have forkLe := step.fork_le
    cases step with
    | slot computed =>
      obtain ⟨afterHolds, forward⟩ := advanceSlotAcross_invariant holds computed
      refine ⟨afterHolds, fun early finalized => ?_⟩
      have middleEarly := Nat.lt_of_le_of_lt forkLe early
      -- The finalized epoch does not fall, so what the middle state may read is ready.
      have before := reached middleEarly fun deposit bound => finalized deposit
        (bound.trans (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp forward)))
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      have finalizedSame := processUpgrades_finalized upgraded
      obtain ⟨slotKeys, slotBridge⟩ := queuedKeys_advanceSlot (electra := before.late) middleEarly
        advancedOk (ready := ready) (finalizedSame ▸ finalized)
      -- Each upgrade before Gloas carries the registry and the queue.
      obtain ⟨late, upgradeKept⟩ := processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
        (property := fun u => ∃ late : .pectra ≤ u.fork, u.fork < .glamsterdam →
          queuedKeys config checks ready late u.state =
              queuedKeys config checks ready before.late advanced ∧
            bridgeDepositsPending u.state = false)
        (fun {pre post} ⟨late, kept⟩ stepOk =>
          ⟨Nat.le_trans late (Nat.le_of_lt post.property), fun postEarly =>
            have next := queuedKeys_upgradeNext stepOk late postEarly
              (Nat.le_trans late (Nat.le_of_lt post.property))
            ⟨next.1.trans (kept (Nat.lt_trans post.property postEarly)).1, next.2⟩⟩)
        ⟨before.late, fun _ => ⟨rfl, slotBridge.trans before.bridge⟩⟩ upgraded
      obtain ⟨upgradeKeys, bridge⟩ := upgradeKept early
      have keys := upgradeKeys.trans slotKeys
      have moved : last.state.slot.toNat = middle.state.slot.toNat + 1 := by
        rw [processUpgrades_slot upgraded, advanceSlot_slot advancedOk]
      exact ⟨late, by have := before.slot; omega, bridge, keys ▸ before.grows,
        fun idle => keys.trans (before.same idle)⟩
    | @block fork state after engine signed validateResult computed =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
      have blockOk := run.processedOk
      have frame := frame_processBlock blockOk
      refine ⟨frame.invariant holds, fun early finalized => ?_⟩
      have before := reached early (by simpa only [frame.finalized] using finalized)
      have kept := extends_processBlock (config := config) (checks := checks) (ready := ready)
        (electra := before.late) early before.bridge blockOk
      refine ⟨before.late, ?_, kept.bridge before.bridge, before.grows.trans kept.grows,
        fun idle => (kept.same fun deposit same => ?_).trans (before.same idle)⟩
      · simpa only [kept.slot] using before.slot
      · exact idle deposit (by rw [same]; exact before.slot)

/-- The form of the theorem for the branch with the earlier finalized checkpoint on the right. -/
private theorem validatorKeys_prefix_or_prefix_of_finalized_right
    {x left right : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to the last state of the left branch.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) x left)
    -- Steps of a chain lead from `x` to the last state of the right branch.
    (toRight : Relation.ReflTransGen (ChainStep config checks) x right)
    -- The state `x` has the properties that every step of a chain keeps.
    (invariant : Invariant x.state)
    -- It is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism can follow it.
    (bridgeDone : bridgeDepositsPending x.state = false)
    -- The left branch ends before Gloas.
    (leftEarly : left.fork < .glamsterdam)
    -- The right branch ends before Gloas.
    (rightEarly : right.fork < .glamsterdam)
    -- The finalized epoch of the right branch starts before the slot of `x`.
    (shared : right.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      x.state.slot.toNat) :
    -- The keys of one registry are a prefix of the keys of the other.
    validatorKeys left.state <+: validatorKeys right.state ∨
      validatorKeys right.state <+: validatorKeys left.state := by
  -- On the left every deposit counts as ready, so the queued keys at `x` only grow.
  have onLeft := (reached_of_chainSteps (ready := fun _ => true) toLeft invariant electra
    bridgeDone).2 leftEarly fun _ _ => rfl
  -- On the right only a deposit up to the finalized slot is ready.
  --
  -- That slot is before `x`, so no deposit of the branch itself is ready.
  let ready : PendingDeposit → Bool := fun deposit => decide (deposit.slot.toNat ≤
    right.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
  have onRight := (reached_of_chainSteps (ready := ready) toRight invariant electra
    bridgeDone).2 rightEarly fun _ bound => decide_eq_true bound
  have fixed := onRight.same fun _ late => decide_eq_false (by omega)
  -- Both registries are then prefixes of the queued keys of the left branch.
  have registered : validatorKeys right.state <+:
      queuedKeys config checks ready onRight.late right.state := validatorKeys_prefix_queuedKeys
  rw [fixed] at registered
  exact List.prefix_or_prefix_of_prefix validatorKeys_prefix_queuedKeys
    (registered.trans (queuedKeys_prefix_all.trans onLeft.grows))

/-- **Two branches of a chain register validators in one order**, from Electra until Gloas.

An index in both registries then names one validator, also when it joined after the branches split.

The branches may process deposits at different paces.

For example, they can have different churn, or one can postpone a top-up of a slashed validator.

The result stops before Gloas.

A pending deposit with builder credentials can become a builder at that upgrade (EIP-7732).

Applied before the upgrade, it registers a validator instead.

So a branch that applies it earlier can have another key at the next index. -/
theorem validatorKeys_prefix_or_prefix_of_branches {x left right : ForkedBeaconState preset}
    -- Steps of a chain lead from a common state `x` to the last state of the left branch.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) x left)
    -- Steps of a chain lead from `x` to the last state of the right branch.
    (toRight : Relation.ReflTransGen (ChainStep config checks) x right)
    -- The common state has the properties that every step of a chain keeps.
    (invariant : Invariant x.state)
    -- The common state is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism (EIP-6110) can follow the common state.
    --
    -- In Electra, the deposit index has reached the start index of the deposit requests.
    --
    -- Reaching the deposit count of the last vote is not enough, since a vote can raise that count.
    --
    -- An unset start index is `2^64 - 1`, so an index below that does not meet the premise.
    --
    -- From Fulu a block holds no such deposit, and the premise always holds.
    (bridgeDone : bridgeDepositsPending x.state = false)
    -- The left branch ends before Gloas.
    (leftEarly : left.fork < .glamsterdam)
    -- The right branch ends before Gloas.
    (rightEarly : right.fork < .glamsterdam)
    -- The earlier of the two finalized checkpoints starts before the slot of the common state.
    --
    -- The later one may be on one branch only.
    (finalizedShared :
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat) :
    -- The keys of one registry are a prefix of the keys of the other.
    validatorKeys left.state <+: validatorKeys right.state ∨
      validatorKeys right.state <+: validatorKeys left.state := by
  rcases Nat.le_total left.state.finalizedCheckpoint.epoch.toNat
    right.state.finalizedCheckpoint.epoch.toNat with first | first
  · rw [Nat.min_eq_left first] at finalizedShared
    exact (validatorKeys_prefix_or_prefix_of_finalized_right toRight toLeft invariant electra
      bridgeDone rightEarly leftEarly finalizedShared).symm
  · rw [Nat.min_eq_right first] at finalizedShared
    exact validatorKeys_prefix_or_prefix_of_finalized_right toLeft toRight invariant electra
      bridgeDone leftEarly rightEarly finalizedShared

/-- Two registries that a pair of ordered registries extend hold one key at each shared index.

The four states may be at different forks. -/
theorem pubkey_eq_of_validatorKeys_prefix {f g h k : Fork} {one : BeaconState preset f}
    {other : BeaconState preset g} {left : BeaconState preset h} {right : BeaconState preset k}
    -- The keys of `one` are a prefix of the keys of `left`.
    (oneKeys : validatorKeys one <+: validatorKeys left)
    -- The keys of `other` are a prefix of the keys of `right`.
    (otherKeys : validatorKeys other <+: validatorKeys right)
    -- The keys of `left` are a prefix of the keys of `right`, or the reverse.
    (ordered : validatorKeys left <+: validatorKeys right ∨
      validatorKeys right <+: validatorKeys left)
    -- The registry of `one` holds `v` at the index.
    {i : Nat} {v w : Validator} (foundOne : one.validators.data[i]? = some v)
    -- The registry of `other` holds `w` there.
    (foundOther : other.validators.data[i]? = some w) :
    -- The two validators have one key.
    v.pubkey = w.pubkey := by
  obtain ⟨atLeft, foundLeft, keyLeft⟩ :=
    validators_getElem?_of_validatorKeys_prefix oneKeys foundOne
  obtain ⟨atRight, foundRight, keyRight⟩ :=
    validators_getElem?_of_validatorKeys_prefix otherKeys foundOther
  have same : atLeft.pubkey = atRight.pubkey := by
    rcases ordered with kept | kept
    · obtain ⟨u, found, key⟩ := validators_getElem?_of_validatorKeys_prefix kept foundLeft
      rw [foundRight, Option.some.injEq] at found
      exact found ▸ key.symm
    · obtain ⟨u, found, key⟩ := validators_getElem?_of_validatorKeys_prefix kept foundRight
      rw [foundLeft, Option.some.injEq] at found
      exact found ▸ key
  exact keyLeft.symm.trans (same.trans keyRight)

/-- An index in the registries of two branches names one key, from Electra until Gloas.

The premises are those of `validatorKeys_prefix_or_prefix_of_branches`. -/
theorem pubkey_eq_of_branches {x left right : ForkedBeaconState preset}
    -- Steps of a chain lead from a common state `x` to the last state of the left branch.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) x left)
    -- Steps of a chain lead from `x` to the last state of the right branch.
    (toRight : Relation.ReflTransGen (ChainStep config checks) x right)
    -- The common state has the properties that every step of a chain keeps.
    (invariant : Invariant x.state)
    -- It is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism can follow it.
    (bridgeDone : bridgeDepositsPending x.state = false)
    -- The left branch ends before Gloas.
    (leftEarly : left.fork < .glamsterdam)
    -- The right branch ends before Gloas.
    (rightEarly : right.fork < .glamsterdam)
    -- The earlier of the two finalized checkpoints starts before the slot of the common state.
    (finalizedShared :
      min left.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat)
    -- The left registry holds `v` at the index.
    {i : Nat} {v w : Validator} (foundLeft : left.state.validators.data[i]? = some v)
    -- The right registry holds `w` there.
    (foundRight : right.state.validators.data[i]? = some w) :
    -- The two validators have one key.
    v.pubkey = w.pubkey :=
  pubkey_eq_of_validatorKeys_prefix (List.prefix_refl _) (List.prefix_refl _)
    (validatorKeys_prefix_or_prefix_of_branches toLeft toRight invariant electra bridgeDone
      leftEarly rightEarly finalizedShared) foundLeft foundRight

end EthLib.Consensus
