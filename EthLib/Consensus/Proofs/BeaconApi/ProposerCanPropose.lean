module

public import EthLib.Consensus.Proofs.BeaconApi.OnBlockMainnet
public import EthLib.Consensus.Proofs.HonestBlock
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: a proposer on duty can propose

On mainnet at Fulu before Gloas, the head state goes through the empty slots to the current slot.

It names a registered proposer, whose honest block with no attestation passes the block steps.

Once signed, the proposer's own node adds that block.

Along any chain, the votes on the deposit contract leave room for the vote of the next block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls

/-! ## The votes on the deposit contract along a chain -/

section Votes

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {s t : BeaconState preset fork}

/-- A step that keeps the votes on the deposit contract. -/
private def VotesKept (s t : BeaconState preset fork) : Prop := t.eth1DataVotes = s.eth1DataVotes

private theorem VotesKept.refl (s : BeaconState preset fork) : VotesKept s s := rfl

private theorem VotesKept.trans {u : BeaconState preset fork} (one : VotesKept s u)
    (two : VotesKept u t) : VotesKept s t := Eq.trans two one

/-- A step that writes only the fields of the registry keeps the votes. -/
private theorem VotesKept.of_writes (step : WritesRegistry s t) : VotesKept s t :=
  step.keeps (R := VotesKept) fun _ _ => rfl

/-- A fold keeps the votes when each of its steps does. -/
private theorem VotesKept.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ a x b, step a x = .ok b → VotesKept a b) {items : List α}
    (computed : items.foldlM step s = .ok t) : VotesKept s t :=
  foldlM_ok_rel VotesKept VotesKept.refl (fun one two => one.trans two) each computed

/-- The registry updates keep the votes. -/
private theorem kept_processRegistryUpdates
    (computed : processRegistryUpdates config s = .ok t) : VotesKept s t := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (VotesKept s)
      (fun _ _ _ _ _ before ok => before.trans ?_) (VotesKept.refl s) computed
    obtain ⟨_, -, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
      updateRegistryEntryElectra_steps ok
    · exact .of_writes (writesRegistry_setValidatorAt set)
    · exact .of_writes (writesRegistry_initiateValidatorExit exited)
    · exact .of_writes (writesRegistry_setValidatorAt set)
    · exact VotesKept.refl _
  obtain ⟨_, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  refine (VotesKept.foldlM (fun _ _ _ ok => ?_) updatedOk).trans
    (VotesKept.foldlM (fun _ _ _ ok => ?_) activated)
  · simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, -, _, -, _, markedOk, ok⟩ := ok
    have set := VotesKept.of_writes (writesRegistry_setValidatorAt markedOk)
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact set.trans (.of_writes (writesRegistry_initiateValidatorExit exited))
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ set
  · simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, -, _, _, set⟩ := ok
    exact .of_writes (writesRegistry_setValidator set)

/-- Every stage of an epoch but the reset of the votes keeps them. -/
private theorem kept_stage {stage : EpochStage} (other : stage ≠ .eth1Reset)
    (edge : EpochStage.Edge config checks stage s t) : VotesKept s t := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · unfold VotesKept
      rw [← weighJustificationAndFinalization_frame weighed]
  case eth1Reset => exact absurd rfl other
  case rewards => exact (congrArg BeaconState.eth1DataVotes (processRewardsAndPenalties_frame edge)).trans rfl
  case registry => exact kept_processRegistryUpdates edge
  case slashings => exact (congrArg BeaconState.eth1DataVotes (processSlashings_frame edge)).trans rfl
  case effectiveBalances =>
    exact (congrArg BeaconState.eth1DataVotes (processEffectiveBalanceUpdates_frame edge)).trans rfl
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  all_goals split at edge
  case inactivity.isTrue =>
    exact (congrArg BeaconState.eth1DataVotes (processInactivityUpdates_frame edge)).trans rfl
  case pendingDeposits.isTrue =>
    exact processPendingDeposits_of VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun ok => .of_writes (writesRegistry_applyPendingDeposit ok)) (fun _ _ _ => rfl) edge
  case pendingConsolidations.isTrue =>
    obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq edge
    exact (passPendingConsolidations_of VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun _ => True) (fun _ _ _ lowered raised =>
        (VotesKept.of_writes (writesRegistry_decreaseBalance lowered)).trans
          (.of_writes (writesRegistry_increaseBalance raised))) (fun _ _ => trivial) passed).2
  case payments.isTrue =>
    simp only [processBuilderPendingPayments, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at edge
    obtain ⟨_, _, rfl⟩ := edge
    rfl
  case participation.isFalse =>
    cases edge
    rfl
  case history.isTrue | history.isFalse | syncCommittees.isTrue =>
    first
      | unfold processHistoricalSummariesUpdate at edge
      | unfold processHistoricalRootsUpdate at edge
      | unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals rfl
  case proposerLookahead.isTrue | ptcWindow.isTrue =>
    simp only [processProposerLookahead, processPtcWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    rfl
  case aggregationWindow.isTrue =>
    simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at edge
    obtain ⟨_, _, rfl⟩ := edge
    rfl
  all_goals exact edge ▸ rfl

/-- An epoch transition empties the votes at the end of a voting period, and else keeps them. -/
private theorem epoch_votes (before : fork < .hegota)
    (computed : processEpoch config checks s = .ok t) :
    if (s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) %
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat = 0 then (t.eth1DataVotes before).data.size = 0
      else t.eth1DataVotes = s.eth1DataVotes := by
  have trace := processEpoch_trace computed
  rw [EpochStage.epochStages_eq_cut .eth1Reset] at trace
  obtain ⟨u, head, tail⟩ := EpochTrace.append_iff.mp trace
  have start := head.transport (fun a b => VotesKept a b ∧ b.slot = a.slot)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
    fun k member a b ok => ⟨kept_stage (by rintro rfl; exact absurd member (by decide))
      (EpochStage.action_cases.mp ok), (EpochStage.action_cases.mp ok).slot_eq⟩
  cases tail with
  | cons reset rest =>
    rename_i v
    have last := rest.transport (fun a b => VotesKept a b) (fun _ => rfl)
      (fun one two => one.trans two)
      fun k member a b ok => kept_stage (by rintro rfl; exact absurd member (by decide))
        (EpochStage.action_cases.mp ok)
    have edge := EpochStage.action_cases.mp reset
    simp only [EpochStage.Edge, before, ↓reduceDIte, processEth1DataReset, bind_ok_iff,
      liftAccessor_ok, liftArith, mapError_ok_iff] at edge
    obtain ⟨next, nextOk, edge⟩ := edge
    have nextEpoch : next.toNat = s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
      rw [(addChecked_ok_iff.mp nextOk).2, getCurrentEpoch_toNat, start.2]
      rfl
    split at edge
    · cases edge
    · split at edge
      · rename_i whole
        have whole := congrArg UInt64.toNat whole
        rw [UInt64.toNat_mod, nextEpoch] at whole
        rw [ite_eq_left (by simpa using whole), show t.eth1DataVotes = _ from last]
        cases edge
        rfl
      · rename_i part
        cases edge
        rw [ite_eq_right fun whole => part (UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_mod, nextEpoch]; simpa using whole))]
        exact start.1.trans last

private theorem kept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : VotesKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => VotesKept s step.1)
    (fun step _ next before ok => ?_) (show VotesKept s (s, false).1 from VotesKept.refl s) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (VotesKept.refl _) fun _ _ slashed =>
    .of_writes (writesRegistry_slashValidator slashed))

private theorem kept_processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    VotesKept s t := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : VotesKept run.raised run.result := by
      rw [run.result_writes]
      rfl
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        VotesKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      rfl
    exact (flags _ _).trans ((VotesKept.of_writes (writesRegistry_increaseBalance run.raisedOk)).trans
      last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    unfold VotesKept
    rw [← rest]

private theorem kept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals s capella payload = .ok t) : VotesKept s t := by
  refine processWithdrawals_of VotesKept (VotesKept.refl _) (fun _ applied => ?_) computed
  apply applyExpectedWithdrawals_of_setters VotesKept VotesKept.refl
    (fun one two => one.trans two) ?_ (computed := applied)
  all_goals first
    | exact fun _ _ => rfl
    | intro _ _ _ ok
      obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
      · rfl
      · exact .of_writes (writesRegistry_decreaseBalance lowered)

private theorem kept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    VotesKept s t := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, _, _, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, _, requestedOk, -, rfl⟩
  · rfl
  have paid : VotesKept s settled := by
    unfold VotesKept
    rw [settleParentPayment_eq settledOk]
  have upTo : VotesKept s exited :=
    paid.trans <|
    (VotesKept.foldlM (fun _ _ _ ok => .of_writes (writesRegistry_processDepositRequest ok))
      depositsOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => .of_writes (writesRegistry_processWithdrawalRequest ok))
      withdrawalsOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => .of_writes (writesRegistry_processConsolidationRequest ok))
      consolidationsOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl) buildersOk).trans
    (VotesKept.foldlM (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; rfl) exitsOk)
  have last := processParentVoluntaryExits_rel VotesKept VotesKept.refl
    (fun one two => one.trans two)
    (fun ok => .of_writes (writesRegistry_processVoluntaryExitRequest ok)) requestedOk
  exact Eq.trans last upTo

/-- The operations of a block keep the votes. -/
private theorem kept_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : VotesKept s t := by
  obtain ⟨_, _, _, proposers, attesters, attested, rest⟩ :=
    processOperations_folds_of VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => .of_writes (writesRegistry_initiateValidatorExit
        (processVoluntaryExit_initiates ok)))
      (fun ok => (congrArg BeaconState.eth1DataVotes (processBlsToExecutionChange_frame ok)).trans rfl)
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  exact (VotesKept.foldlM (fun _ _ _ ok => .of_writes
      (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
      proposers).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => kept_processAttesterSlashing ok) attesters).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => kept_processAttestation ok) attested).trans rest

/-- The sync aggregate keeps the votes. -/
private theorem kept_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks s altair aggregate = .ok t) :
    VotesKept s t := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine VotesKept.foldlM (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact .of_writes (writesRegistry_decreaseBalance
      ((applySyncReward_ok_iff_of_unsigned signed).mp ok))
  · obtain ⟨paid, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (VotesKept.of_writes (writesRegistry_increaseBalance paid.raisedOk)).trans
      (.of_writes (writesRegistry_increaseBalance paid.paidOk))

/-- A block adds exactly one vote. -/
private theorem block_votes (before : fork < .hegota) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (computed : processBlock config checks engine s block = .ok t) :
    (t.eth1DataVotes before).data.size = (s.eth1DataVotes before).data.size + 1 := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have paid : VotesKept s run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact kept_processParentExecutionPayload (run.input.parentedOk gloas)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have header : VotesKept run.input.parented run.input.headed := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.input.headedOk
    unfold VotesKept
    rw [same]
  have execution : VotesKept run.input.headed run.input.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact processBlockExecution_of_writes VotesKept (VotesKept.refl _)
        (fun one two => one.trans two) (fun ok => kept_processWithdrawals ok) (fun _ _ => rfl)
        (run.input.executedOk bellatrix)
    · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
      rfl
  have randao : VotesKept run.input.executed run.input.revealed := by
    obtain ⟨_, same⟩ := processRandao_eq run.input.revealedOk
    unfold VotesKept
    rw [same]
  have start : VotesKept s run.input.revealed :=
    ((paid.trans header).trans execution).trans randao
  have voted := (processEth1Data_eq (run.input.votedOk before)).1
  have synced : VotesKept run.operated run.result :=
    run.syncedStep_of VotesKept VotesKept.refl fun _ ok => kept_processSyncAggregate ok
  have last : VotesKept run.input.voted run.result :=
    (kept_processOperations run.operatedOk).trans synced
  rw [show run.result.eth1DataVotes = _ from last, voted, Array.size_push,
    show run.input.revealed.eth1DataVotes = _ from start]

end Votes

section Chain

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade to a fork before Heze carries the votes over. -/
private theorem upgradeNext_votes {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : pre.fork < .hegota)
    (later : post.val.fork < .hegota) :
    (post.val.state.eth1DataVotes later).data.size = (pre.state.eth1DataVotes early).data.size := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨_, rfl, _⟩ := foldlM_translateAttestation folded
    rfl
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, excess⟩ := upgraded
    have one := VotesKept.foldlM (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        refine (VotesKept.of_writes (writesRegistry_setBalance set₁)).trans
          ((VotesKept.of_writes (writesRegistry_setValidator set₂)).trans ?_)
        rfl) queued
    have two := VotesKept.foldlM (fun _ _ _ ok => by
        rename_i a index b
        unfold queueCompoundingExcess at ok
        cases found : a.validators.data[index]? with
        | none =>
          simp only [found, pure, Except.pure, Except.ok.injEq] at ok
          exact ok ▸ VotesKept.refl _
        | some validator =>
          simp only [found] at ok
          by_cases compounding : hasCompoundingWithdrawalCredential validator
          · rw [ite_eq_left compounding] at ok
            exact .of_writes (writesRegistry_queueExcessActiveBalance (liftAccessor_ok.mp ok))
          · rw [ite_eq_right compounding] at ok
            cases ok
            rfl) excess
    exact congrArg (fun votes => (votes (by decide)).data.size) (one.trans two)
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, onboardBuildersFromPendingDeposits, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, _, _, ⟨_, _⟩, folded, rfl⟩ := upgraded
    rw [← Array.foldlM_toList] at folded
    have one := foldlM_ok_rel
      (fun a b : BeaconState preset .glamsterdam × Array PendingDeposit => VotesKept a.1 b.1)
      (fun _ => VotesKept.refl _) (fun one two => VotesKept.trans one two)
      (fun a deposit b ok => by
        obtain ⟨a, kept⟩ := a
        unfold onboardDeposit at ok
        dsimp only at ok
        by_cases plain : isBuilderWithdrawalCredential deposit.withdrawalCredentials = false
        · rw [ite_eq_left plain] at ok
          cases ok
          rfl
        rw [ite_eq_right plain] at ok
        cases found : findBuilderByPubkey a (by decide) deposit.pubkey with
        | some index =>
          simp only [found, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨_, _, _, _, rfl⟩ := ok
          rfl
        | none =>
          simp only [found, bind_ok_iff] at ok
          obtain ⟨_, _, ok⟩ := ok
          split at ok
          · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
            obtain ⟨_, added, rfl⟩ := ok
            obtain ⟨_, rfl⟩ := addBuilderToRegistry_builders added
            rfl
          · split at ok
            · cases ok
              rfl
            · simp only [bind_ok_iff] at ok
              obtain ⟨_, _, ok⟩ := ok
              split at ok <;>
              · cases ok
                rfl) folded
    exact congrArg (fun votes => (votes (by decide)).data.size) one
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd later (Nat.lt_irrefl _)
  case hegota => exact absurd early (Nat.lt_irrefl _)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- At most one vote for each slot of the voting period before the slot of the state.

The slot of the state counts too, once its block is in. -/
private def Room (forked : ForkedBeaconState preset) : Prop :=
  forked.state.latestBlockHeader.slot ≤ forked.state.slot ∧
  ∀ before : forked.fork < .hegota, (forked.state.eth1DataVotes before).data.size ≤
    forked.state.slot.toNat %
        (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      if forked.state.latestBlockHeader.slot = forked.state.slot then 1 else 0

/-- One slot, with the upgrades due, keeps the room. -/
private theorem room_slot {forked after : ForkedBeaconState preset}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (room : Room forked) (computed : advanceSlotAcross config checks forked = .ok after) :
    Room after := by
  obtain ⟨moved, -, -, _, -, header⟩ := advanceSlotAcross_cases computed
  have headerSlot : after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
    rw [header]
    split <;> rfl
  have below := UInt64.le_iff_toNat_le.mp room.1
  have older : after.state.latestBlockHeader.slot ≠ after.state.slot := fun same => by
    have := congrArg UInt64.toNat same
    rw [headerSlot] at this
    omega
  refine ⟨UInt64.le_iff_toNat_le.mpr (by rw [headerSlot]; omega), fun late => ?_⟩
  rw [ite_eq_right older, moved, Nat.add_zero]
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  -- The upgrades due at the slot carry the votes.
  have carried : ∃ early : forked.fork < .hegota, (after.state.eth1DataVotes late).data.size =
      (advanced.eth1DataVotes early).data.size := by
    have := processUpgrades_induction (forked := ⟨forked.fork, advanced⟩)
      (property := fun z : ForkedBeaconState preset => ∀ late : z.fork < .hegota,
        ∃ early : forked.fork < .hegota, (z.state.eth1DataVotes late).data.size =
          (advanced.eth1DataVotes early).data.size)
      (fun {pre post} held ok late => by
        have before : pre.fork < .hegota := Nat.lt_trans post.property late
        obtain ⟨early, same⟩ := held before
        exact ⟨early, (upgradeNext_votes ok before late).trans same⟩)
      (fun late => ⟨late, rfl⟩) upgraded
    exact this late
  obtain ⟨early, carried⟩ := carried
  rw [carried]
  have bound := room.2 early
  have one : (if forked.state.latestBlockHeader.slot = forked.state.slot then 1 else 0) ≤ 1 := by
    split <;> omega
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have cached : VotesKept forked.state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    unfold VotesKept
    rw [same]
  have cachedSlot := (frame_processSlot run.cachedOk).slot
  have slotsPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => slots (UInt64.toNat_inj.mp zero)
  have next := run.next_toNat
  generalize slotIs : forked.state.slot.toNat = n at *
  -- Off the end of a period, the position in the period grows by one.
  have grows : (n + 1) % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
        preset.SLOTS_PER_EPOCH.toNat) ≠ 0 →
      (n + 1) % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) =
        n % (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) + 1 := by
    generalize preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat = p
    intro inside
    rcases Nat.eq_zero_or_pos p with rfl | pos
    · simp only [Nat.mod_zero]
    have split := Nat.div_add_mod n p
    have small := Nat.mod_lt n pos
    generalize n % p = r at *
    generalize n / p = q at *
    subst split
    by_cases last : r + 1 = p
    · exact absurd (by rw [Nat.add_assoc, last, Nat.mul_add_mod, Nat.mod_self]) inside
    · rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases boundary : run.next % preset.SLOTS_PER_EPOCH = 0
  · have epoch : processEpoch config checks run.cached = .ok run.epoched := by
      rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, ok⟩ | ⟨off, -⟩
      · exact ok
      · exact absurd boundary off
    have votes := epoch_votes early epoch
    rw [cachedSlot, slotIs] at votes
    split at votes
    · rw [show (run.result.eth1DataVotes early).data.size = 0 from votes]
      exact Nat.zero_le _
    · rename_i inside
      have whole : (n + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        have := congrArg UInt64.toNat boundary
        rwa [UInt64.toNat_mod, next] at this
      rw [grows fun zero => inside (by
        rw [← Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero whole)]
        obtain ⟨k, multiple⟩ := Nat.dvd_of_mod_eq_zero zero
        rw [multiple, Nat.mul_comm preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ slotsPos, Nat.mul_mod_right])]
      rw [show run.result.eth1DataVotes = _ from votes.trans cached]
      omega
  · have same : run.epoched = run.cached := by
      rcases processEpochIfLastSlot_cases run.epochedOk with ⟨on, -⟩ | ⟨-, same⟩
      · exact absurd on boundary
      · exact same
    rw [grows fun zero => boundary (UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_mod, next]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _)
        (Nat.dvd_of_mod_eq_zero zero))))]
    rw [show run.result.eth1DataVotes = _ from
      (congrArg BeaconState.eth1DataVotes same).trans cached]
    omega

/-- A block keeps the room. -/
private theorem room_block {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (room : Room ⟨fork, state⟩)
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    Room ⟨fork, after⟩ := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
  have processed := run.processedOk
  have slot := processBlock_slot processed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
  have checksOk := processBlock_parentRoot processed
  have atSlot : run.processed.latestBlockHeader.slot = run.processed.slot := by
    rw [header, slot]
    exact checksOk.1
  refine ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq (congrArg UInt64.toNat atSlot)),
    fun before => ?_⟩
  have old := room.2 before
  have older : state.latestBlockHeader.slot ≠ state.slot := fun same => by
    have newer := checksOk.2.1
    rw [checksOk.1, same] at newer
    exact absurd newer (UInt64.lt_irrefl _)
  dsimp only at old ⊢
  rw [ite_eq_right older] at old
  rw [show run.result = run.processed from rfl, ite_eq_left atSlot, block_votes before processed,
    slot]
  omega

/-- Every chain from a state with the room keeps it. -/
private theorem room_chain {anchor last : ForkedBeaconState preset}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (room : Room anchor) (run : Relation.ReflTransGen (ChainStep config checks) anchor last) :
    Room last := by
  induction run with
  | refl => exact room
  | tail _ step held =>
    cases step with
    | slot ok => exact room_slot slots held ok
    | block engine signed validateResult ok => exact room_block held ok

/-- After any chain and the empty slots to a later slot, the votes have room for one more.

The anchor of the chain must hold at most one vote for each slot of its voting period so far. -/
private theorem votes_room {anchor last ready : ForkedBeaconState preset}
    -- A voting period has at least one slot.
    (period : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0) (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The anchor has at most one vote for each slot of its period, its own slot once it has a block.
    (few : ∀ before : anchor.fork < .hegota, (anchor.state.eth1DataVotes before).data.size ≤
      anchor.state.slot.toNat %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
        if anchor.state.latestBlockHeader.slot = anchor.state.slot then 1 else 0)
    -- The latest block of the anchor is not after its slot.
    (header : anchor.state.latestBlockHeader.slot ≤ anchor.state.slot)
    -- Any slots, upgrades and blocks lead from the anchor to `last`.
    (run : Relation.ReflTransGen (ChainStep config checks) anchor last)
    -- The slots from `last` to a later slot give `ready`.
    {slot : Slot} (computed : processSlotsAcross config checks last slot = .ok ready)
    (before : ready.fork < .hegota) :
    -- The votes of `ready` leave room for one more in the period.
    (ready.state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  have positive : 0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_pos (Nat.pos_of_ne_zero fun zero => period (UInt64.toNat_inj.mp zero))
      (Nat.pos_of_ne_zero fun zero => slots (UInt64.toNat_inj.mp zero))
  have room := room_chain slots ⟨header, few⟩ run
  obtain ⟨later, advanced⟩ := processSlotsAcross_ok_iff.mp computed
  have readyRoom := room_chain slots room (advanceSlotsAcross_chainSteps advanced)
  -- The slots up to a later slot keep the slot of the latest block, which is then earlier.
  have kept := relation_of_advanceSlotsAcross
    (fun a b : ForkedBeaconState preset =>
      b.state.latestBlockHeader.slot = a.state.latestBlockHeader.slot ∧
        a.state.slot.toNat ≤ b.state.slot.toNat)
    (fun _ => ⟨rfl, Nat.le_refl _⟩)
    (fun one two => ⟨two.1.trans one.1, Nat.le_trans one.2 two.2⟩)
    (fun ok => by
      obtain ⟨moved, -, -, _, -, header⟩ := advanceSlotAcross_cases ok
      refine ⟨?_, by omega⟩
      rw [header]
      split <;> rfl) advanced
  have reached := (processSlotsAcross_slot computed).2
  have open_ : ready.state.latestBlockHeader.slot ≠ ready.state.slot := fun same => by
    rw [kept.1, reached] at same
    exact absurd (UInt64.le_iff_toNat_le.mp room.1)
      (Nat.not_le.mpr (by rw [same]; exact UInt64.lt_iff_toNat_lt.mp later))
  have bound := readyRoom.2 before
  rw [ite_eq_right open_] at bound
  exact Nat.lt_of_le_of_lt bound (Nat.mod_lt _ positive)

end Chain

/-! ## The honest block of the proposer -/

section Block

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- At Fulu, the operations of an honest block with no attestation change nothing. -/
private theorem operations_honest (fulu : .fusaka ≤ fork) (gloas : fork < .glamsterdam)
    {input state : BeaconState preset fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock preset fork} {parentSlot : Slot}
    (honest : HonestBlock config state key vrfSeed block)
    (noVotes : block.body.attestations.data = #[]) :
    processOperations config checks input block.body parentSlot = .ok input := by
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have heze : fork < .hegota := Nat.lt_trans gloas (by decide)
  have noDeposits := honest.deposits_eq_empty_of_fusaka fulu heze
  have counted : ∀ before : fork < .hegota,
      expectedDepositCount input before = .ok (block.body.deposits before).data.size :=
    fun before => by rw [expectedDepositCount_of_fusaka fulu, noDeposits]; rfl
  obtain ⟨deposits, withdrawals, consolidations⟩ := honest.requests ⟨electra, gloas⟩
  unfold processOperations
  simp only [late, ↓reduceDIte, counted, honest.proposerSlashings, honest.attesterSlashings,
    noVotes, noDeposits, honest.voluntaryExits, Array.foldlM_empty, ensure, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  have changed : processBlsToExecutionChanges config checks input block.body = .ok input := by
    rw [processBlsToExecutionChanges, BeaconBlockBody.credentialChanges_eq_empty honest.changes]
    rfl
  rw [changed]
  simp only [electra, ↓reduceDIte, processExecutionRequests, deposits, withdrawals,
    consolidations, Array.foldlM_empty, bind, Except.bind, pure, Except.pure]

/-- At Fulu, an honest block spends nothing and is within the mainnet limits. -/
private theorem honest_spends {fork : Fork} (fulu : .fusaka ≤ fork) (gloas : fork < .glamsterdam)
    {state : BeaconState Preset.mainnet fork} {key : Signatures.SecretKey} {vrfSeed : Bytes32}
    {block : BeaconBlock Preset.mainnet fork} (honest : HonestBlock config state key vrfSeed block) :
    BlockBounded BlockLimits.mainnet block.body ∧
      ∀ spent : ChainSpend, spent + blockSpend block.body = spent := by
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have heze : fork < .hegota := Nat.lt_trans gloas (by decide)
  have noDeposits := honest.deposits_eq_empty_of_fusaka fulu heze
  obtain ⟨deposits, withdrawals, consolidations⟩ := honest.requests ⟨electra, gloas⟩
  have amount : blockDepositAmount block.body = 0 := by
    simp [blockDepositAmount, late, heze, electra, noDeposits, deposits]
  have joins : blockDepositCount block.body = 0 := by
    simp [blockDepositCount, gloas, noDeposits]
  have load : blockLoadBound block.body = 0 := by
    simp [blockLoadBound, joins, blockRequestCount, late, electra, deposits, consolidations]
  have slashings : blockSlashingCount block.body = 0 := by
    simp [blockSlashingCount, honest.proposerSlashings, honest.attesterSlashings]
  have requests : blockWithdrawalRequests block.body = [] := by
    simp [blockWithdrawalRequests, late, electra, withdrawals]
  refine ⟨⟨by omega, by omega, by omega, by omega,
    by rw [requests]; exact Nat.zero_le _⟩, fun spent => ?_⟩
  rw [show blockSpend block.body = 0 by rw [blockSpend, amount, load]; rfl]
  cases spent
  rfl

/-- On mainnet the reward of a sync committee member has a value, within the budget. -/
private theorem reward_exists {state : BeaconState Preset.mainnet fork}
    (within : state.RegistryWithinLimit) (light : effectiveBalanceSum state ≤ 2 ^ 57) :
    ∃ reward, syncParticipantReward state = .ok reward := by
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok within
    (Nat.lt_of_le_of_lt light (by decide))
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  have small : per.toNat ≤ 2023908 := by
    refine perLe.trans ?_
    rw [increment, factor]
    have root : 31622 ≤ (10 ^ 9 : Nat).sqrt := Nat.le_sqrt.mpr (by decide)
    exact (Nat.div_le_div_left root (by decide)).trans (by decide)
  have totalLe : total.toNat ≤ 2 ^ 57 := by
    rcases bounded with rfl | le
    · rw [increment]
      decide
    · exact le.trans light
  have many : (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ 144115189 := by
    rw [UInt64.toNat_div, increment]
    omega
  have product := Nat.mul_le_mul small many
  have baseFits : per.toNat * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat <
      2 ^ 64 := by omega
  have weightedFits : (per * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT)).toNat *
      SYNC_REWARD_WEIGHT.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt baseFits, show SYNC_REWARD_WEIGHT.toNat = 2 from rfl]
    omega
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
  exact ⟨_, total, totalOk, per, perOk, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.mulChecked_of_lt baseFits, _, Uint64.mulChecked_of_lt weightedFits, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩⟩

end Block

/-! ## The proposal -/

section Main

variable {fork : Fork} {store : Store Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}

private instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
private instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT_PQ.toNat := ⟨by decide⟩

/-- On mainnet at Fulu before Gloas, the proposer on duty can propose on the head.

The head state goes through the empty slots to the current slot and names a registered proposer.

The honest block of that proposer, with no attestation, passes the block steps.

Once signed, with its data available, the proposer's own node adds it. -/
theorem Store.ForwardReachableWith.proposer_can_propose_mainnet
    -- The fork is Fulu.
    (fulu : .fusaka ≤ fork) (gloas : fork < .glamsterdam)
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- A run of slots, upgrades and blocks takes a genesis state to the anchor state.
    {genesisState : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet .bls genesisState)
    (run : Run Config.mainnet .bls genesisState ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of its state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state records the header of the anchor block, with a zero state root.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- Every target participation flag in the anchor state comes from a vote.
    (flags : TargetFlagsVoted Set.univ anchorState)
    -- The anchor state holds at most one deposit vote for each slot of its voting period so far.
    (votesFew : ∀ before : fork < .hegota, (anchorState.eth1DataVotes before).data.size ≤
      anchorState.slot.toNat % (Preset.mainnet.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
        Preset.mainnet.SLOTS_PER_EPOCH.toNat) + 1)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The fork of the current epoch is `fork`.
    (atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) =
      fork)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- The shuffling dependent slot of the current epoch is `dependent`.
    {dependent : Slot} (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block is at or before it.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- Each held block is before the current slot.
    (open_ : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.slot < current)
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.stateRoot ≠ Vector.replicate 32 0)
    -- For each held state, with the empty slots after it up to the current slot:
    (states : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        -- The blocks of the chain to the state spend at most the mainnet allowance.
        (∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
          count spent ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance) ∧
        -- On those slots, the signers hold at most the active balance.
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
        -- On those slots, the random draws of the epoch transitions end.
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    (justifiedHeld : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- The filtered node tree is not empty.
    (viable : store.getFilteredNodeTree Config.mainnet fork ≠ .ok [])
    -- The finalized epoch is not genesis, where the head filter skips the finalized block.
    (past : store.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH) :
    -- The store has a head, whose state goes through the empty slots and names a proposer.
    ∃ (head : ForkChoiceNode) (state slotted : BeaconState Preset.mainnet fork)
      (proposer : ValidatorIndex) (validator : Validator),
      store.getHead Config.mainnet fork = .ok head ∧
      store.blockStates[head.root]? = some ⟨fork, state⟩ ∧
      processSlots Config.mainnet .bls state current = .ok slotted ∧
      getBeaconProposerIndex slotted = .ok proposer ∧
      getValidator slotted proposer = .ok validator ∧
      -- Let the proposer be unslashed, and the active balance more than 1.5 ETH.
      (validator.slashed = false →
        (∀ total, getTotalActiveBalance slotted = .ok total →
          3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) →
        -- Take an honest block for this state, with no attestation, made with its secret key.
        ∀ (sources : BlockSources Preset.mainnet fork) (key : Signatures.SecretKey)
          (vrfSeed : Bytes32) (block : BeaconBlock Preset.mainnet fork),
          HonestBlock Config.mainnet slotted key vrfSeed block →
          block.body.attestations.data = #[] →
          validator.pubkey = Signatures.skToPk key →
          -- Its execution part passes after its header, an assumption.
          (∀ headed, processBlockHeader slotted block = .ok headed →
            ∀ bellatrix : .bellatrix ≤ fork, ∃ executed, processBlockExecution Config.mainnet
              .bls sources.engine headed block.body bellatrix = .ok executed) →
          -- Then the block builds on the head, it passes, and its state has a root.
          block.parentRoot = head.root ∧ ∃ after stateRoot,
            processBlock Config.mainnet .bls sources.engine slotted block = .ok after ∧
            SszType.hashTreeRoot after = .ok stateRoot ∧
            -- Signed with that state root, and with its data available, the node adds it.
            ∀ (signed : SignedBeaconBlock Preset.mainnet fork) (root : Root),
              signed.message = { block with stateRoot } →
              SszType.hashTreeRoot signed.message = .ok root →
              verifyBlockSignature Config.mainnet .bls slotted signed = .ok true →
              validateDataAvailability Config.mainnet sources signed.message root = .ok () →
              ∃ added, store.onBlock Config.mainnet .bls sources signed = .ok added) := by
  have consensus : fork.consensus = fork := atFork ▸ Config.consensusForkAtEpoch_consensus _
  have early := Config.lt_nextConsensusFork_of_consensusForkAtEpoch (by decide) atFork
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have beforePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have reachable := reached.reachable
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have allowance := fun root state found => (states root state found).1
  have signers := fun root state found => (states root state found).2.1
  have draws := fun root state found => (states root state found).2.2
  obtain ⟨bodyRoot, body, tiedEq⟩ := tied
  obtain ⟨advance, head, headOk⟩ := reached.heldStates_advance_and_head_mainnet gloas consensus
    (UInt64.le_of_eq anchorSlot) boundary unknown started holds currentOk early within bounded
    allowance signers draws justifiedHeld
  -- The block and the state of the head.
  obtain ⟨headBlock, headKnown⟩ := Store.getHead_known headOk
  obtain ⟨tipBlock, rfl⟩ := reachable.block_of_fork headKnown
  obtain ⟨state, held, -⟩ := reached.blockStatesFromParents headKnown
  have header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot := by
    rw [tiedEq]
    exact ⟨rfl, rfl, rfl, body⟩
  obtain ⟨tipSlot, headerSlot, headerProposer, headerParent, headerBody⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot header headKnown held
  have later : state.slot < current := tipSlot ▸ open_ _ _ headKnown
  obtain ⟨slotted, slottedOk⟩ := advance _ _ _ held later (UInt64.le_refl _)
  have atSlot := (processSlots_slot slottedOk).2
  -- The run from genesis to the state at the current slot names a registered proposer.
  obtain ⟨current', clock', -, statesLe⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans clock')
  obtain ⟨toHead⟩ := reachable.nonempty_run_of_blockState reached.blockStatesFromParents
    (fun next scheduled _ _ found =>
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ found)).trans_lt (early next scheduled)) held
  obtain ⟨toSlot⟩ := run_of_processSlots slottedOk early
  have whole := (run.append toHead).append toSlot
  obtain ⟨proposer, proposes, registered⟩ :=
    whole.getBeaconProposerIndex_ok (by decide) genesis fulu
  obtain ⟨validator, found⟩ : ∃ validator, getValidator slotted proposer = .ok validator :=
    ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem registered)⟩
  refine ⟨head, state, slotted, proposer, validator, headOk, held, slottedOk, proposes, found, ?_⟩
  intro unslashed large sources key vrfSeed block honest noVotes owned executes
  have blockSlot : block.slot = current := honest.slot.trans atSlot
  have blockProposer : block.proposerIndex = proposer :=
    Except.ok.inj (honest.proposer.symm.trans proposes)
  subst blockProposer
  -- The state at the current slot keeps the facts of a chain.
  obtain ⟨number, spent, reaches⟩ := reached.chain_of_held slots (UInt64.le_of_eq anchorSlot)
    consensus currentOk early bounded signers held
  have spentLe := allowance _ _ held _ _ reaches
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  have conditions := (chainConditions_mainnet started).spend spentLe
  have parentHolds := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe ((Nat.div_le_div_right ahead.le).trans within)
  have across : processSlotsAcross Config.mainnet .bls ⟨fork, state⟩ current =
      .ok ⟨fork, slotted⟩ := by
    rw [processSlotsAcross_of_before early, slottedOk]
    rfl
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  obtain ⟨-, advancedAcross⟩ := processSlotsAcross_ok_iff.mp across
  have slottedHolds := ChainHolds.of_advanceSlotsAcross conditions (Nat.le_refl _) _ parentHolds
    (by dsimp only; rw [Nat.add_sub_cancel' ahead.le]; exact within)
    (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
    (.of_lt_pq (by dsimp only; rw [Nat.add_sub_cancel' ahead.le, far]; omega)) advancedAcross
  have light : effectiveBalanceSum slotted ≤ 2 ^ 57 :=
    ChainHolds.effectiveBalanceSum_le conditions slottedHolds (by rw [atSlot]; exact within)
  -- The latest header is that of the head block, whose root is the head.
  have unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
    by_cases same : tipBlock = anchorBlock
    · obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents headKnown
      simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at keptFound
      rw [keptFound, isAnchor same, tiedEq]
    · obtain ⟨-, -, bodyRoot, -, header⟩ := reachable.blockState_header headKnown held same
      rw [header]
  have filled := processSlots_latestBlockHeader_of_zero unfilled
    (reachable.blockState_root headKnown held) (nonzero _ _ headKnown) slottedOk
  have parentHead : SszType.hashTreeRoot slotted.latestBlockHeader = .ok head.root := by
    rw [filled]
    have rooted := (BeaconBlock.hashTreeRoot_header headerBody).trans (reachable.root headKnown)
    simp only [headerSlot, headerProposer, headerParent]
    exact rooted
  have blockParent : block.parentRoot = head.root :=
    Except.ok.inj (honest.parent.symm.trans parentHead)
  have fresh : slotted.latestBlockHeader.slot < slotted.slot := by
    rw [filled, atSlot]
    exact headerSlot ▸ tipSlot ▸ later
  -- The votes on the deposit contract have room for the vote of the block.
  have votesRoom := votes_room (by decide) (by decide)
    (fun before => by
      dsimp only
      rw [ite_eq_left (by rw [tiedEq]; exact anchorSlot)]
      exact votesFew before)
    (by dsimp only; rw [tiedEq]; exact UInt64.le_of_eq anchorSlot) toHead.chainSteps across
  -- The steps before the operations pass, and the operations change nothing.
  have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) fulu, beforePq⟩
  have beforeHeze : fork < .hegota := Nat.lt_trans gloas (by decide)
  obtain ⟨input, startedOk, -, kept⟩ := stateBeforeOperations_honestBlock (checks := .bls)
    (engine := sources.engine) (by decide) (fun _ => rfl) honest
    ⟨validator, found, fun _ => owned, unslashed⟩
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq)) fresh votesRoom (by decide)
    (fun late => absurd late notGloas) (fun _ => executes) (fun late => absurd late notGloas)
    (fun late => absurd late notGloas)
  -- The empty sync aggregate passes on the state before the operations.
  have matched : BalancesMatch input := by
    obtain ⟨steps, rfl⟩ := stateBeforeOperations_ok startedOk
    have frame := (((frame_processBlockHeader steps.headedOk).trans
      (frame_processBlockExecution (steps.executedOk (Nat.le_trans (by decide) fulu)))).trans
        (frame_processRandao steps.revealedOk)).trans (frame_processEth1Data
          (steps.votedOk beforeHeze))
    rw [steps.parentedBefore gloas] at frame
    exact frame.balancesMatch slottedHolds.invariant.balancesMatch
  have inputWithin := BeaconState.registryWithinLimit_of_lt gloas input
  -- The state before the operations holds the root of the slot before the current one.
  have previous : (Uint64.saturatingSub input.slot 1).toNat = current.toNat - 1 := by
    rw [Uint64.toNat_saturatingSub, kept.slot, atSlot]
    rfl
  have bound : current.toNat / 32 ≤ 2 ^ 40 + 6500 := by rw [← length]; omega
  have ring : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  obtain ⟨synced, syncedOk⟩ := processSyncAggregate_exists_of_empty (config := Config.mainnet)
    (checks := .bls) (state := input) altair (honest.syncBits altair)
    (honest.syncSignature altair)
    (getBlockRootAtSlot_exists (by rw [previous, kept.slot, atSlot]; omega)
      (by rw [previous, ring]; omega) (by rw [previous, ring, kept.slot, atSlot]; omega)
      (by rw [ring]; decide))
    (reward_exists inputWithin (by unfold effectiveBalanceSum; rw [kept.validators]; exact light))
    (fun key member => by
      rw [kept.syncCommittee] at member
      obtain ⟨validator, listed, same⟩ := List.mem_map.mp
        ((whole.syncCommittee_keys genesis altair).1 key member)
      exact ⟨validator, by rw [kept.validators]; exact listed, same⟩)
    inputWithin matched
  have processed : processBlock Config.mainnet .bls sources.engine slotted block = .ok synced := by
    unfold processBlock
    simp only [altair, and_self, ↓reduceDIte, processBlockAltair, bind_ok_iff]
    exact ⟨input, startedOk, input, operations_honest fulu gloas honest noVotes, syncedOk⟩
  obtain ⟨stateRoot, rooted⟩ := SszType.hashTreeRoot_total (BeaconState.sized_of_lt gloas synced)
  refine ⟨blockParent, synced, stateRoot, processed, rooted, ?_⟩
  intro signed root message hash signature available
  obtain ⟨_, sig, xmssSig⟩ := signed
  dsimp only at message hash signature available ⊢
  subst message
  -- The new state root of the block, computed on the head state, is that of `synced`.
  have computed : computeNewStateRoot Config.mainnet .bls sources.engine state block =
      .ok stateRoot := by
    refine computeNewStateRoot_eq_ok_iff.mpr ⟨synced, stateTransition_eq_result
      { advanced := slotted
        advancedOk := ?_
        block :=
          { signatureOk := fun checked => absurd checked Bool.false_ne_true
            processed := synced
            processedOk := processed
            rootOk := fun checked => absurd checked Bool.false_ne_true } }, rooted⟩
    rw [blockSlot]
    exact slottedOk
  have anchorLt : anchorState.slot < current := by
    obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
    exact anchorSlot ▸ open_ _ _ anchorFound
  obtain ⟨post, valid⟩ := reached.validateOnBlock_of_computeNewStateRoot electra consensus
    holds.invariant slots (UInt64.le_of_eq anchorSlot) currentOk early anchorLt headOk viable past
    (Store.blockState_ok_iff.mpr held) blockParent blockSlot computed
    (fun other otherOk => by
      rw [blockSlot, slottedOk, Except.ok.injEq] at otherOk
      exact otherOk ▸ signature)
    (fun late => absurd late notGloas) available
    (by simp [attesterSlashingsAllowed, honest.attesterSlashings])
  -- The state after the block in the store is `synced`.
  have accepted : stateTransition Config.mainnet .bls sources.engine state
      { message := { block with stateRoot }, signature := sig, xmssSignature := xmssSig } true =
      .ok synced :=
    stateTransition_eq_result
      { advanced := slotted
        advancedOk := blockSlot ▸ slottedOk
        block :=
          { signatureOk := fun _ => signature
            processed := synced
            processedOk := (processBlock_stateRoot _ _ _ _ _ _).trans processed
            rootOk := fun _ => rooted } }
  obtain ⟨_, preFound, -, -, transitioned⟩ := Store.validateOnBlock_ok valid
  dsimp only at preFound transitioned
  rw [blockParent, held, Option.some.injEq] at preFound
  subst preFound
  rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      (by rw [blockSlot]; exact early next scheduled), accepted, Except.ok.injEq] at transitioned
  subst transitioned
  obtain ⟨small, free⟩ := honest_spends fulu gloas honest
  exact reached.onBlock_exists_mainnet electra (UInt64.le_of_eq anchorSlot) boundary unknown
    started holds flags currentOk atFork within dependentOk anchorLe bounded allowance signers draws
    (fun late => absurd late notGloas) justifiedHeld (fun late => absurd late notGloas) hash valid
    small (fun _ _ _ preHeld prior _ => by rw [free]; exact allowance _ _ preHeld _ _ prior)
    (fun total totalOk => large total (by
      rw [← processBlock_getTotalActiveBalance processed]
      exact totalOk))

end Main

end EthLib.Consensus
