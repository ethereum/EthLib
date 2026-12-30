module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# Proofs: the votes on the deposit contract have room for each block

A block adds one vote, the end of a voting period empties the votes, and other steps keep them.

Along any chain from a genesis state, the votes hold at most one for each slot of the period so far.

So before Heze the votes before the block of a slot have room for the vote of that block.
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
private theorem votesKept_processRegistryUpdates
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
private theorem votesKept_epochStage {stage : EpochStage} (other : stage ≠ .eth1Reset)
    (edge : EpochStage.Edge config checks stage s t) : VotesKept s t := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · unfold VotesKept
      rw [← weighJustificationAndFinalization_frame weighed]
  case eth1Reset => exact absurd rfl other
  case rewards =>
    exact (congrArg BeaconState.eth1DataVotes (processRewardsAndPenalties_frame edge)).trans rfl
  case registry => exact votesKept_processRegistryUpdates edge
  case slashings =>
    exact (congrArg BeaconState.eth1DataVotes (processSlashings_frame edge)).trans rfl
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
private theorem eth1DataVotes_processEpoch (before : fork < .hegota)
    (computed : processEpoch config checks s = .ok t) :
    if (s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) %
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat = 0 then (t.eth1DataVotes before).data.size = 0
      else t.eth1DataVotes = s.eth1DataVotes := by
  have trace := processEpoch_trace computed
  rw [EpochStage.epochStages_eq_cut .eth1Reset] at trace
  obtain ⟨u, head, tail⟩ := EpochTrace.append_iff.mp trace
  have start := head.transport (fun a b => VotesKept a b ∧ b.slot = a.slot)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
    fun k member a b ok => ⟨votesKept_epochStage (by rintro rfl; exact absurd member (by decide))
      (EpochStage.action_cases.mp ok), (EpochStage.action_cases.mp ok).slot_eq⟩
  cases tail with
  | cons reset rest =>
    rename_i v
    have last := rest.transport (fun a b => VotesKept a b) (fun _ => rfl)
      (fun one two => one.trans two)
      fun k member a b ok => votesKept_epochStage (by rintro rfl; exact absurd member (by decide))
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

private theorem votesKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : VotesKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => VotesKept s step.1)
    (fun step _ next before ok => ?_) (show VotesKept s (s, false).1 from VotesKept.refl s) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (VotesKept.refl _) fun _ _ slashed =>
    .of_writes (writesRegistry_slashValidator slashed))

private theorem votesKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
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
    exact (flags _ _).trans
      ((VotesKept.of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    unfold VotesKept
    rw [← rest]

private theorem votesKept_processWithdrawals {capella : .shapella ≤ fork}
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

private theorem votesKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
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
private theorem votesKept_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : VotesKept s t := by
  obtain ⟨_, _, _, proposers, attesters, attested, rest⟩ :=
    processOperations_folds_of VotesKept VotesKept.refl (fun one two => one.trans two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => .of_writes (writesRegistry_initiateValidatorExit
        (processVoluntaryExit_initiates ok)))
      (fun ok =>
        (congrArg BeaconState.eth1DataVotes (processBlsToExecutionChange_frame ok)).trans rfl)
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  exact (VotesKept.foldlM (fun _ _ _ ok => .of_writes
      (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
      proposers).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => votesKept_processAttesterSlashing ok) attesters).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => votesKept_processAttestation ok) attested).trans rest

/-- The sync aggregate keeps the votes. -/
private theorem votesKept_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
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
private theorem eth1DataVotes_size_processBlock (before : fork < .hegota)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    (t.eth1DataVotes before).data.size = (s.eth1DataVotes before).data.size + 1 := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have paid : VotesKept s run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact votesKept_processParentExecutionPayload (run.input.parentedOk gloas)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have header : VotesKept run.input.parented run.input.headed := by
    obtain ⟨_, _, same⟩ := processBlockHeader_eq run.input.headedOk
    unfold VotesKept
    rw [same]
  have execution : VotesKept run.input.headed run.input.executed := by
    by_cases bellatrix : .bellatrix ≤ fork
    · exact processBlockExecution_of_writes VotesKept (VotesKept.refl _)
        (fun one two => one.trans two) (fun ok => votesKept_processWithdrawals ok) (fun _ _ => rfl)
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
    run.syncedStep_of VotesKept VotesKept.refl fun _ ok => votesKept_processSyncAggregate ok
  have last : VotesKept run.input.voted run.result :=
    (votesKept_processOperations run.operatedOk).trans synced
  rw [show run.result.eth1DataVotes = _ from last, voted, Array.size_push,
    show run.input.revealed.eth1DataVotes = _ from start]

end Votes

section Chain

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade to a fork before Heze carries the votes over. -/
private theorem eth1DataVotes_upgradeNext {pre : ForkedBeaconState preset}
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

/-- The latest block is at or before the slot of the state.

Its votes hold at most one for each slot of the voting period before the slot of the state.

The slot of the state counts too, once its block is in. -/
def Eth1DataVotesWithinSlots (forked : ForkedBeaconState preset) : Prop :=
  forked.state.latestBlockHeader.slot ≤ forked.state.slot ∧
  ∀ before : forked.fork < .hegota, (forked.state.eth1DataVotes before).data.size ≤
    forked.state.slot.toNat %
        (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      if forked.state.latestBlockHeader.slot = forked.state.slot then 1 else 0

/-- One slot, with the upgrades due, keeps the bound. -/
private theorem Eth1DataVotesWithinSlots.of_slot {forked after : ForkedBeaconState preset}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (room : Eth1DataVotesWithinSlots forked)
    (computed : advanceSlotAcross config checks forked = .ok after) :
    Eth1DataVotesWithinSlots after := by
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
        exact ⟨early, (eth1DataVotes_upgradeNext ok before late).trans same⟩)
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
    have votes := eth1DataVotes_processEpoch early epoch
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

/-- A block keeps the bound. -/
private theorem Eth1DataVotesWithinSlots.of_block {fork : Fork}
    {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (room : Eth1DataVotesWithinSlots ⟨fork, state⟩)
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    Eth1DataVotesWithinSlots ⟨fork, after⟩ := by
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
  rw [show run.result = run.processed from rfl, ite_eq_left atSlot,
    eth1DataVotes_size_processBlock before processed, slot]
  omega

/-- Every chain from a state within the bound keeps it. -/
theorem Eth1DataVotesWithinSlots.of_chain {anchor last : ForkedBeaconState preset}
    -- An epoch has at least one slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The votes of the anchor are within the bound.
    (room : Eth1DataVotesWithinSlots anchor)
    -- Any slots, upgrades and blocks lead from the anchor to `last`.
    (run : Relation.ReflTransGen (ChainStep config checks) anchor last) :
    -- The votes of `last` are within the bound.
    Eth1DataVotesWithinSlots last := by
  induction run with
  | refl => exact room
  | tail _ step held =>
    cases step with
    | slot ok => exact Eth1DataVotesWithinSlots.of_slot slots held ok
    | block engine signed validateResult ok => exact Eth1DataVotesWithinSlots.of_block held ok

/-- A genesis state is within the bound, with no vote. -/
theorem eth1DataVotesWithinSlots_of_genesis {genesisState : ForkedBeaconState preset}
    -- The state is a genesis state.
    (genesis : Genesis config checks genesisState) :
    -- Its votes are within the bound.
    Eth1DataVotesWithinSlots genesisState := by
  have header := genesis_header genesis
  obtain ⟨hash, time, deposits, phase0, initialized⟩ := genesis
  have slot0 : genesisState.state.slot = 0 := by
    simpa [GENESIS_SLOT] using (initializeBeaconStateFromEth1_checkpoints initialized).1
  obtain ⟨time, root, deposited, activated, finalRoot, depositedOk, activatedOk, stateEq⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  -- The deposits and the activations write only the registry, so they keep the empty votes.
  have keptDeposits : deposited.eth1DataVotes =
      (emptyGenesisState config (lt_altair_of_phase0 phase0) time hash
        deposits.size.toUInt64 root).eth1DataVotes :=
    foldlM_ok_invariant (fun s => s.eth1DataVotes =
      (emptyGenesisState config (lt_altair_of_phase0 phase0) time hash
        deposits.size.toUInt64 root).eth1DataVotes)
      (fun _ _ _ same ok => by
        simp only [genesisDeposit, bind_ok_iff] at ok
        obtain ⟨_, _, ok⟩ := ok
        exact Eq.trans (VotesKept.of_writes (writesRegistry_processDeposit ok)) same)
      rfl depositedOk
  have keptActivations : activated.eth1DataVotes = deposited.eth1DataVotes :=
    foldlM_ok_invariant (fun s => s.eth1DataVotes = deposited.eth1DataVotes)
      (fun _ _ _ same ok => by
        obtain ⟨_, _, -, -, -, set⟩ := activateAtGenesis_ok_iff.mp ok
        exact Eq.trans (VotesKept.of_writes (writesRegistry_setValidatorAt set)) same)
      rfl activatedOk
  refine ⟨by rw [header.1, slot0]; exact UInt64.le_refl _, fun before => ?_⟩
  rw [stateEq]
  change (activated.eth1DataVotes before).data.size ≤ _
  rw [keptActivations, keptDeposits]
  exact Nat.zero_le _

/-- After a chain from a state within the bound and empty slots, the votes have room for one. -/
theorem eth1DataVotes_size_lt_of_chain {anchor last ready : ForkedBeaconState preset}
    -- A voting period has at least one epoch, and an epoch at least one slot.
    (period : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0) (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The votes of the anchor are within the bound.
    (anchorRoom : Eth1DataVotesWithinSlots anchor)
    -- Any slots, upgrades and blocks lead from the anchor to `last`.
    (run : Relation.ReflTransGen (ChainStep config checks) anchor last)
    -- The slots from `last` to a later slot give `ready`.
    {slot : Slot} (computed : processSlotsAcross config checks last slot = .ok ready)
    -- The state `ready` is before Heze, so it has votes.
    (before : ready.fork < .hegota) :
    -- The votes of `ready` leave room for one more in the period.
    (ready.state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  have positive : 0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_pos (Nat.pos_of_ne_zero fun zero => period (UInt64.toNat_inj.mp zero))
      (Nat.pos_of_ne_zero fun zero => slots (UInt64.toNat_inj.mp zero))
  have room := Eth1DataVotesWithinSlots.of_chain slots anchorRoom run
  obtain ⟨later, advanced⟩ := processSlotsAcross_ok_iff.mp computed
  have readyRoom :=
    Eth1DataVotesWithinSlots.of_chain slots room (advanceSlotsAcross_chainSteps advanced)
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

end EthLib.Consensus
