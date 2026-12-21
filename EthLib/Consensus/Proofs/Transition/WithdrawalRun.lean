module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the withdrawal ledger along a run

Along every run, each withdrawal index is charged once, with no gap and no repeat.

The next withdrawal index advances by the number of charged withdrawals, across every fork upgrade.

From Gloas, the state records the last charged withdrawals, and accepted payload envelopes match it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The next withdrawal index of a state, or zero before Capella. -/
def nextWithdrawalIndexOrZero (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then (x.state.nextWithdrawalIndex capella).toNat else 0

/-- The withdrawals that a step deducts from validator and builder balances. -/
def Step.chargedWithdrawals {x y : ForkedBeaconState preset} :
    Step config checks x y → List Withdrawal
  | .slot _ => []
  | .block (fork := fork) (before := before) (after := after) _ signed _ _ =>
    if capella : .shapella ≤ fork then
      if gloas : .glamsterdam ≤ fork then
        if (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (before.latestExecutionPayloadBid gloas).blockHash then
          (after.payloadExpectedWithdrawals gloas).data.toList
        else []
      else ((signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le gloas⟩).withdrawals capella).data.toList
    else []

/-- The step writes neither the next withdrawal index, the recorded withdrawals nor the bid. -/
private def Same (s t : BeaconState preset fork) : Prop :=
  t.nextWithdrawalIndex = s.nextWithdrawalIndex ∧
    t.payloadExpectedWithdrawals = s.payloadExpectedWithdrawals ∧
    t.latestExecutionPayloadBid = s.latestExecutionPayloadBid

namespace Same

variable {s t u : BeaconState preset fork}

/-- Reflexivity of withdrawal-field preservation. -/
private theorem refl (s : BeaconState preset fork) : Same s s := ⟨rfl, rfl, rfl⟩

/-- Transitivity of withdrawal-field preservation. -/
private theorem trans (one : Same s t) (two : Same t u) : Same s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- Writing a validator entry keeps the withdrawal fields. -/
private theorem setValidatorAt {p : Nat} {v : Validator}
    (ok : s.setValidatorAt p v = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Setting a validator keeps the withdrawal fields. -/
private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : Same s t :=
  setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

/-- Setting a balance keeps the withdrawal fields. -/
private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Increasing a balance keeps the withdrawal fields. -/
private theorem increase {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : Same s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  exact setBalance set

/-- Decreasing a balance keeps the withdrawal fields. -/
private theorem decrease {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : Same s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok ok
  exact setBalance set

/-- Initiating a validator exit keeps the withdrawal fields. -/
private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : Same s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact refl _
  refine trans ?_ (setValidator set)
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact ⟨rfl, rfl, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact refl _

/-- Adding a validator keeps the withdrawal fields. -/
private theorem addValidator {k : BLSPubkey} {c : Bytes32} {a : Gwei}
    (ok : addValidatorToRegistry s k c a = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Epoch frame laws for withdrawal-field preservation. -/
private theorem laws : EpochFrameLaws (@Same preset fork) where
  refl := refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := setValidatorAt set
  increaseBalance := increase
  decreaseBalance := decrease
  initiateValidatorExit := exit
  addValidatorToRegistry added _ := addValidator added
  eth1DataVotes _ _ := ⟨rfl, rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl, rfl⟩

/-- Slashing a validator keeps the withdrawal fields. -/
private theorem slash {i : ValidatorIndex} {w : Option ValidatorIndex}
    (ok : slashValidator config s i w = .ok t) : Same s t := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have cancelled : Same run.whistleblowerPaid t := by
    rw [done, run.result_writes]
    exact ⟨rfl, rfl, rfl⟩
  refine (exit run.exitedOk).trans <|
    ((setValidator run.markedOk).trans ?_).trans <| (decrease run.loweredOk).trans <|
    (increase run.raisedOk).trans <| (increase run.whistleblowerPaidOk).trans cancelled
  exact ⟨rfl, rfl, rfl⟩

/-- Processing an attestation keeps the withdrawal fields. -/
private theorem attestation {x : Attestation preset fork} {p : Slot}
    (ok : processAttestation config checks s p x = .ok t) : Same s t := by
  by_cases altair : Base.Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : Same run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        Same s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl⟩
    exact (flags _ _).trans ((increase run.raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl⟩

/-- Applying a pending deposit keeps the withdrawal fields. -/
private theorem pendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : Same s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact refl _
  · exact increase raised
  · exact addValidator added

/-- Processing a deposit keeps the withdrawal fields. -/
private theorem deposit {d : Deposit} (ok : processDeposit config checks s d = .ok t) :
    Same s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  refine trans (t := { s with eth1DepositIndex := next }) ⟨rfl, rfl, rfl⟩ ?_
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact ⟨rfl, rfl, rfl⟩
  · exact (addValidator added).trans ⟨rfl, rfl, rfl⟩
  · exact pendingDeposit ok

/-- Processing a withdrawal request keeps the withdrawal fields. -/
private theorem withdrawalRequest {electra : .pectra ≤ fork} {r : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra r = .ok t) : Same s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, ok⟩
  · exact refl _
  · exact exit exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
    obtain ⟨_, _, _, _, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact ⟨rfl, rfl, rfl⟩
    · cases ok
      exact refl _

/-- Queueing excess active balance keeps the withdrawal fields. -/
private theorem excess {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact ⟨rfl, rfl, rfl⟩

/-- Computing the consolidation epoch and updating churn keeps the withdrawal fields. -/
private theorem churn {electra : .pectra ≤ fork} {b : Gwei} {e : Epoch}
    (ok : computeConsolidationEpochAndUpdateChurn config s electra b = .ok (t, e)) :
    Same s t := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps ok
  exact ⟨rfl, rfl, rfl⟩

/-- Processing a consolidation request keeps the withdrawal fields. -/
private theorem consolidationRequest {electra : .pectra ≤ fork} {r : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra r = .ok t) : Same s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    exact (setValidator run.switchedOk).trans (excess run.queuedOk)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (churn run.churned).trans ((setValidator run.writtenOk).trans ⟨rfl, rfl, rfl⟩)

/-- Processing a deposit request keeps the withdrawal fields. -/
private theorem depositRequest {electra : .pectra ≤ fork} {r : DepositRequest}
    (ok : processDepositRequest s electra r = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Processing execution requests keeps the withdrawal fields. -/
private theorem requests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : Same s t :=
  processExecutionRequests_step_of Same refl (fun one two => one.trans two)
    (fun ok => depositRequest ok) (fun ok => withdrawalRequest ok)
    (fun ok => consolidationRequest ok) ok

/-- Processing the parent execution payload keeps the withdrawal fields. -/
private theorem parent {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : Same s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, rfl⟩
  · exact refl _
  have fold {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
      (each : ∀ s x t, f s x = .ok t → Same s t) {items : List α} {a b : BeaconState preset fork}
      (ok : items.foldlM f a = .ok b) : Same a b :=
    foldlM_ok_rel Same refl (fun one two => one.trans two) each ok
  have first : Same s settled := by
    rw [settleParentPayment_eq settledOk]
    exact ⟨rfl, rfl, rfl⟩
  exact first.trans <|
    (fold (fun _ _ _ ok => depositRequest ok) depositsOk).trans <|
    (fold (fun _ _ _ ok => withdrawalRequest ok) withdrawalsOk).trans <|
    (fold (fun _ _ _ ok => consolidationRequest ok) consolidationsOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨rfl, rfl, rfl⟩) buildersOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact ⟨rfl, rfl, rfl⟩) exitsOk).trans ⟨rfl, rfl, rfl⟩

/-- Every epoch stage keeps the withdrawal fields. -/
private theorem edge {k : EpochStage} (ok : EpochStage.action config checks k s = .ok t) :
    Same s t := by
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits
  · exact laws.toEpochStepLaws.epochEdge ordinary ok
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl⟩
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl⟩
    · exact edge ▸ refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge
      exact ⟨rfl, rfl, rfl⟩
    · simp only [processParticipationRecordUpdates] at edge
      cases edge
      exact ⟨rfl, rfl, rfl⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of Same refl (fun one two => one.trans two)
        (fun ok => pendingDeposit ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) edge
    · exact edge ▸ refl _
  all_goals simp at ordinary

/-- Advancing one slot keeps the withdrawal fields. -/
private theorem slot (ok : advanceSlot config checks s = .ok t) : Same s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have one : Same s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl⟩
  have two : Same run.cached run.epoched := by
    obtain ⟨_, ok⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace ok).transport Same refl (fun a b => a.trans b)
        (fun _ _ _ _ ok => edge ok)
    · rw [same]
      exact refl _
  exact one.trans (two.trans ⟨rfl, rfl, rfl⟩)

/-- Processing block operations keeps the withdrawal fields. -/
private theorem operations {body : BeaconBlockBody preset fork} {p : Slot}
    (ok : processOperations config checks s body p = .ok t) : Same s t := by
  have laws : BlockOperationLaws config checks (@Same preset fork) :=
    { refl := refl
      trans := fun one two => one.trans two
      proposerSlashing := fun ok => slash (slashValidator_of_processProposerSlashing ok)
      attesterSlashing := fun ok => foldlM_slashIfSlashable_rel Same refl
        (fun one two => one.trans two) (fun _ _ ok => slash ok)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
      attestation := fun ok => attestation ok
      deposit := fun ok => deposit ok
      initiateValidatorExit := fun ok => exit ok
      setValidatorAt := fun _ set _ _ => setValidatorAt set
      executionRequests := fun ok => requests ok }
  exact laws.processOperations ok

end Same

/-- The withdrawals that a state records for the next payload, or none before Gloas. -/
private def held (x : ForkedBeaconState preset) : List Withdrawal :=
  if gloas : .glamsterdam ≤ x.fork then (x.state.payloadExpectedWithdrawals gloas).data.toList
  else []

/-- The next withdrawal index and recorded withdrawals agree across forks. -/
private def Carry {f h : Base.Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  nextWithdrawalIndexOrZero { fork := h, state := t } =
    nextWithdrawalIndexOrZero { fork := f, state := s } ∧
    held { fork := h, state := t } = held { fork := f, state := s }

/-- A same-fork withdrawal-preserving step carries the index and recorded withdrawals. -/
private theorem Same.carry {s t : BeaconState preset fork} (same : Same s t) : Carry s t := by
  simp only [Carry, nextWithdrawalIndexOrZero, held, same.1, same.2.1, and_self]

/-- Transitivity of cross-fork withdrawal preservation. -/
private theorem Carry.trans {f g h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Carry s t) (two : Carry t u) : Carry s u :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- Every fork upgrade keeps the next withdrawal index and recorded withdrawals. -/
private theorem carry_upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : Carry pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  case altair => subst ok; exact ⟨rfl, rfl⟩
  case bellatrix => subst ok; exact ⟨rfl, rfl⟩
  case shapella => subst ok; exact ⟨rfl, rfl⟩
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queuedOk, compounded⟩ := upgraded
    have two := foldlM_ok_rel Same Same.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact Same.refl _
        · exact Same.excess queueOk) compounded
    have one := foldlM_ok_rel Same Same.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        exact (Same.setBalance set₁).trans ((Same.setValidator set₂).trans ⟨rfl, rfl, rfl⟩))
      queuedOk
    have same := (one.trans two).1
    refine ⟨?_, rfl⟩
    simp only [nextWithdrawalIndexOrZero, same]
    rfl
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact ⟨rfl, rfl⟩
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact ⟨rfl, rfl⟩

/-- Advancing a slot across upgrades keeps the next withdrawal index and recorded withdrawals. -/
private theorem carry_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) : Carry x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (Same.slot slotOk).carry.trans
    (processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => Carry advanced post.state)
      (fun before ok => before.trans (carry_upgrade ok)) (Same.refl advanced).carry upgrades)

/-- What the withdrawals of a block do to the withdrawal index ledger. -/
private def Pays (s t : BeaconState preset fork) (capella : .shapella ≤ fork)
    (ws : Array Withdrawal) : Prop :=
  (t.nextWithdrawalIndex capella).toNat = (s.nextWithdrawalIndex capella).toNat + ws.size ∧
    ∀ (i : Nat) (w : Withdrawal), ws[i]? = some w →
      w.index.toNat = (s.nextWithdrawalIndex capella).toNat + i

/-- Applying expected withdrawals advances the next index and records them in Gloas. -/
private theorem pays_apply {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (found : getExpectedWithdrawals s capella = .ok expected)
    (ok : applyExpectedWithdrawals s capella expected = .ok t) :
    Pays s t capella expected.withdrawals ∧ ∀ gloas : .glamsterdam ≤ fork,
      (t.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
  have index := getExpectedWithdrawals_index found
  refine ⟨⟨?_, fun i w read => ?_⟩, (applyExpectedWithdrawals_frame ok).2⟩
  · unfold applyExpectedWithdrawals at ok
    simp only [bind_ok_iff] at ok
    obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
      ok
    have one : applied.nextWithdrawalIndex = s.nextWithdrawalIndex := by
      unfold applyWithdrawals at appliedOk
      rw [← Array.foldlM_toList] at appliedOk
      exact foldlM_ok_rel (fun a b => b.nextWithdrawalIndex = a.nextWithdrawalIndex)
        (fun _ => rfl) (by intro _ _ _ one two; exact two.trans one) (fun _ _ _ ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · rfl
          · exact (Same.decrease lowered).1) appliedOk
    have three : recorded.nextWithdrawalIndex = indexed.nextWithdrawalIndex := by
      rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    have four : swept.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
      have partials : ∀ x, x = (if electra : .pectra ≤ fork then
          updatePendingPartialWithdrawals recorded electra
            expected.processedPartialWithdrawalsCount else recorded) →
          x.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
        rintro x rfl
        split <;> rfl
      generalize (if electra : .pectra ≤ fork then
          updatePendingPartialWithdrawals recorded electra
            expected.processedPartialWithdrawalsCount else recorded) = x at sweptOk partials
      rw [← partials x rfl]
      split at sweptOk
      · simp only [updateNextWithdrawalBuilderIndex] at sweptOk
        split at sweptOk
        · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
          rw [sweptOk]
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at sweptOk
          obtain ⟨_, _, rfl⟩ := sweptOk
          rfl
      · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
        rw [sweptOk]
    have five : t.nextWithdrawalIndex = swept.nextWithdrawalIndex := by
      unfold updateNextWithdrawalValidatorIndex at last
      simp only [bind_ok_iff] at last
      obtain ⟨_, _, last⟩ := last
      split at last
      · cases last
      · cases last
        rfl
    rw [five, four, three]
    cases back : expected.withdrawals.back? with
    | none =>
      have empty : expected.withdrawals = #[] := Array.back?_eq_none_iff.mp back
      delta updateNextWithdrawalIndex at indexedOk
      rw [back] at indexedOk
      obtain rfl := Except.ok.inj indexedOk
      rw [one, empty]
      rfl
    | some w =>
      delta updateNextWithdrawalIndex at indexedOk
      rw [back] at indexedOk
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨next, nextOk, rfl⟩ := indexedOk
      rw [Array.back?_eq_getElem?] at back
      obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp back
      have last := index _ inside
      rw [read] at last
      simp only [liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at nextOk
      have step := nextOk.2
      have unit : (1 : UInt64).toNat = 1 := rfl
      dsimp only
      omega
  · obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    exact index i inside

/-- After the parent payload step, a full parent has its block hash as the latest one. -/
private theorem parent_hash {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (s.latestExecutionPayloadBid gloas).blockHash) :
    t.latestBlockHash gloas = (s.latestExecutionPayloadBid gloas).blockHash := by
  rcases processParentExecutionPayload_ok ok with ⟨differs, -, -⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, -, rfl⟩
  · exact absurd full differs
  · rfl

/-- The withdrawal step keeps the latest block hash. -/
private theorem hash_withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals s capella payload = .ok t) :
    t.latestBlockHash = s.latestBlockHash := by
  refine processWithdrawals_of (fun a b => b.latestBlockHash = a.latestBlockHash) rfl
    (fun {expected} _ ok => ?_) ok
  unfold applyExpectedWithdrawals at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
    ok
  have one : applied.latestBlockHash = s.latestBlockHash := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    exact foldlM_ok_rel (fun a b => b.latestBlockHash = a.latestBlockHash)
      (fun _ => rfl) (by intro _ _ _ one two; exact two.trans one) (fun _ _ _ ok => by
        obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
        · rfl
        · obtain ⟨_, set⟩ := decreaseBalance_ok lowered
          obtain ⟨_, rfl⟩ := setBalance_ok set
          rfl) appliedOk
  have two : indexed.latestBlockHash = applied.latestBlockHash :=
    EpochFrameLaws.updateNextWithdrawalIndex_of
      (R := fun a b => b.latestBlockHash = a.latestBlockHash) (fun _ => rfl) (fun _ _ => rfl)
      indexedOk
  have three : recorded.latestBlockHash = indexed.latestBlockHash := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have four : swept.latestBlockHash = recorded.latestBlockHash := by
    have partials : ∀ x, x = (if electra : .pectra ≤ fork then
        updatePendingPartialWithdrawals recorded electra
          expected.processedPartialWithdrawalsCount else recorded) →
        x.latestBlockHash = recorded.latestBlockHash := by
      rintro x rfl
      split <;> rfl
    generalize (if electra : .pectra ≤ fork then
        updatePendingPartialWithdrawals recorded electra
          expected.processedPartialWithdrawalsCount else recorded) = x at sweptOk partials
    rw [← partials x rfl]
    split at sweptOk
    · simp only [updateNextWithdrawalBuilderIndex] at sweptOk
      split at sweptOk
      · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
        rw [sweptOk]
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at sweptOk
        obtain ⟨_, _, rfl⟩ := sweptOk
        rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
      rw [sweptOk]
  have five : t.latestBlockHash = swept.latestBlockHash :=
    EpochFrameLaws.updateNextWithdrawalValidatorIndex_of
      (R := fun a b => b.latestBlockHash = a.latestBlockHash) (fun _ _ _ => rfl) last
  rw [five, four, three, two, one]

/-- A withdrawal step with no withdrawals keeps the ledger. -/
private theorem Same.pays {s t : BeaconState preset fork} (same : Same s t)
    (capella : .shapella ≤ fork) : Pays s t capella #[] :=
  ⟨by rw [same.1]; rfl, fun i w read => by simp at read⟩

/-- The ledger law of one accepted block, from Capella on. -/
private theorem pays_block
    -- The execution engine, pre-state, post-state and accepted block.
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Before Gloas, the block charges the withdrawals of its own payload.
    (∀ during : .bellatrix ≤ fork ∧ fork < .glamsterdam,
      Pays s t capella ((block.body.executionPayload during).withdrawals capella).data) ∧
    -- From Gloas, a full parent charges the recorded list and an empty parent charges none.
    ∀ gloas : .glamsterdam ≤ fork,
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (s.latestExecutionPayloadBid gloas).blockHash →
        Pays s t capella (t.payloadExpectedWithdrawals gloas).data) ∧
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
          (s.latestExecutionPayloadBid gloas).blockHash → Pays s t capella #[] ∧
        t.payloadExpectedWithdrawals gloas = s.payloadExpectedWithdrawals gloas) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨input, last, started, operated, synced, -, -, -⟩ :=
    processBlock_parts_of (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) ok
  have tail : Same last t := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl, rfl⟩
    · cases synced
      exact .refl _
  obtain ⟨run, rfl⟩ := started.exists_run
  obtain ⟨_, -, headed⟩ := processBlockHeader_eq run.headedOk
  have header : Same run.parented run.headed := by rw [headed]; exact ⟨rfl, rfl, rfl⟩
  have head : Same s run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact .parent (run.parentedOk gloas)
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _
  have vote : Same run.executed run.voted := by
    obtain ⟨revealed, eq⟩ := processRandao_eq run.revealedOk
    have one : Same run.executed run.revealed := by rw [eq]; exact ⟨rfl, rfl, rfl⟩
    refine one.trans ?_
    have voted := run.votedOk
    unfold processEth1Data at voted
    simp only at voted
    split at voted
    · obtain ⟨_, -, voted⟩ := bind_ok_iff.mp voted
      split at voted
      · rw [← Except.ok.inj voted]
        exact ⟨rfl, rfl, rfl⟩
      · rw [← Except.ok.inj voted]
        exact ⟨rfl, rfl, rfl⟩
    · cases voted
  obtain ⟨exec, execEq⟩ := processBlockExecution_ok (run.executedOk bellatrix)
  have after : exec.withdrawn.nextWithdrawalIndex = run.executed.nextWithdrawalIndex ∧
      exec.withdrawn.payloadExpectedWithdrawals = run.executed.payloadExpectedWithdrawals := by
    rw [execEq]
    exact ⟨rfl, rfl⟩
  have rest : Same run.executed t := vote.trans ((Same.operations operated).trans tail)
  have join {ws : Array Withdrawal} (paid : Pays run.headed exec.withdrawn capella ws) :
      Pays s t capella ws := by
    unfold Pays at paid ⊢
    rw [rest.1, ← after.1, ← (head.trans header).1]
    exact paid
  have moved := exec.withdrawnOk capella
  have kept : exec.withdrawn.latestBlockHash = run.headed.latestBlockHash := hash_withdrawals moved
  refine ⟨fun during => ?_, fun gloas => ?_⟩
  · obtain ⟨expected, found, same, applied⟩ := processWithdrawals_expected during.2 moved
    rw [same]
    exact join (pays_apply found applied).1
  have hash : run.headed.latestBlockHash = run.parented.latestBlockHash := by rw [headed]
  have bid := (head.trans header).2.2
  refine ⟨fun full => ?_, fun empty => ?_⟩
  · have known : isParentBlockFull run.headed gloas = true := by
      simp only [isParentBlockFull, beq_iff_eq]
      rw [bid, hash]
      exact parent_hash (run.parentedOk gloas) full
    obtain ⟨expected, found, applied, recorded⟩ := processWithdrawals_recorded gloas known moved
    rw [rest.2.1, ← after.2, recorded]
    exact join (pays_apply found applied).1
  · obtain (⟨-, same⟩ | ⟨known, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp moved
    · refine ⟨join (Same.pays (by rw [same]; exact .refl _) capella), ?_⟩
      rw [rest.2.1, ← after.2, same, (head.trans header).2.1]
    · exfalso
      obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok (exec.bidOk gloas)
      have builds := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.2.2.1
      simp only [isParentBlockFull, beq_iff_eq] at known
      rw [kept, known, bid] at builds
      exact empty builds

/-- Converting array-indexed withdrawal payment into a consecutive list range. -/
private theorem Pays.list {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {ws : Array Withdrawal} (paid : Pays s t capella ws) :
    ws.toList.map (·.index.toNat) =
      List.range' (s.nextWithdrawalIndex capella).toNat ws.toList.length ∧
    (t.nextWithdrawalIndex capella).toNat =
      (s.nextWithdrawalIndex capella).toNat + ws.toList.length := by
  refine ⟨List.ext_getElem? fun i => ?_, by simpa using paid.1⟩
  by_cases inside : i < ws.size
  · have read := paid.2 i ws[i] (Array.getElem?_eq_getElem inside)
    simp [inside, read]
  · simp [inside]

/-- One step charges consecutive indices and updates the recorded Gloas withdrawals. -/
private theorem next_step {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    (step.chargedWithdrawals).map (·.index.toNat) =
        List.range' (nextWithdrawalIndexOrZero x) step.chargedWithdrawals.length ∧
      nextWithdrawalIndexOrZero y =
        nextWithdrawalIndexOrZero x + step.chargedWithdrawals.length ∧
      (held y = step.chargedWithdrawals ∨ held y = [] ∨
        held y = held x ∧ step.chargedWithdrawals = []) := by
  cases step with
  | slot ok =>
    exact ⟨rfl, (carry_slot ok).1, .inr (.inr ⟨(carry_slot ok).2, rfl⟩)⟩
  | @block fork before after engine signed due ok =>
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    by_cases capella : .shapella ≤ fork
    · have paid := pays_block capella blockRun.processedOk
      have result : blockRun.processed = blockRun.result := rfl
      rw [result, ← same] at paid
      obtain ⟨early, late⟩ := paid
      simp only [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, held, capella, ↓reduceDIte]
      split
      · rename_i gloas
        split
        · exact ⟨((late gloas).1 ‹_›).list.1, ((late gloas).1 ‹_›).list.2, .inl rfl⟩
        · obtain ⟨paid, same⟩ := (late gloas).2 ‹_›
          exact ⟨paid.list.1, paid.list.2, .inr (.inr ⟨by rw [same], rfl⟩)⟩
      · have paid := early ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le ‹_›⟩
        exact ⟨paid.list.1, paid.list.2, .inr (.inl rfl)⟩
    · have no : ¬ .glamsterdam ≤ fork := fun gloas => capella (Nat.le_trans (by decide) gloas)
      simp [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, held, capella, no]

/-- Combined run induction for consecutive withdrawal indices and Gloas expected withdrawals. -/
private theorem next_run
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Charged withdrawal indices are consecutive from `first`'s next index.
    (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
        List.range' (nextWithdrawalIndexOrZero first)
          (run.stepList Step.chargedWithdrawals).length ∧
      -- The next withdrawal index advances by the number charged.
      nextWithdrawalIndexOrZero last =
        nextWithdrawalIndexOrZero first + (run.stepList Step.chargedWithdrawals).length ∧
      -- The Gloas recorded withdrawals are a suffix of what the run charged, or unchanged.
      (held last <:+ run.stepList Step.chargedWithdrawals ∨
        held last = held first ∧ run.stepList Step.chargedWithdrawals = []) := by
  induction run with
  | nil => exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  | snoc pre step ih =>
    obtain ⟨listed, reached, kept⟩ := next_step step
    rw [ih.2.1] at listed reached
    simp only [Run.stepList, List.map_append, List.length_append]
    rw [ih.1, listed, List.range'_append_1]
    refine ⟨rfl, by omega, ?_⟩
    rcases kept with same | none | ⟨same, none⟩
    · exact .inl (same ▸ List.suffix_append _ _)
    · exact .inl (none ▸ List.nil_suffix)
    · rw [same, none, List.append_nil]
      exact ih.2.2

/-- A slot step keeps the withdrawals recorded for the next Gloas payload. -/
theorem payloadExpectedWithdrawals_advanceSlotAcross
    -- The forked states before and after the slot step.
    {x y : ForkedBeaconState preset}
    -- Both states are at Gloas or later.
    (one : .glamsterdam ≤ x.fork) (two : .glamsterdam ≤ y.fork)
    -- Advancing the slot across upgrades succeeds.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- The recorded expected withdrawals are unchanged.
    (y.state.payloadExpectedWithdrawals two).data =
      (x.state.payloadExpectedWithdrawals one).data :=
  Array.toList_inj.mp (by simpa only [held, one, two, ↓reduceDIte] using (carry_slot ok).2)

/-- From Gloas, an accepted block on an empty parent keeps the recorded expected withdrawals. -/
theorem payloadExpectedWithdrawals_applySignedBlock_of_empty_parent
    -- The execution engine, states before and after the block, and signed block.
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The block's bid does not build on the state's latest bid hash.
    (empty : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (before.latestExecutionPayloadBid gloas).blockHash)
    -- Applying the signed block succeeds.
    (ok : applySignedBlock config checks engine before signed true = .ok after) :
    -- The recorded expected withdrawals are unchanged.
    after.payloadExpectedWithdrawals gloas = before.payloadExpectedWithdrawals gloas := by
  have capella : Base.Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
  have kept := (((pays_block capella blockRun.processedOk).2 gloas).2 empty).2
  have result : blockRun.processed = blockRun.result := rfl
  rw [result, ← same] at kept
  exact kept

/-- Along every run, the indices of all charged withdrawals are consecutive from the start index. -/
theorem Run.chargedWithdrawals_index
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The charged withdrawal indices are consecutive starting from `first`'s next index.
    (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
      List.range' (nextWithdrawalIndexOrZero first)
        (run.stepList Step.chargedWithdrawals).length :=
  (next_run run).1

/-- Along every run, no withdrawal index is charged twice. -/
theorem Run.chargedWithdrawals_nodup
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Every charged withdrawal carries a distinct index.
    ((run.stepList Step.chargedWithdrawals).map (·.index)).Nodup := by
  have distinct : ((run.stepList Step.chargedWithdrawals).map (·.index.toNat)).Nodup := by
    rw [run.chargedWithdrawals_index]
    exact List.nodup_range'
  have split : (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
      ((run.stepList Step.chargedWithdrawals).map (·.index)).map UInt64.toNat := by simp
  rw [split] at distinct
  exact List.Pairwise.of_map UInt64.toNat (fun _ _ h eq => h (congrArg UInt64.toNat eq)) distinct

/-- A run ending before Capella charges no withdrawals. -/
theorem Run.chargedWithdrawals_eq_nil_of_lt_shapella
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is before Capella.
    (early : last.fork < .shapella)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- No withdrawals are charged along the run.
    run.stepList Step.chargedWithdrawals = [] := by
  have no : ¬ Base.Fork.shapella ≤ last.fork := Nat.not_le_of_lt early
  have zero : nextWithdrawalIndexOrZero last = 0 := dite_eq_right no
  exact List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_add_eq_zero_left ((next_run run).2.1.symm.trans zero))

/-- From Capella, the next withdrawal index advances by the number of charged withdrawals. -/
theorem Run.nextWithdrawalIndex_of_run
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Capella or later.
    (capella : .shapella ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The ending next withdrawal index equals the starting index plus the count charged.
    (last.state.nextWithdrawalIndex capella).toNat =
      nextWithdrawalIndexOrZero first + (run.stepList Step.chargedWithdrawals).length := by
  rw [← (next_run run).2.1]
  simp only [nextWithdrawalIndexOrZero, capella, ↓reduceDIte]

/-- From Gloas, the withdrawals owed by the last state are a suffix of what the run charged.

When the run charged nothing, the owed withdrawals are those of the starting Gloas state. -/
theorem Run.payloadExpectedWithdrawals_suffix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Gloas or later.
    (gloas : .glamsterdam ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Either the owed withdrawals are a suffix of the run's charged withdrawals,
    (last.state.payloadExpectedWithdrawals gloas).data.toList <:+
        run.stepList Step.chargedWithdrawals ∨
      -- or the run charged nothing and the owed list is unchanged from the starting Gloas state.
      run.stepList Step.chargedWithdrawals = [] ∧ ∃ before : .glamsterdam ≤ first.fork,
        (last.state.payloadExpectedWithdrawals gloas).data =
          (first.state.payloadExpectedWithdrawals before).data := by
  have kept := (next_run run).2.2
  simp only [held, gloas, ↓reduceDIte] at kept
  rcases kept with suffix | ⟨same, none⟩
  · exact .inl suffix
  split at same
  · exact .inr ⟨none, ‹_›, Array.toList_inj.mp same⟩
  · rw [same]
    exact .inl List.nil_suffix

end EthLib.Consensus
