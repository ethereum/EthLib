module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.BuilderRegistry
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Mathlib.Data.List.Forall2

/-!
# Proofs: the withdrawal ledger along a run

Along every run, each withdrawal index is charged once, with no gap and no repeat.

The next withdrawal index advances by the number of charged withdrawals, across every fork upgrade.

From Gloas, a block on a full parent counts as charged the list it records for the next payload.

Slots, upgrades and blocks on an empty parent keep that record, so it is a suffix of the charges.

A block on a full parent first charges the front of the queue of builder withdrawals, in order.

Its builder sweep pays a builder funded before the parent requests at its earlier address.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The next withdrawal index of a state, or zero before Capella.

The upgrade to Capella sets the index to zero, so both readings agree across that upgrade. -/
def nextWithdrawalIndexOrZero (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then (x.state.nextWithdrawalIndex capella).toNat else 0

/-- The withdrawals that a step charges.

From Gloas, its full parent test agrees with that of the withdrawal step on accepted blocks. -/
def Step.chargedWithdrawals {x y : ForkedBeaconState preset} :
    Step config checks x y → List Withdrawal
  -- A slot charges none.
  | .slot _ => []
  | .block (fork := fork) (before := before) (after := after) _ signed _ _ =>
    if capella : .shapella ≤ fork then
      if gloas : .glamsterdam ≤ fork then
        -- A full parent: the bid builds on the hash of the latest bid.
        if (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (before.latestExecutionPayloadBid gloas).blockHash then
          -- From Gloas, a block on a full parent charges the list it records for the next payload.
          (after.payloadExpectedWithdrawals gloas).data.toList
        -- A block on an empty parent charges none.
        else []
      -- Before Gloas, a block charges the withdrawals of its own payload.
      else ((signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le gloas⟩).withdrawals capella).data.toList
    -- Before Capella, a block charges none.
    else []

/-- The second state keeps the next withdrawal index, the recorded withdrawals and the bid.

It also keeps the start of the next sweep of builders. -/
private def LedgerKept (s t : BeaconState preset fork) : Prop :=
  t.nextWithdrawalIndex = s.nextWithdrawalIndex ∧
    t.payloadExpectedWithdrawals = s.payloadExpectedWithdrawals ∧
    t.latestExecutionPayloadBid = s.latestExecutionPayloadBid ∧
    t.nextWithdrawalBuilderIndex = s.nextWithdrawalBuilderIndex

namespace LedgerKept

variable {s t u : BeaconState preset fork}

/-- Keeping the withdrawal fields is reflexive. -/
private theorem refl (s : BeaconState preset fork) : LedgerKept s s := ⟨rfl, rfl, rfl, rfl⟩

/-- Keeping the withdrawal fields is transitive. -/
private theorem trans (one : LedgerKept s t) (two : LedgerKept t u) : LedgerKept s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.trans one.2.2.2⟩

/-- A step that writes only what the registry mutators write keeps the withdrawal fields. -/
private theorem of_writes (step : WritesRegistry s t) : LedgerKept s t :=
  step.keeps fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Epoch frame laws for withdrawal-field preservation. -/
private theorem laws : EpochFrameLaws (@LedgerKept preset fork) where
  refl := refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := of_writes (writesRegistry_setValidatorAt set)
  increaseBalance ok := of_writes (writesRegistry_increaseBalance ok)
  decreaseBalance ok := of_writes (writesRegistry_decreaseBalance ok)
  initiateValidatorExit ok := of_writes (writesRegistry_initiateValidatorExit ok)
  addValidatorToRegistry added _ := of_writes (writesRegistry_addValidatorToRegistry added)
  eth1DataVotes _ _ := ⟨rfl, rfl, rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl, rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl, rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl, rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl, rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl, rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl, rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl, rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl, rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl, rfl, rfl⟩

/-- Processing an attestation keeps the withdrawal fields. -/
private theorem attestation {x : Attestation preset fork} {p : Slot}
    (ok : processAttestation config checks s p x = .ok t) : LedgerKept s t := by
  by_cases altair : Base.Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : LedgerKept run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        LedgerKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl, rfl⟩
    exact (flags _ _).trans ((of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Processing the parent execution payload keeps the withdrawal fields. -/
private theorem parent {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : LedgerKept s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · exact refl _
  have fold {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
      (each : ∀ s x t, f s x = .ok t → LedgerKept s t) {items : List α}
      {a b : BeaconState preset fork}
      (ok : items.foldlM f a = .ok b) : LedgerKept a b :=
    foldlM_ok_rel LedgerKept refl (fun one two => one.trans two) each ok
  have first : LedgerKept s settled := by
    rw [settleParentPayment_eq settledOk]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact first.trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processDepositRequest ok)) depositsOk).trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processWithdrawalRequest ok))
      withdrawalsOk).trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processConsolidationRequest ok))
      consolidationsOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨rfl, rfl, rfl, rfl⟩) buildersOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact ⟨rfl, rfl, rfl, rfl⟩) exitsOk).trans ⟨rfl, rfl, rfl, rfl⟩

/-- Every epoch stage keeps the withdrawal fields. -/
private theorem edge {k : EpochStage} (ok : EpochStage.action config checks k s = .ok t) :
    LedgerKept s t := by
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits
  · exact laws.toEpochStepLaws.epochEdge ordinary ok
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [processParticipationRecordUpdates] at edge
      cases edge
      exact ⟨rfl, rfl, rfl, rfl⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of LedgerKept refl (fun one two => one.trans two)
        (fun ok => of_writes (writesRegistry_applyPendingDeposit ok))
        (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)
        edge
    · exact edge ▸ refl _
  all_goals simp at ordinary

/-- Advancing one slot keeps the withdrawal fields. -/
private theorem slot (ok : advanceSlot config checks s = .ok t) : LedgerKept s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have one : LedgerKept s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have two : LedgerKept run.cached run.epoched := by
    obtain ⟨_, ok⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace ok).transport LedgerKept refl (fun a b => a.trans b)
        (fun _ _ _ _ ok => edge ok)
    · rw [same]
      exact refl _
  exact one.trans (two.trans ⟨rfl, rfl, rfl, rfl⟩)

/-- Processing block operations keeps the withdrawal fields. -/
private theorem operations {body : BeaconBlockBody preset fork} {p : Slot}
    (ok : processOperations config checks s body p = .ok t) : LedgerKept s t := by
  have laws : BlockOperationLaws config checks (@LedgerKept preset fork) :=
    { refl := refl
      trans := fun one two => one.trans two
      proposerSlashing := fun ok =>
        of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok))
      attesterSlashing := fun ok => foldlM_slashIfSlashable_rel LedgerKept refl
        (fun one two => one.trans two) (fun _ _ ok => of_writes (writesRegistry_slashValidator ok))
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
      attestation := fun ok => attestation ok
      deposit := fun ok => of_writes (writesRegistry_processDeposit ok)
      initiateValidatorExit := fun ok => of_writes (writesRegistry_initiateValidatorExit ok)
      setValidatorAt := fun _ set _ _ => of_writes (writesRegistry_setValidatorAt set)
      executionRequests := fun ok => of_writes (writesRegistry_processExecutionRequests ok) }
  exact laws.processOperations ok

end LedgerKept

/-- The withdrawals that a state records for the next payload, or none before Gloas. -/
private def recordedList (x : ForkedBeaconState preset) : List Withdrawal :=
  if gloas : .glamsterdam ≤ x.fork then (x.state.payloadExpectedWithdrawals gloas).data.toList
  else []

/-- The next withdrawal index and recorded withdrawals agree across forks. -/
private def LedgerCarried {f h : Base.Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  nextWithdrawalIndexOrZero { fork := h, state := t } =
    nextWithdrawalIndexOrZero { fork := f, state := s } ∧
    recordedList { fork := h, state := t } = recordedList { fork := f, state := s }

/-- A same-fork withdrawal-preserving step carries the index and recorded withdrawals. -/
private theorem LedgerKept.carry {s t : BeaconState preset fork} (same : LedgerKept s t) :
    LedgerCarried s t := by
  simp only [LedgerCarried, nextWithdrawalIndexOrZero, recordedList, same.1, same.2.1, and_self]

/-- Carrying the ledger across forks is transitive. -/
private theorem LedgerCarried.trans {f g h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : LedgerCarried s t) (two : LedgerCarried t u) :
    LedgerCarried s u :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- Every fork upgrade keeps the next withdrawal index and recorded withdrawals. -/
private theorem ledgerCarried_upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : LedgerCarried pre.state post.val.state := by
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
    have two := foldlM_ok_rel LedgerKept LedgerKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact LedgerKept.refl _
        · exact .of_writes (writesRegistry_queueExcessActiveBalance queueOk)) compounded
    have one := foldlM_ok_rel LedgerKept LedgerKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes ok
        exact LedgerKept.of_writes .of_eq)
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
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    exact ⟨rfl, rfl⟩
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨rfl, rfl⟩

/-- Advancing a slot across upgrades keeps the next withdrawal index and recorded withdrawals. -/
private theorem ledgerCarried_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) : LedgerCarried x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (LedgerKept.slot slotOk).carry.trans
    (processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => LedgerCarried advanced post.state)
      (fun before ok => before.trans (ledgerCarried_upgrade ok)) (LedgerKept.refl advanced).carry
      upgrades)

/-- What the withdrawals of a block do to the withdrawal index ledger. -/
private def ChargesIndices (s t : BeaconState preset fork) (capella : .shapella ≤ fork)
    (ws : Array Withdrawal) : Prop :=
  (t.nextWithdrawalIndex capella).toNat = (s.nextWithdrawalIndex capella).toNat + ws.size ∧
    ∀ (i : Nat) (w : Withdrawal), ws[i]? = some w →
      w.index.toNat = (s.nextWithdrawalIndex capella).toNat + i

/-- Applying expected withdrawals advances the next index and records them in Gloas. -/
private theorem chargesIndices_apply {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (found : getExpectedWithdrawals s capella = .ok expected)
    (ok : applyExpectedWithdrawals s capella expected = .ok t) :
    ChargesIndices s t capella expected.withdrawals ∧ ∀ gloas : .glamsterdam ≤ fork,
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
          · exact (LedgerKept.of_writes (writesRegistry_decreaseBalance lowered)).1) appliedOk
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
    have five : t.nextWithdrawalIndex = swept.nextWithdrawalIndex :=
      EpochFrameLaws.updateNextWithdrawalValidatorIndex_of
        (R := fun a b => b.nextWithdrawalIndex = a.nextWithdrawalIndex) (fun _ _ _ => rfl) last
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
      have unit : (1 : UInt64).toNat = 1 := rfl
      dsimp only
      omega
  · obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    exact index i inside

/-- After the parent payload step, a full parent has its block hash as the latest one. -/
private theorem latestBlockHash_of_parentFull {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (s.latestExecutionPayloadBid gloas).blockHash) :
    t.latestBlockHash gloas = (s.latestExecutionPayloadBid gloas).blockHash := by
  rcases processParentExecutionPayload_ok ok with ⟨differs, -, -⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩
  · exact absurd full differs
  · rfl

/-- A withdrawal step with no withdrawals keeps the ledger. -/
private theorem LedgerKept.pays {s t : BeaconState preset fork} (same : LedgerKept s t)
    (capella : .shapella ≤ fork) : ChargesIndices s t capella #[] :=
  ⟨by rw [same.1]; rfl, fun i w read => by simp at read⟩

/-- Around its withdrawal step, a block keeps the withdrawal fields, except the bid after it. -/
private theorem ledgerKept_block
    -- The execution engine, pre-state, post-state and accepted block.
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The steps before the operations, and the execution part among them.
    ∃ (run : StateBeforeOperationsRun config checks engine s block)
      (exec : BlockExecutionRun config checks engine run.headed block.body
        (Nat.le_trans (by decide) capella)),
      -- The steps up to the header keep the fields.
      LedgerKept s run.parented ∧ LedgerKept run.parented run.headed ∧
      -- The steps after the withdrawals keep all but the bid.
      t.nextWithdrawalIndex = exec.withdrawn.nextWithdrawalIndex ∧
      t.payloadExpectedWithdrawals = exec.withdrawn.payloadExpectedWithdrawals ∧
      t.nextWithdrawalBuilderIndex = exec.withdrawn.nextWithdrawalBuilderIndex ∧
      -- The withdrawal step finds a full parent exactly when the bid builds on its payload.
      ∀ gloas : .glamsterdam ≤ fork, isParentBlockFull run.headed gloas = true ↔
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (s.latestExecutionPayloadBid gloas).blockHash := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨input, last, started, operated, synced, -, -, -⟩ :=
    processBlock_parts_of (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) ok
  have tail : LedgerKept last t := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases synced
      exact .refl _
  obtain ⟨run, rfl⟩ := started.exists_run
  obtain ⟨_, -, headed⟩ := processBlockHeader_eq run.headedOk
  have header : LedgerKept run.parented run.headed := by rw [headed]; exact ⟨rfl, rfl, rfl, rfl⟩
  have head : LedgerKept s run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact .parent (run.parentedOk gloas)
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _
  have vote : LedgerKept run.executed run.voted := by
    obtain ⟨revealed, eq⟩ := processRandao_eq run.revealedOk
    have one : LedgerKept run.executed run.revealed := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans ?_
    by_cases early : fork < .heze
    · have voted := run.votedOk early
      unfold processEth1Data at voted
      simp only at voted
      split at voted
      · obtain ⟨_, -, voted⟩ := bind_ok_iff.mp voted
        split at voted
        · rw [← Except.ok.inj voted]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [← Except.ok.inj voted]
          exact ⟨rfl, rfl, rfl, rfl⟩
      · cases voted
    · rw [run.votedSkipped (Nat.le_of_not_lt early)]
      exact .refl _
  obtain ⟨exec, execEq⟩ := processBlockExecution_ok (run.executedOk bellatrix)
  have rest : LedgerKept run.executed t := vote.trans ((LedgerKept.operations operated).trans tail)
  refine ⟨run, exec, head, header, by rw [rest.1, execEq], by rw [rest.2.1, execEq],
    by rw [rest.2.2.2, execEq], fun gloas => ?_⟩
  have bid := (head.trans header).2.2.1
  simp only [isParentBlockFull, beq_iff_eq, bid]
  refine ⟨fun known => ?_, fun full => ?_⟩
  · obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok (exec.bidOk gloas)
    have builds := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.2.2.1
    rw [(payloadInputs_processWithdrawals (exec.withdrawnOk capella)).latestBlockHash,
      known] at builds
    exact builds
  · rw [headed]
    exact (latestBlockHash_of_parentFull (run.parentedOk gloas) full :)

/-- The ledger law of one accepted block, from Capella on. -/
private theorem chargesIndices_block
    -- The execution engine, pre-state, post-state and accepted block.
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Before Gloas, the block charges the withdrawals of its own payload.
    (∀ during : .bellatrix ≤ fork ∧ fork < .glamsterdam,
      ChargesIndices s t capella ((block.body.executionPayload during).withdrawals capella).data) ∧
    -- From Gloas, a full parent charges the recorded list.
    ∀ gloas : .glamsterdam ≤ fork,
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (s.latestExecutionPayloadBid gloas).blockHash →
        ChargesIndices s t capella (t.payloadExpectedWithdrawals gloas).data) ∧
      -- An empty parent charges none and keeps the recorded withdrawals.
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
          (s.latestExecutionPayloadBid gloas).blockHash → ChargesIndices s t capella #[] ∧
        t.payloadExpectedWithdrawals gloas = s.payloadExpectedWithdrawals gloas) := by
  obtain ⟨run, exec, head, header, index, recorded', -, fullIff⟩ := ledgerKept_block capella ok
  have join {ws : Array Withdrawal} (paid : ChargesIndices run.headed exec.withdrawn capella ws) :
      ChargesIndices s t capella ws := by
    unfold ChargesIndices at paid ⊢
    rw [index, ← (head.trans header).1]
    exact paid
  have moved := exec.withdrawnOk capella
  refine ⟨fun during => ?_, fun gloas => ?_⟩
  · obtain ⟨expected, found, same, applied⟩ := processWithdrawals_expected during.2 moved
    rw [same]
    exact join (chargesIndices_apply found applied).1
  refine ⟨fun full => ?_, fun empty => ?_⟩
  · have known := (fullIff gloas).mpr full
    obtain ⟨expected, found, applied, recorded⟩ := processWithdrawals_recorded gloas known moved
    rw [recorded', recorded]
    exact join (chargesIndices_apply found applied).1
  · obtain (⟨-, same⟩ | ⟨known, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp moved
    · refine ⟨join (LedgerKept.pays (by rw [same]; exact .refl _) capella), ?_⟩
      rw [recorded', same, (head.trans header).2.1]
    · exact absurd ((fullIff gloas).mp known) empty

/-- A slot keeps the start of the next sweep of builders. -/
theorem nextWithdrawalBuilderIndex_advanceSlot {before after : BeaconState preset fork}
    (ok : advanceSlot config checks before = .ok after) :
    after.nextWithdrawalBuilderIndex = before.nextWithdrawalBuilderIndex :=
  (LedgerKept.slot ok).2.2.2

/-- From Gloas, only the withdrawal step of a block moves the start of the sweep of builders. -/
theorem nextWithdrawalBuilderIndex_processBlock
    -- The execution engine, the block, and the states before and after its steps.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {before parented headed withdrawn after : BeaconState preset fork}
    -- The fork is Gloas or later, and the payload argument of the withdrawals.
    {gloas : .glamsterdam ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- Processing the block succeeds.
    (ok : processBlock config checks engine before block = .ok after)
    -- The parent payload takes `before` to `parented`.
    (parentedOk :
      processParentExecutionPayload config checks before gloas block.body = .ok parented)
    -- The header takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed)
    -- The withdrawals take `headed` to `withdrawn`.
    (withdrawnOk :
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn) :
    -- The start stays before the withdrawals and after them.
    headed.nextWithdrawalBuilderIndex = before.nextWithdrawalBuilderIndex ∧
      after.nextWithdrawalBuilderIndex = withdrawn.nextWithdrawalBuilderIndex := by
  obtain ⟨run, exec, head, header, -, -, start, -⟩ :=
    ledgerKept_block (Nat.le_trans (by decide) gloas) ok
  obtain rfl := Except.ok.inj (parentedOk.symm.trans (run.parentedOk gloas))
  obtain rfl := Except.ok.inj (headedOk.symm.trans run.headedOk)
  -- From Gloas, the withdrawals read no payload, so both runs give the same state.
  have irrelevant : ∀ one two : Until .glamsterdam fork (ExecutionPayload preset fork), one = two :=
    fun _ _ => funext fun early => absurd early (Nat.not_lt.mpr gloas)
  have other : processWithdrawals run.headed (Nat.le_trans (by decide) gloas) payload =
      .ok exec.withdrawn := by
    rw [irrelevant payload]
    exact exec.withdrawnOk _
  obtain rfl := Except.ok.inj (withdrawnOk.symm.trans other)
  exact ⟨(head.trans header).2.2.2, start⟩

/-- From Gloas, the withdrawals of a block find a full parent exactly when its bid builds on it. -/
theorem isParentBlockFull_iff_of_processBlock
    -- The execution engine, the block, and the states before and after its steps.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {before parented headed after : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Processing the block succeeds.
    (ok : processBlock config checks engine before block = .ok after)
    -- The parent payload takes `before` to `parented`.
    (parentedOk :
      processParentExecutionPayload config checks before gloas block.body = .ok parented)
    -- The header takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed) :
    -- The state after the header reads the parent as full exactly when the bid builds on it.
    isParentBlockFull headed gloas = true ↔
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨run, -, -, -, -, -, -, full⟩ := ledgerKept_block (Nat.le_trans (by decide) gloas) ok
  obtain rfl := Except.ok.inj (parentedOk.symm.trans (run.parentedOk gloas))
  obtain rfl := Except.ok.inj (headedOk.symm.trans run.headedOk)
  exact full gloas

/-- Converting array-indexed withdrawal payment into a consecutive list range. -/
private theorem ChargesIndices.list {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {ws : Array Withdrawal} (paid : ChargesIndices s t capella ws) :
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
private theorem withdrawalLedger_step {x y : ForkedBeaconState preset}
    -- One slot step or one accepted block from `x` to `y`.
    (step : Step config checks x y) :
    -- The indices the step charges count up by one from the next index of `x`.
    (step.chargedWithdrawals).map (·.index.toNat) =
        List.range' (nextWithdrawalIndexOrZero x) step.chargedWithdrawals.length ∧
      -- The next withdrawal index advances by the number charged.
      nextWithdrawalIndexOrZero y =
        nextWithdrawalIndexOrZero x + step.chargedWithdrawals.length ∧
      -- The record is what the step charged, empty, or kept when the step charged none.
      (recordedList y = step.chargedWithdrawals ∨ recordedList y = [] ∨
        recordedList y = recordedList x ∧ step.chargedWithdrawals = []) := by
  cases step with
  | slot ok =>
    exact ⟨rfl, (ledgerCarried_slot ok).1, .inr (.inr ⟨(ledgerCarried_slot ok).2, rfl⟩)⟩
  | @block fork before after engine signed due ok =>
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    by_cases capella : .shapella ≤ fork
    · have paid := chargesIndices_block capella blockRun.processedOk
      have result : blockRun.processed = blockRun.result := rfl
      rw [result, ← same] at paid
      obtain ⟨early, late⟩ := paid
      simp only [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, recordedList, capella,
        ↓reduceDIte]
      split
      · rename_i gloas
        split
        · exact ⟨((late gloas).1 ‹_›).list.1, ((late gloas).1 ‹_›).list.2, .inl rfl⟩
        · obtain ⟨paid, same⟩ := (late gloas).2 ‹_›
          exact ⟨paid.list.1, paid.list.2, .inr (.inr ⟨by rw [same], rfl⟩)⟩
      · have paid := early ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le ‹_›⟩
        exact ⟨paid.list.1, paid.list.2, .inr (.inl rfl)⟩
    · have no : ¬ .glamsterdam ≤ fork := fun gloas => capella (Nat.le_trans (by decide) gloas)
      simp [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, recordedList, capella, no]

/-- Combined run induction for consecutive withdrawal indices and Gloas expected withdrawals. -/
private theorem withdrawalLedger_run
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
      -- The Gloas record is a suffix of what the run charged, or kept with none charged.
      (recordedList last <:+ run.stepList Step.chargedWithdrawals ∨
        recordedList last = recordedList first ∧ run.stepList Step.chargedWithdrawals = []) := by
  induction run with
  | nil => exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  | snoc pre step ih =>
    obtain ⟨listed, reached, kept⟩ := withdrawalLedger_step step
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
  Array.toList_inj.mp
    (by simpa only [recordedList, one, two, ↓reduceDIte] using (ledgerCarried_slot ok).2)

/-- From Gloas, a block on an empty parent keeps the recorded expected withdrawals. -/
theorem payloadExpectedWithdrawals_processBlock_of_parentEmpty
    -- The execution engine, the states before and after the block, and the block.
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The bid does not build on the payload of the parent.
    (empty : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (before.latestExecutionPayloadBid gloas).blockHash)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine before block = .ok after) :
    -- The recorded expected withdrawals are unchanged.
    after.payloadExpectedWithdrawals gloas = before.payloadExpectedWithdrawals gloas :=
  (((chargesIndices_block (Nat.le_trans (by decide) gloas) ok).2 gloas).2 empty).2

/-- From Gloas, an accepted block on an empty parent keeps the recorded expected withdrawals. -/
theorem payloadExpectedWithdrawals_applySignedBlock_of_parentEmpty
    -- The execution engine, the states before and after, the signed block and the validation flag.
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The block's bid does not build on the state's latest bid hash.
    (empty : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (before.latestExecutionPayloadBid gloas).blockHash)
    -- Applying the signed block succeeds.
    (ok : applySignedBlock config checks engine before signed validateResult = .ok after) :
    -- The recorded expected withdrawals are unchanged.
    after.payloadExpectedWithdrawals gloas = before.payloadExpectedWithdrawals gloas := by
  obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
  have kept :=
    payloadExpectedWithdrawals_processBlock_of_parentEmpty gloas empty blockRun.processedOk
  have result : blockRun.processed = blockRun.result := rfl
  rw [result, ← same] at kept
  exact kept

/-- Along every run, the indices of all charged withdrawals count up by one from the start index.

So no index is charged twice, and none is skipped. -/
theorem Run.chargedWithdrawals_index
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The charged withdrawal indices are consecutive starting from `first`'s next index.
    (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
      List.range' (nextWithdrawalIndexOrZero first)
        (run.stepList Step.chargedWithdrawals).length :=
  (withdrawalLedger_run run).1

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
    (Nat.eq_zero_of_add_eq_zero_left ((withdrawalLedger_run run).2.1.symm.trans zero))

/-- From Capella, the next withdrawal index advances by the number of charged withdrawals. -/
theorem Run.nextWithdrawalIndex_eq
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Capella or later.
    (capella : .shapella ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The ending next withdrawal index equals the starting index plus the count charged.
    (last.state.nextWithdrawalIndex capella).toNat =
      nextWithdrawalIndexOrZero first + (run.stepList Step.chargedWithdrawals).length := by
  rw [← (withdrawalLedger_run run).2.1]
  simp only [nextWithdrawalIndexOrZero, capella, ↓reduceDIte]

/-- From Gloas, the withdrawals recorded by the last state are a suffix of what the run charged.

Or the run charged nothing, and they are those that the starting state records at Gloas. -/
theorem Run.payloadExpectedWithdrawals_suffix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Gloas or later.
    (gloas : .glamsterdam ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Either the recorded withdrawals are a suffix of what the run charged,
    (last.state.payloadExpectedWithdrawals gloas).data.toList <:+
        run.stepList Step.chargedWithdrawals ∨
      -- or the run charged nothing and the recorded list is that of the starting Gloas state.
      run.stepList Step.chargedWithdrawals = [] ∧ ∃ before : .glamsterdam ≤ first.fork,
        (last.state.payloadExpectedWithdrawals gloas).data =
          (first.state.payloadExpectedWithdrawals before).data := by
  have kept := (withdrawalLedger_run run).2.2
  simp only [recordedList, gloas, ↓reduceDIte] at kept
  rcases kept with suffix | ⟨same, none⟩
  · exact .inl suffix
  split at same
  · exact .inr ⟨none, ‹_›, Array.toList_inj.mp same⟩
  · rw [same]
    exact .inl List.nil_suffix

/-! ## The sweep of builders in a block

[EIP-7732] first pays queued builder withdrawals, then pending partial withdrawals, then the sweep.

Under [EIP-8282], a top-up keeps the registered payout address.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#state-transition
[EIP-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#one-request-for-deposits-and-top-ups
-/

/-- From Gloas, the sweep after the parent requests pays a funded builder at its earlier address. -/
theorem getBuildersSweepWithdrawals_address_of_processParentExecutionPayload
    -- The states before and after the parent payload and the header, and the block.
    {before parented headed : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork}
    -- Processing the parent payload, with any requests and builder top-ups, succeeds.
    (parentOk : processParentExecutionPayload config checks before gloas block.body = .ok parented)
    -- The header gives the state that the withdrawals read.
    (headerOk : processBlockHeader parented block = .ok headed)
    -- The sweep starts at withdrawal index `start`, after the withdrawals `prior`.
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    -- The builder sweep of that state gives `swept`, the next index and the count processed.
    (computed : getBuildersSweepWithdrawals headed gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- A withdrawal of the sweep.
    {withdrawal : Withdrawal} (member : withdrawal ∈ swept) :
    -- It names a builder index, with the builder flag set.
    ∃ index, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
      -- If that position held a builder with a nonzero balance before, it pays that address.
      ∀ builder, getBuilder before gloas index = .ok builder → builder.balance ≠ 0 →
        withdrawal.address = builder.executionAddress := by
  obtain ⟨index, holder, named, read, pays⟩ :=
    getBuildersSweepWithdrawals_address computed withdrawal member
  refine ⟨index, named, fun builder prior funded => ?_⟩
  -- The header keeps the registry that the requests produced.
  obtain ⟨_, -, header⟩ := processBlockHeader_eq headerOk
  have held := getBuilder_eq_ok_iff.mp read
  rw [header] at held
  have old := getBuilder_eq_ok_iff.mp prior
  rcases (builderRegistryStep_processParentExecutionPayload parentOk).kept_or_joined held with
    ⟨original, lookup, same⟩ | ⟨-, spent⟩
  · cases Option.some.inj (lookup.symm.trans old)
    have address := congrArg Builder.executionAddress same
    exact pays.trans address
  · -- Only a position with zero balance could have changed hands.
    exact absurd (spent builder old).1.1 funded

/-- From Gloas, a block on a full parent records its withdrawals in four parts.

Its builder sweep pays the address that a builder with a nonzero balance had before the block. -/
theorem getBuildersSweepWithdrawals_address_of_processBlock
    -- The execution engine, the states before and after the block, and the block.
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The bid builds on the payload of the parent.
    (full : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (before.latestExecutionPayloadBid gloas).blockHash)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine before block = .ok after) :
    -- The states after the parent payload and the header, and the four parts in order.
    ∃ parented headed, ∃ queued partials swept validators : WithdrawalsPart,
      -- The parent payload runs its requests, including builder top-ups.
      processParentExecutionPayload config checks before gloas block.body = .ok parented ∧
      -- The header gives the state that the withdrawals read.
      processBlockHeader parented block = .ok headed ∧
      -- Queued builder withdrawals come first.
      getBuilderWithdrawals headed gloas
        (headed.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)) #[] = .ok queued ∧
      -- Pending partial withdrawals follow the queue.
      getPendingPartialWithdrawals headed (Nat.le_trans (by decide) gloas)
        queued.withdrawalIndex queued.withdrawals = .ok partials ∧
      -- The builder sweep reads both earlier parts.
      getBuildersSweepWithdrawals headed gloas partials.withdrawalIndex
        (queued.withdrawals ++ partials.withdrawals) = .ok swept ∧
      -- The validator sweep reads all three.
      getValidatorsSweepWithdrawals headed (Nat.le_trans (by decide) gloas) swept.withdrawalIndex
        (queued.withdrawals ++ partials.withdrawals ++ swept.withdrawals) = .ok validators ∧
      -- The block records exactly these withdrawals for the next payload.
      (after.payloadExpectedWithdrawals gloas).data =
        queued.withdrawals ++ partials.withdrawals ++ swept.withdrawals ++ validators.withdrawals ∧
      -- Each withdrawal of the builder sweep names a builder index, with the builder flag set.
      ∀ withdrawal ∈ swept.withdrawals,
        ∃ index, withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex index ∧
          -- If that position held a builder with a nonzero balance before, it pays that address.
          ∀ builder, getBuilder before gloas index = .ok builder → builder.balance ≠ 0 →
            withdrawal.address = builder.executionAddress := by
  obtain ⟨parented, headed, withdrawn, _, parentOk, headerOk, withdrawalsOk, -, -, recorded⟩ :=
    payloadExpectedWithdrawals_processBlock gloas ok
  obtain ⟨_, -, header⟩ := processBlockHeader_eq headerOk
  -- The parent step records the hash of the payload and keeps the bid that names it.
  have known : isParentBlockFull headed gloas = true := by
    have bid : parented.latestExecutionPayloadBid = before.latestExecutionPayloadBid :=
      (payloadInputs_processParentExecutionPayload parentOk).latestExecutionPayloadBid
    simp only [header, isParentBlockFull, beq_iff_eq, bid]
    exact latestBlockHash_of_parentFull parentOk full
  obtain ⟨expected, found, -, charged⟩ := processWithdrawals_recorded gloas known withdrawalsOk
  obtain ⟨queued, partials, swept, validators, i1, i2, i3, i4, n1, n2, n3, n4, whole, -,
    queueOk, -, partialsOk, -, sweptOk, -, validatorsOk⟩ := getExpectedWithdrawals_parts found
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  refine ⟨parented, headed, ⟨queued, i1, n1⟩, ⟨partials, i2, n2⟩, ⟨swept, i3, n3⟩,
    ⟨validators, i4, n4⟩, parentOk, headerOk, queueOk gloas, partialsOk electra,
    sweptOk gloas, validatorsOk, ?_, fun _ member =>
      getBuildersSweepWithdrawals_address_of_processParentExecutionPayload parentOk headerOk
        (sweptOk gloas) member⟩
  rw [recorded, charged]
  exact whole

/-! ## Queued builder withdrawals -/

/-- Whether a step is a block whose bid builds on the payload of its parent, from Gloas on. -/
def Step.onFullParent {x y : ForkedBeaconState preset} : Step config checks x y → Bool
  | .slot _ => false
  | .block (fork := fork) (before := before) _ signed _ _ =>
    if gloas : .glamsterdam ≤ fork then
      -- A full parent: the bid builds on the hash of the latest bid.
      decide ((signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash)
    else false

/-- The parent root of a block on a full parent as a one-entry list, from Gloas on; else empty. -/
def Step.fullParentRoots {x y : ForkedBeaconState preset} : Step config checks x y → List Root
  | .slot _ => []
  | .block engine signed due ok =>
    if (Step.block engine signed due ok).onFullParent then [signed.message.parentRoot] else []

/-- The number of blocks of a run that build on the payload of their parent, from Gloas on. -/
def Run.fullParentCount {first last : ForkedBeaconState preset} :
    Run config checks first last → Nat
  | .nil => 0
  | .snoc pre step => pre.fullParentCount + step.onFullParent.toNat

/-- Appending a run adds its blocks on a full parent to the count. -/
theorem Run.fullParentCount_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (tail : Run config checks y z) :
    (pre.append tail).fullParentCount = pre.fullParentCount + tail.fullParentCount := by
  induction tail with
  | nil => rfl
  | snoc tail step ih =>
    rw [Run.append, Run.fullParentCount, ih, Run.fullParentCount, Nat.add_assoc]

/-- The entries that a step appends to the queue of builder withdrawals, from Gloas on.

The theorems read it for a step within one fork, Gloas or later. -/
def Step.queuedBuilderWithdrawals {x y : ForkedBeaconState preset} :
    Step config checks x y → List BuilderPendingWithdrawal
  -- A slot appends what follows the queue before it.
  | .slot _ =>
    if gloas : .glamsterdam ≤ x.fork ∧ .glamsterdam ≤ y.fork then
      (y.state.builderPendingWithdrawals gloas.2).data.toList.drop
        (x.state.builderPendingWithdrawals gloas.1).data.size
    else []
  | .block (fork := fork) (before := before) _ signed _ _ =>
    if gloas : .glamsterdam ≤ fork then
      -- A block appends at the payload of its parent, before it charges any withdrawal.
      match processParentExecutionPayload config checks before gloas signed.message.body with
      | .ok parented => (parented.builderPendingWithdrawals gloas).data.toList.drop
          (before.builderPendingWithdrawals gloas).data.size
      | .error _ => []
    else []

/-- The number of entries that leave the queue of builder withdrawals along a run within one fork.

It counts the first queue and the entries that the steps append, less the last queue. -/
def Run.takenBuilderWithdrawals (gloas : .glamsterdam ≤ fork)
    {first last : BeaconState preset fork}
    (run : Run config checks { fork, state := first } { fork, state := last }) : Nat :=
  ((first.builderPendingWithdrawals gloas).data.toList ++
    run.stepList Step.queuedBuilderWithdrawals).length -
      (last.builderPendingWithdrawals gloas).data.size

/-- A withdrawal names the builder, the recipient and the amount of a queued builder withdrawal. -/
def PaysBuilderPendingWithdrawal (withdrawal : Withdrawal) (pending : BuilderPendingWithdrawal) :
    Prop :=
  -- It names the builder of the entry.
  withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
    -- It pays the amount of the entry to its fee recipient.
    withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount

/-- The loop adds a withdrawal per front entry of the queue, up to its limit, after earlier ones. -/
theorem getBuilderWithdrawals_loop_front {prior : Array Withdrawal} {limit : UInt64} :
    -- The rest `queue`, the `withdrawals` so far, the `next` index and the count `processed`.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The loop over the queued builder withdrawals gives `result`.
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
      -- It reads the whole queue, or as many entries as places are left.
      result.processedCount = processed +
          min queue.length (limit.toNat - (prior.size + withdrawals.size)) ∧
        -- It adds one withdrawal for each entry that it reads, in order.
        ∃ paid, result.withdrawals.toList = withdrawals.toList ++ paid ∧
          List.Forall₂ PaysBuilderPendingWithdrawal paid
            (queue.take (limit.toNat - (prior.size + withdrawals.size)))
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨by simp, [], by simp, by simp⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · rename_i reached
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rw [Nat.sub_eq_zero_of_le reached]
      exact ⟨by simp, [], by simp, by simp⟩
    · rename_i below
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      dsimp only at loopOk
      obtain ⟨count, paid, whole, pays⟩ := getBuilderWithdrawals_loop_front rest _ _ _ loopOk
      rw [Array.size_push] at count pays
      have places : limit.toNat - (prior.size + withdrawals.size) =
          limit.toNat - (prior.size + (withdrawals.size + 1)) + 1 := by omega
      rw [Array.toList_push, List.append_assoc, List.singleton_append] at whole
      refine ⟨by rw [count, List.length_cons]; omega, _, whole, ?_⟩
      · rw [places, List.take_succ_cons]
        exact .cons ⟨rfl, rfl, rfl⟩ pays

/-- What a step does to the queue of builder withdrawals, with the withdrawals that it charges.

It appends the entries `more`, then drops the front entries that it reads.

The charged withdrawals start with one for each entry that it reads, in order. -/
private def QueueMoves (before after : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (read : Nat) (more : List BuilderPendingWithdrawal) (charged : List Withdrawal) : Prop :=
  (after.builderPendingWithdrawals gloas).data.toList =
      ((before.builderPendingWithdrawals gloas).data.toList ++ more).drop read ∧
    ∃ paid, paid <+: charged ∧ List.Forall₂ PaysBuilderPendingWithdrawal paid
      (((before.builderPendingWithdrawals gloas).data.toList ++ more).take read)

/-- A slot appends at most one epoch of payments at a boundary and none inside an epoch. -/
private theorem advanceSlot_builderQueue_append_le {gloas : .glamsterdam ≤ fork}
    {before after : BeaconState preset fork}
    (computed : advanceSlot config checks before = .ok after) :
    ∃ more, (after.builderPendingWithdrawals gloas).data.toList =
      (before.builderPendingWithdrawals gloas).data.toList ++ more ∧
      more.length ≤ preset.SLOTS_PER_EPOCH.toNat *
        ((getCurrentEpoch after).toNat - (getCurrentEpoch before).toNat) := by
  obtain ⟨next, cached, sum, -, cachedFrame, ⟨-, rfl⟩ |
    ⟨boundary, pending, paid, -, early, paidOk, late⟩⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · exact ⟨[], by simp [cachedFrame.withdrawals], Nat.zero_le _⟩
  · obtain ⟨quorum, -, queue, -⟩ := processBuilderPendingPayments_spec paidOk
    rw [early.withdrawals, cachedFrame.withdrawals] at queue
    rw [congrFun late.withdrawals gloas]
    refine ⟨_, queue, ?_⟩
    -- Only the first half of the window can reach the queue at this boundary.
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, late.slot]
    simp only [nextSlot_epoch_of_boundary (preset := preset) sum boundary, Nat.add_sub_cancel_left,
      Nat.mul_one, releasedPayments, List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)

/-- Only a full parent can append a withdrawal, and it appends at most one. -/
private theorem processParentExecutionPayload_queue {gloas : .glamsterdam ≤ fork}
    -- The parent payload step succeeds.
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The new entries follow the old queue.
    ∃ more, (after.builderPendingWithdrawals gloas).data.toList =
      (state.builderPendingWithdrawals gloas).data.toList ++ more ∧
      -- Only the payment of the parent can join it.
      more.length ≤ (decide ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash)).toNat := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨full, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩
  rw [decide_eq_true full, Bool.toNat_true]
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  obtain ⟨-, -, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
  have kept := congrFun (withdrawals.trans frame.withdrawals) gloas
  dsimp only
  rw [kept]
  unfold settleParentPayment at settledOk
  split at settledOk
  · obtain ⟨_, -, queued⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp settledOk)
    refine ⟨_, queued, ?_⟩
    dsimp only
    split <;> simp
  · -- An older parent can append its payment directly.
    dsimp only at settledOk
    split at settledOk <;> cases settledOk
    · exact ⟨_, Array.toList_push .., Nat.le_refl _⟩
    · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩

/-- On a full parent, a block reads up to its limit from the front of the queue.

On an empty parent it keeps the queue. -/
private theorem queueMoves_block {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `before` to `after`.
    (computed : processBlock config checks engine before block = .ok after) :
    -- It first applies the payload of its parent, which appends to the queue.
    ∃ parented, processParentExecutionPayload config checks before gloas block.body = .ok parented ∧
    -- On a full parent, it reads and charges up to the limit.
    ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash →
      QueueMoves before after gloas (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)
        ((parented.builderPendingWithdrawals gloas).data.toList.drop
          (before.builderPendingWithdrawals gloas).data.size)
        (after.payloadExpectedWithdrawals gloas).data.toList) ∧
    -- On an empty parent, it reads and charges none.
    ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (before.latestExecutionPayloadBid gloas).blockHash →
      QueueMoves before after gloas 0 ((parented.builderPendingWithdrawals gloas).data.toList.drop
        (before.builderPendingWithdrawals gloas).data.size) []) := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, -⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨_, _, withdrawn', _, parentOk', headedOk', withdrawnOk', -, -, recorded⟩ :=
    payloadExpectedWithdrawals_processBlock gloas computed
  obtain ⟨more, appended, -⟩ := processParentExecutionPayload_queue parentOk
  refine ⟨parented, parentOk, ?_⟩
  rw [show (parented.builderPendingWithdrawals gloas).data.toList.drop
    (before.builderPendingWithdrawals gloas).data.size = more by simp [appended]]
  -- The header keeps the queue, and no step after the withdrawals changes it.
  obtain ⟨_, -, headedEq⟩ := processBlockHeader_eq headedOk
  have headedQueue : headed.builderPendingWithdrawals gloas =
      parented.builderPendingWithdrawals gloas := by rw [headedEq]
  have rest : after.builderPendingWithdrawals gloas =
      withdrawn.builderPendingWithdrawals gloas := by
    obtain ⟨_, biddedEq⟩ := processExecutionPayloadBid_eq biddedOk
    rw [syncedFrame.withdrawals, (PaymentCancel.processOperations operatedOk).withdrawals,
      votedFrame.withdrawals, biddedEq]
  have bid : headed.latestExecutionPayloadBid gloas = before.latestExecutionPayloadBid gloas := by
    rw [headedEq]
    exact congrFun (payloadInputs_processParentExecutionPayload parentOk).latestExecutionPayloadBid
      gloas
  refine ⟨fun full => ?_, fun empty => ?_⟩
  · have known : isParentBlockFull headed gloas = true := by
      simp only [isParentBlockFull, beq_iff_eq]
      have hash : headed.latestBlockHash = parented.latestBlockHash := by rw [headedEq]
      rw [bid, hash]
      exact latestBlockHash_of_parentFull parentOk full
    cases parentOk'.symm.trans parentOk
    cases headedOk'.symm.trans headedOk
    -- Both descriptions of the block read the same expected withdrawals.
    obtain ⟨expected, found, applied, -⟩ := processWithdrawals_recorded gloas known withdrawnOk
    obtain ⟨_, found', -, charged⟩ := processWithdrawals_recorded gloas known withdrawnOk'
    cases found'.symm.trans found
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, whole, counted, buildersOk, -⟩ :=
      getExpectedWithdrawals_parts found
    have readOk := buildersOk gloas
    unfold getBuilderWithdrawals at readOk
    simp only [bind_ok_iff, ensure_ok_iff] at readOk
    obtain ⟨limit, limitOk, _, -, loopOk⟩ := readOk
    have room := room_of_subChecked limitOk
    obtain ⟨read, paid, builderPaid, pays⟩ := getBuilderWithdrawals_loop_front _ _ _ _ loopOk
    have limitEq : limit.toNat = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 := by omega
    simp only [Array.size_empty, Nat.zero_add, Nat.add_zero, Nat.sub_zero, limitEq] at read pays
    rw [headedQueue, appended] at read pays
    refine ⟨?_, paid, ?_, pays⟩
    · rw [rest, (applyExpectedWithdrawals_builderQueues gloas applied).2, headedQueue, appended,
        counted, read]
      -- Reading more entries than the queue holds drops them all.
      rcases Nat.le_total ((before.builderPendingWithdrawals gloas).data.toList ++ more).length
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) with all | some
      · rw [Nat.min_eq_left all, List.drop_length, List.drop_of_length_le all]
      · rw [Nat.min_eq_right some]
    · rw [recorded, charged, whole]
      rw [List.nil_append] at builderPaid
      simp only [Array.toList_append, List.append_assoc]
      rw [builderPaid]
      exact List.prefix_append _ _
  · obtain (⟨-, same⟩ | ⟨known, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp withdrawnOk
    · refine ⟨?_, [], List.nil_prefix, by simp⟩
      rw [List.drop_zero, rest, same, headedQueue, appended]
    · obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok biddedOk
      have builds := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.2.2.1
      simp only [isParentBlockFull, beq_iff_eq] at known
      rw [(payloadInputs_processWithdrawals withdrawnOk).latestBlockHash, known, bid] at builds
      exact absurd builds empty

/-- One step within a fork, Gloas or later, appends to the queue of builder withdrawals.

A block on a full parent then drops and charges the front entries. -/
private theorem Step.queueMoves
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The step stays inside that fork.
    {before after : BeaconState preset fork}
    (step : Step config checks { fork, state := before } { fork, state := after }) :
    -- A block on a full parent reads up to its places, and any other step reads none.
    QueueMoves before after gloas
      ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat)
      step.queuedBuilderWithdrawals step.chargedWithdrawals := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
    obtain ⟨more, queue, -⟩ := advanceSlot_builderQueue_append_le (gloas := gloas) advancedOk
    simp only [Step.onFullParent, Step.queuedBuilderWithdrawals, Step.chargedWithdrawals, gloas,
      and_self, ↓reduceDIte, Bool.toNat_false, Nat.mul_zero]
    exact ⟨by simp [queue], [], List.nil_prefix, by simp⟩
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have capella : Base.Fork.shapella ≤ _ := Nat.le_trans (by decide) gloas
    obtain ⟨parented, parentOk, full, empty⟩ :=
      queueMoves_block (gloas := gloas) blockRun.processedOk
    simp only [Step.onFullParent, Step.chargedWithdrawals, Step.queuedBuilderWithdrawals, capella,
      gloas, parentOk, ↓reduceDIte]
    split
    · rename_i builds
      simpa [builds] using full builds
    · rename_i skips
      simpa [skips] using empty skips

/-- A step queues at most one parent payment or one epoch of payments. -/
theorem Step.queuedBuilderWithdrawals_length_le
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The step stays within that fork.
    {before after : BeaconState preset fork}
    (step : Step config checks { fork, state := before } { fork, state := after }) :
    -- Only a full parent or an epoch boundary can add entries.
    step.queuedBuilderWithdrawals.length ≤ step.onFullParent.toNat +
      preset.SLOTS_PER_EPOCH.toNat *
        ((getCurrentEpoch after).toNat - (getCurrentEpoch before).toNat) := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
    obtain ⟨more, queue, bound⟩ := advanceSlot_builderQueue_append_le (gloas := gloas) advancedOk
    simpa [Step.queuedBuilderWithdrawals, Step.onFullParent, gloas, queue] using bound
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨_, parentOk, -⟩ := queueMoves_block (gloas := gloas) blockRun.processedOk
    obtain ⟨more, queue, bound⟩ := processParentExecutionPayload_queue parentOk
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    simpa [Step.queuedBuilderWithdrawals, Step.onFullParent, gloas, parentOk, queue] using bound

/-- What one step within a fork, Gloas or later, does to the queue of builder withdrawals.

It appends entries at the end, then a block on a full parent drops the front ones.

So it can drop an entry that it appends itself. -/
theorem Step.builderPendingWithdrawals_eq_drop
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The step stays inside that fork.
    {before after : BeaconState preset fork}
    (step : Step config checks { fork, state := before } { fork, state := after }) :
    -- A block on a full parent drops the front entries that it has places for, or all if fewer.
    --
    -- Any other step drops none.
    (after.builderPendingWithdrawals gloas).data.toList =
      ((before.builderPendingWithdrawals gloas).data.toList ++ step.queuedBuilderWithdrawals).drop
        ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat) :=
  (step.queueMoves (gloas := gloas)).1

/-- One step within a fork, Gloas or later, charges each entry that it drops from the queue.

It can charge an entry that it appends itself.

Charged means listed among the withdrawals that the next payload must carry. -/
theorem Step.chargedWithdrawals_of_drop
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The step stays inside that fork.
    {before after : BeaconState preset fork}
    (step : Step config checks { fork, state := before } { fork, state := after }) :
    -- Its first charges, one for each entry that it drops, pay these entries in order.
    List.Forall₂ PaysBuilderPendingWithdrawal
      (step.chargedWithdrawals.take
        (((before.builderPendingWithdrawals gloas).data.toList ++
          step.queuedBuilderWithdrawals).take
            ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat)).length)
      (((before.builderPendingWithdrawals gloas).data.toList ++ step.queuedBuilderWithdrawals).take
        ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat)) := by
  obtain ⟨paid, front, pays⟩ := (step.queueMoves (gloas := gloas)).2
  -- A prefix is fixed by its length, and the pairing fixes that length.
  rw [← pays.length_eq, ← List.prefix_iff_eq_take.mp front]
  exact pays

/-- Along a run within one fork, Gloas or later, the queue keeps its order and loses only its front.

Every entry that left was charged, also one that a step of the run appended. -/
private theorem Run.queuedTaken
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- Take the first queue, then all entries that the steps append.
    --
    -- The first `taken` have left.
    ∃ taken, (last.builderPendingWithdrawals gloas).data.toList =
        ((first.builderPendingWithdrawals gloas).data.toList ++
          run.stepList Step.queuedBuilderWithdrawals).drop taken ∧
      -- With this bound, the lengths of the two queues and of the appended list fix `taken`.
      taken ≤ ((first.builderPendingWithdrawals gloas).data.toList ++
        run.stepList Step.queuedBuilderWithdrawals).length ∧
      -- The first queue has left, or as many entries as the blocks on a full parent have places.
      min ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)
        (first.builderPendingWithdrawals gloas).data.size ≤ taken ∧
      -- No more entries have left than these places.
      taken ≤ (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount ∧
      -- The run charges one withdrawal for each entry that left, in order.
      ∃ paid, paid.Sublist (run.stepList Step.chargedWithdrawals) ∧
        List.Forall₂ PaysBuilderPendingWithdrawal paid
          (((first.builderPendingWithdrawals gloas).data.toList ++
            run.stepList Step.queuedBuilderWithdrawals).take taken) := by
  generalize same : ({ fork, state := last } : ForkedBeaconState preset) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    exact ⟨0, by simp [Run.stepList], Nat.zero_le _, by simp [Run.fullParentCount], Nat.zero_le _,
      [], List.nil_sublist _, by simp⟩
  | @snoc middle _ pre step ih =>
    subst same
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    obtain ⟨queue, now, within, reads⟩ := step.queueMoves (gloas := gloas)
    obtain ⟨taken, left, inside, most, places, paid, charged, pays⟩ := ih rfl
    rw [Run.stepList, Run.stepList, Run.fullParentCount, Nat.mul_add, ← List.append_assoc]
    rw [← Array.length_toList] at most ⊢
    dsimp only at queue reads left
    generalize (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * pre.fullParentCount = done at *
    generalize (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat = read at *
    generalize (first.builderPendingWithdrawals gloas).data.toList = start at *
    generalize step.queuedBuilderWithdrawals = more at *
    have grows : start.length ≤ (start ++ pre.stepList Step.queuedBuilderWithdrawals).length := by
      simp
    generalize start ++ pre.stepList Step.queuedBuilderWithdrawals = all at *
    rw [left, ← List.drop_append_of_le_length inside] at queue reads
    rw [List.drop_drop] at queue
    have total : (all ++ more).length = all.length + more.length := List.length_append
    -- The entries that this step appends count too, since it can charge them at once.
    refine ⟨min (taken + read) (all ++ more).length, ?_, Nat.min_le_right _ _, by omega, by omega,
      paid ++ now, charged.append within.sublist, ?_⟩
    · rw [queue]
      rcases Nat.le_total (taken + read) (all ++ more).length with some | fewer
      · rw [Nat.min_eq_left some]
      · rw [Nat.min_eq_right fewer, List.drop_length, List.drop_of_length_le fewer]
    · have whole : (all ++ more).take (min (taken + read) (all ++ more).length) =
          all.take taken ++ ((all ++ more).drop taken).take read := by
        rw [← List.take_take, List.take_length, List.take_add,
          List.take_append_of_le_length inside]
      rw [whole]
      exact List.rel_append pays reads

/-- The bundled facts on the queue along a run, with the count of entries that left. -/
private theorem Run.queuedTaken_count
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- The last queue is the first one and the appended entries, less those that left.
    (last.builderPendingWithdrawals gloas).data.toList =
        ((first.builderPendingWithdrawals gloas).data.toList ++
          run.stepList Step.queuedBuilderWithdrawals).drop (run.takenBuilderWithdrawals gloas) ∧
      -- The first queue has left, or as many entries as the blocks on a full parent have places.
      min ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)
        (first.builderPendingWithdrawals gloas).data.size ≤ run.takenBuilderWithdrawals gloas ∧
      -- No more entries have left than these places.
      run.takenBuilderWithdrawals gloas ≤
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount ∧
      -- The run charges one withdrawal for each entry that left, in order.
      ∃ paid, paid.Sublist (run.stepList Step.chargedWithdrawals) ∧
        List.Forall₂ PaysBuilderPendingWithdrawal paid
          (((first.builderPendingWithdrawals gloas).data.toList ++
            run.stepList Step.queuedBuilderWithdrawals).take
              (run.takenBuilderWithdrawals gloas)) := by
  obtain ⟨taken, left, inside, least, most, charges⟩ := run.queuedTaken (gloas := gloas)
  -- The bound on `taken` makes the drop injective, so the lengths fix it.
  obtain rfl : taken = run.takenBuilderWithdrawals gloas := by
    have lengths := congrArg List.length left
    rw [List.length_drop, Array.length_toList] at lengths
    unfold Run.takenBuilderWithdrawals
    omega
  exact ⟨left, least, most, charges⟩

/-- Along a run within one fork, Gloas or later, the queue keeps its order and loses only its front.

The last queue is the first one, then all entries that the steps append, less those that left. -/
theorem Run.builderPendingWithdrawals_eq_drop
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- The first queue, then the appended entries, without the first entries that left.
    (last.builderPendingWithdrawals gloas).data.toList =
      ((first.builderPendingWithdrawals gloas).data.toList ++
        run.stepList Step.queuedBuilderWithdrawals).drop (run.takenBuilderWithdrawals gloas) :=
  (run.queuedTaken_count (gloas := gloas)).1

/-- Along a run within one fork, Gloas or later, the blocks on a full parent fill their places.

So at least as many entries left as these places, or at least the whole first queue. -/
theorem Run.min_le_takenBuilderWithdrawals
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- The whole first queue has left, or at least as many entries as these places.
    min ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)
      (first.builderPendingWithdrawals gloas).data.size ≤ run.takenBuilderWithdrawals gloas :=
  (run.queuedTaken_count (gloas := gloas)).2.1

/-- Along a run within one fork, Gloas or later, no more entries leave than the blocks have places.

Each block on a full parent has `MAX_WITHDRAWALS_PER_PAYLOAD - 1` places, and no other step has any.
-/
theorem Run.takenBuilderWithdrawals_le
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- At most as many entries have left as these places.
    run.takenBuilderWithdrawals gloas ≤
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount :=
  (run.queuedTaken_count (gloas := gloas)).2.2.1

/-- Along a run within one fork, Gloas or later, each entry that left the queue was charged.

This holds also for an entry that a step of the run appended.

Charged means listed among the withdrawals that the next payload must carry. -/
theorem Run.chargedWithdrawals_of_taken
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    -- The run charges one withdrawal for each entry that left, in order.
    ∃ paid, paid.Sublist (run.stepList Step.chargedWithdrawals) ∧
      List.Forall₂ PaysBuilderPendingWithdrawal paid
        (((first.builderPendingWithdrawals gloas).data.toList ++
          run.stepList Step.queuedBuilderWithdrawals).take (run.takenBuilderWithdrawals gloas)) :=
  (run.queuedTaken_count (gloas := gloas)).2.2.2

/-- The first queued builder withdrawals are charged once enough blocks build on a full parent.

Each such block charges the first `MAX_WITHDRAWALS_PER_PAYLOAD - 1` queued entries, or all if fewer.

The run stays within one fork, Gloas or later.

Charged means listed among the withdrawals that the next payload must carry. -/
theorem Run.chargedWithdrawals_of_queued
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The first and last states of the run.
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks ⟨fork, first⟩ ⟨fork, last⟩) :
    -- Some of the withdrawals that the run charges, in their order.
    ∃ paid, paid.Sublist (run.stepList Step.chargedWithdrawals) ∧
      -- One for each entry that the first state queues, for as many as the blocks have places.
      List.Forall₂ (fun withdrawal pending =>
          -- Each names the builder of its entry.
          withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
          -- It names the recipient and the amount of the entry.
          withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount)
        paid ((first.builderPendingWithdrawals gloas).data.toList.take
          ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)) := by
  obtain ⟨-, most, -, paid, charged, pays⟩ := run.queuedTaken_count (gloas := gloas)
  -- The first of the entries that left are those of the first queue.
  have front := List.forall₂_take
    (min ((preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)
      (first.builderPendingWithdrawals gloas).data.size) pays
  rw [List.take_take, Nat.min_eq_left most, ← Array.length_toList,
    List.take_append_of_le_length (Nat.min_le_right _ _), ← List.take_eq_take_min] at front
  exact ⟨_, (List.take_sublist _ _).trans charged, front⟩

/-- Split a run at the block on a full parent with zero-based number `n`. -/
private theorem Run.split_onFullParent
    -- A run of slots and accepted blocks.
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    -- The run contains more than `n` blocks on a full parent.
    {n : Nat} (enough : n < run.fullParentCount) :
    -- The prefix, the step and the suffix make up the given run.
    ∃ (x y : ForkedBeaconState preset) (pre : Run config checks first x)
      (step : Step config checks x y) (post : Run config checks y last),
      run = (pre.snoc step).append post ∧
      -- Exactly `n` blocks on a full parent precede the step.
      pre.fullParentCount = n ∧
      -- The step itself is a block on a full parent.
      step.onFullParent = true := by
  induction run with
  | nil => simp [Run.fullParentCount] at enough
  | snoc pre step ih =>
    by_cases earlier : n < pre.fullParentCount
    · obtain ⟨x, y, start, block, rest, split, count, full⟩ := ih earlier
      exact ⟨x, y, start, block, rest.snoc step, by rw [split, Run.append], count, full⟩
    -- Only a block on a full parent can raise the count above `n`.
    rw [Run.fullParentCount] at enough
    cases full : step.onFullParent <;> simp [full] at enough
    · exact absurd enough earlier
    · exact ⟨_, _, pre, step, .nil, rfl, by omega, full⟩

/-- Locate the charging block, offset and withdrawal index of an initial queue entry.

The run stays within one fork, Gloas or later. -/
theorem Run.chargedWithdrawal_of_queue_position
    -- The run stays within one fork from Gloas on.
    {gloas : .glamsterdam ≤ fork} {first last : BeaconState preset fork}
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The position and the queued builder withdrawal.
    {i : Nat} {pending : BuilderPendingWithdrawal}
    -- The initial queue holds this entry at zero-based position `i`.
    (queued : (first.builderPendingWithdrawals gloas).data.toList[i]? = some pending)
    -- Enough blocks build on a full parent to reach that position.
    (enough : i < (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount) :
    -- The charging step splits the given run into a prefix and a suffix, all in the same fork.
    ∃ (x y : BeaconState preset fork)
      (pre : Run config checks { fork, state := first } { fork, state := x })
      (step : Step config checks { fork, state := x } { fork, state := y })
      (post : Run config checks { fork, state := y } { fork, state := last }),
      run = (pre.snoc step).append post ∧
      -- The quotient counts the earlier blocks on a full parent.
      pre.fullParentCount = i / (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) ∧
      -- The charging block also builds on a full parent.
      step.onFullParent = true ∧
      -- The remainder is the offset in the withdrawals that this block charges.
      ∃ w, step.chargedWithdrawals[i % (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)]? =
          some w ∧
        -- The withdrawal names the builder, recipient and amount of the entry.
        PaysBuilderPendingWithdrawal w pending ∧
        -- The start index, plus the charges of earlier steps (sweeps included), plus the offset.
        w.index.toNat = nextWithdrawalIndexOrZero { fork, state := first } +
          (pre.stepList Step.chargedWithdrawals).length +
            i % (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) := by
  -- Each block on a full parent takes at most this many entries from the queue.
  set capacity := preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1
  have positive : 0 < capacity :=
    Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le i) enough)
  have reached : i / capacity < run.fullParentCount :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by rw [Nat.mul_comm]; exact enough)
  obtain ⟨⟨before, x⟩, ⟨after, y⟩, pre, step, post, split, count, full⟩ :=
    run.split_onFullParent reached
  -- The forks along a run never decrease, so both ends of the step are in the same fork.
  obtain rfl : before = fork := Fork.ctorIdx_injective (Nat.le_antisymm
    (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps))
    (fork_le_of_chainSteps pre.chainSteps))
  obtain rfl : after = before := Fork.ctorIdx_injective (Nat.le_antisymm
    (fork_le_of_chainSteps post.chainSteps) step.chainStep.fork_le)
  refine ⟨x, y, pre, step, post, split, count, full, ?_⟩
  -- Find the entry in the charged prefix before reading its index.
  suffices located : ∃ w, step.chargedWithdrawals[i % capacity]? = some w ∧
      PaysBuilderPendingWithdrawal w pending by
    obtain ⟨w, atOffset, pays⟩ := located
    refine ⟨w, atOffset, pays, ?_⟩
    -- The block counts from the index reached after all charges of the prefix.
    have indices := congrArg (fun l => l[i % capacity]?) (withdrawalLedger_step step).1
    rw [List.getElem?_map, atOffset,
      List.getElem?_range' (List.getElem?_eq_some_iff.mp atOffset).1,
      (withdrawalLedger_run pre).2.1, Nat.one_mul] at indices
    exact Option.some.inj indices
  cases step with
  | slot => simp [Step.onFullParent] at full
  | block engine signed due ok =>
    simp only [Step.onFullParent, gloas, ↓reduceDIte, decide_eq_true_eq] at full
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨_, -, moves, -⟩ := queueMoves_block (gloas := gloas) blockRun.processedOk
    obtain ⟨-, paid, within, pays⟩ := moves full
    generalize List.drop _ _ = more at pays
    obtain ⟨left, least, most, -⟩ := pre.queuedTaken_count (gloas := gloas)
    generalize pre.takenBuilderWithdrawals gloas = taken at left least most
    rw [count] at least most
    -- The entry is in the first queue, so the earlier blocks took exactly as many as they can.
    have fits : capacity * (i / capacity) ≤ (first.builderPendingWithdrawals gloas).data.size :=
      Nat.le_trans (Nat.mul_div_le i capacity)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp queued).1)
    obtain rfl : taken = capacity * (i / capacity) :=
      Nat.le_antisymm most (Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_refl _, fits⟩) least)
    generalize Run.stepList _ _ = later at left
    -- Entries added along the prefix or by the parent follow the remaining initial entries.
    rw [left, List.drop_append_of_le_length fits, List.append_assoc] at pays
    -- Dropping one batch per earlier full parent leaves the entry at the remainder.
    rw [← Nat.div_add_mod i capacity, ← List.getElem?_drop] at queued
    have remaining := (List.getElem?_eq_some_iff.mp queued).1
    rw [← List.getElem?_append_left (l₂ := later ++ more) remaining,
      ← List.getElem?_take_of_lt (Nat.mod_lt i positive)] at queued
    -- The queued withdrawals start at offset zero, before partial withdrawals and sweeps.
    obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp queued
    have paidAt : i % capacity < paid.length := pays.length_eq.symm ▸ inside
    refine ⟨paid[i % capacity], ?_, ?_⟩
    · have capella : Base.Fork.shapella ≤ _ := Nat.le_trans (by decide) gloas
      simp only [Step.chargedWithdrawals, capella, gloas, ↓reduceDIte, full, ↓reduceIte]
      exact List.getElem?_eq_some_iff.mpr ⟨_, (within.getElem paidAt).symm⟩
    · rw [← entry]
      exact pays.get paidAt inside

end EthLib.Consensus
