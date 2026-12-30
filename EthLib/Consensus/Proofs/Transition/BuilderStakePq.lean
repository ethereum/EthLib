module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsPq
public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
public import EthLib.Consensus.Proofs.Transition.BuilderDebtGrowth
import EthLib.Base.Proofs.List

/-!
# Proofs: builder stake lower bound from Gloas through PQ

From Gloas through PQ, a non-exiting builder loses stake only by prior debt and signed bids.

The two exceptions are an exit request from its address or lacking a usable PQ key at PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.DirectSafety

section BuilderStakePq
open EthLib EthLib.Base EthLib.Consensus

section
variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork}

private abbrev epochSize (preset : Preset) := preset.SLOTS_PER_EPOCH.toNat

private abbrev parentPosition (state : BeaconState preset fork) :=
  (parentPaymentPosition state).map UInt64.toNat

private abbrev paymentQueue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :=
  (state.builderPendingWithdrawals gloas).data.toList

private abbrev withdrawalValue (index : BuilderIndex) (withdrawal : BuilderPendingWithdrawal) :=
  if withdrawal.builderIndex = index then withdrawal.amount.toNat else 0

private abbrev paymentValue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (position : Nat) :=
  withdrawalValue index (paymentAt state gloas position).withdrawal

private abbrev sumPositions (count : Nat) (value : Nat → Nat) :=
  ((List.range count).map value).sum

private abbrev pendingAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (position : Nat) :=
  if parentPosition state = some position then 0 else paymentValue state gloas index position

private def builderPaymentAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Nat :=
  owedBy index (paymentQueue state gloas) +
    sumPositions (2 * epochSize preset) (pendingAccount state gloas index) +
      builderPaymentBidValue index (state.latestExecutionPayloadBid gloas)

private abbrev ParentFacts (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop :=
  ∀ position, (parentPaymentPosition state).map UInt64.toNat = some position →
    (paymentAt state gloas position).weight = 0 ∧
      ((paymentAt state gloas position).withdrawal.amount = 0 ∨
        ((paymentAt state gloas position).withdrawal.amount =
            (state.latestExecutionPayloadBid gloas).value ∧
          (paymentAt state gloas position).withdrawal.builderIndex =
            (state.latestExecutionPayloadBid gloas).builderIndex))

private structure AccountFacts (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop where
  parent : ParentFacts state gloas
  later : ∀ offset < preset.SLOTS_PER_EPOCH.toNat,
    (state.latestBlockHeader.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      state.latestBlockHeader.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < offset) →
    (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).weight = 0 ∧
      (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).withdrawal.amount = 0

private theorem builderPaymentAccount_eq (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (index : BuilderIndex) :
    builderPaymentAccount state gloas index =
      owedBy index (paymentQueue state gloas) +
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) +
          builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) := rfl

private theorem sumPositions_le {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i ≤ g i) : sumPositions count f ≤ sumPositions count g :=
  sum_map_le_sum_map fun i member => each i (List.mem_range.mp member)

private theorem sumPositions_congr {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i = g i) : sumPositions count f = sumPositions count g :=
  Nat.le_antisymm (sumPositions_le fun i hi => Nat.le_of_eq (each i hi))
    (sumPositions_le fun i hi => Nat.le_of_eq (each i hi).symm)

private theorem withdrawalValue_empty (index : BuilderIndex) :
    withdrawalValue index BuilderPendingPayment.empty.withdrawal = 0 := by
  simp [BuilderPendingPayment.empty]

private theorem parentPosition_eq
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- The beacon state whose parent payment slot position is computed.
    (state : BeaconState preset fork) :
    -- The parent payment position equals the slot offset in the current or previous epoch.
    parentPosition state =
      if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset then
        some (epochSize preset + state.latestBlockHeader.slot.toNat % epochSize preset)
      else if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset - 1 then
        some (state.latestBlockHeader.slot.toNat % epochSize preset)
      else none :=
  slotPaymentPosition_map_toNat positive.slotsPerEpoch_bounds state state.latestBlockHeader.slot

private theorem parentPosition_lt (positive : preset.PaymentQuorumPositive)
    {position : Nat} (located : parentPosition state = some position) :
    position < 2 * epochSize preset := by
  rw [parentPosition_eq positive state] at located
  dsimp only [epochSize] at located ⊢
  have offset := Nat.mod_lt state.latestBlockHeader.slot.toNat positive.slotsPerEpoch_bounds.1
  split at located
  · have := Option.some.inj located
    omega
  · split at located
    · have := Option.some.inj located
      omega
    · nomatch located

private theorem parentPayment_value_le (holds : AccountFacts state gloas)
    {position : Nat} (found : parentPosition state = some position) (index : BuilderIndex) :
    paymentValue state gloas index position ≤
      builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) := by
  rcases (holds.parent position found).2 with zero | ⟨amount, builder⟩
  · simp [paymentValue, withdrawalValue, zero]
  · simp only [paymentValue, withdrawalValue, builderPaymentBidValue, builder, amount, Nat.le_refl]

private theorem owedBy_optionalWithdrawal_le (index : BuilderIndex)
    (withdrawal : BuilderPendingWithdrawal) :
    owedBy index (if 0 < withdrawal.amount then [withdrawal] else []) ≤
      withdrawalValue index withdrawal := by
  split
  · simp [owedBy, withdrawalValue]
  · exact Nat.zero_le _

private theorem account_settleParentPayment
    (holds : AccountFacts state gloas)
    (computed : settleParentPayment state gloas = .ok after) (index : BuilderIndex) :
    owedBy index (paymentQueue after gloas) +
      sumPositions (2 * epochSize preset) (paymentValue after gloas index) ≤
      builderPaymentAccount state gloas index := by
  cases located : parentPaymentPosition state with
  | none =>
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have unchanged : after.builderPendingPayments = state.builderPendingPayments := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> cases computed <;> rfl
    have computesQueue : paymentQueue after gloas = paymentQueue state gloas ++
        (if 0 < (state.latestExecutionPayloadBid gloas).value then
          [latestBidWithdrawal state gloas] else []) := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> rename_i paid
      · cases computed
        simp [paymentQueue, paid, latestBidWithdrawal, bidPayment]
      · cases computed
        simp [paid]
    have pending : sumPositions (2 * epochSize preset) (paymentValue after gloas index) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) :=
      sumPositions_congr fun i _ => by
        simp [pendingAccount, absent, paymentValue, paymentAt, unchanged]
    have appended := owedBy_optionalWithdrawal_le index (latestBidWithdrawal state gloas)
    change owedBy index (if 0 < (state.latestExecutionPayloadBid gloas).value then
      [latestBidWithdrawal state gloas] else []) ≤
        builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) at appended
    simp only [builderPaymentAccount_eq]
    rw [computesQueue, owedBy_append, pending]
    omega
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have settled : settleBuilderPayment state gloas position = .ok after := by
      simpa only [settleParentPayment, located, liftAccessor_ok] using computed
    obtain ⟨inside, filled, queued⟩ := settleBuilderPayment_spec settled
    have entry := paymentAt_of_lt (state := state) (gloas := gloas) inside
    have appended := Nat.le_trans
      (owedBy_optionalWithdrawal_le index (paymentAt state gloas position.toNat).withdrawal)
      (parentPayment_value_le holds found index)
    rw [entry] at appended
    have here : paymentAt after gloas position.toNat = .empty := by
      rw [paymentAt_set filled, ite_eq_left rfl]
    have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
      (f := paymentValue after gloas index) (g := pendingAccount state gloas index)
      (a := owedBy index (paymentQueue after gloas))
      (c := owedBy index (paymentQueue state gloas) +
        builderPaymentBidValue index (state.latestExecutionPayloadBid gloas))
      inside (by
        dsimp only [paymentQueue]
        rw [queued, owedBy_append]
        dsimp only
        simp only [paymentValue, here, withdrawalValue_empty, pendingAccount, found, Nat.add_zero]
        omega) (fun i _ apart => by
        simp only [paymentValue, paymentAt_set filled, ite_eq_right apart, pendingAccount, found,
          Option.some.injEq, ite_eq_right (Ne.symm apart), Nat.le_refl])
    simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
    omega

private theorem account_parentPayload
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork}
    -- The pre-state satisfies the payment account invariants.
    (holds : AccountFacts state gloas)
    -- Processing the parent execution payload succeeds.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- Every payment slot is either preserved or cleared.
    (∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
      paymentAt after gloas i = .empty) ∧
      -- Total owed plus remaining payments does not exceed the pre-state payment account.
      ∀ index, owedBy index (paymentQueue after gloas) +
        sumPositions (2 * epochSize preset) (paymentValue after gloas index) ≤
          builderPaymentAccount state gloas index := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, same⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, requested, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · subst after
    refine ⟨fun _ => .inl rfl, fun index => ?_⟩
    cases located : parentPosition state with
    | none =>
      have kept : sumPositions (2 * epochSize preset) (pendingAccount state gloas index) =
          sumPositions (2 * epochSize preset) (paymentValue state gloas index) :=
        sumPositions_congr fun i _ => by simp [pendingAccount, located]
      rw [builderPaymentAccount_eq, kept]
      exact Nat.le_add_right _ _
    | some position =>
      have inside : position < 2 * epochSize preset := parentPosition_lt positive located
      have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := paymentValue state gloas index) (g := pendingAccount state gloas index)
        (a := owedBy index (paymentQueue state gloas))
        (c := owedBy index (paymentQueue state gloas) +
          builderPaymentBidValue index (state.latestExecutionPayloadBid gloas))
        inside (by
          simp only [pendingAccount, located, ↓reduceIte, Nat.add_zero]
          exact Nat.add_le_add_left (parentPayment_value_le holds located index) _)
        (fun i _ apart => by simp [pendingAccount, located, Ne.symm apart])
      simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
      omega
  · have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
    obtain ⟨-, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
    have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
      (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
    have read : ∀ i, paymentAt requested gloas i = paymentAt settled gloas i :=
      fun i => by simp only [paymentAt, voluntary.payments, payments, validators.payments]
    refine ⟨fun i => ?_, fun index => ?_⟩
    · change paymentAt requested gloas i = _ ∨ paymentAt requested gloas i = _
      rw [read]
      exact paymentAt_settleParentPayment settledOk i
    · change owedBy index (paymentQueue requested gloas) +
        sumPositions _ (paymentValue requested gloas index) ≤ _
      rw [show paymentQueue requested gloas = paymentQueue settled gloas by
        simp only [paymentQueue, voluntary.withdrawals, withdrawals, validators.withdrawals]]
      have kept : sumPositions (2 * epochSize preset) (paymentValue requested gloas index) =
          sumPositions (2 * epochSize preset) (paymentValue settled gloas index) :=
        sumPositions_congr fun i _ => by simp only [paymentValue, read]
      rw [kept]
      exact account_settleParentPayment holds settledOk index

private abbrev currentPaymentPosition (preset : Preset) (slot : Slot) : Nat :=
  epochSize preset + slot.toNat % epochSize preset

private theorem mod_lt_of_div_eq {first second size : Nat} (older : first < second)
    (same : first / size = second / size) : first % size < second % size := by
  have firstEq := Nat.div_add_mod first size
  have secondEq := Nat.div_add_mod second size
  rw [same] at firstEq
  generalize size * (second / size) = start at firstEq secondEq
  omega

private structure AccountOperations (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  queue : paymentQueue after gloas = paymentQueue state gloas
  each : ∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
    paymentAt after gloas i = .empty ∨
    ((paymentAt after gloas i).withdrawal = (paymentAt state gloas i).withdrawal ∨
      (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
      i < currentPaymentPosition preset state.slot

private theorem AccountOperations.of_frame (frame : BuilderFrame state after) :
    AccountOperations gloas state after :=
  ⟨frame.slot, congrArg (fun f => (f gloas).data.toList) frame.withdrawals,
    fun i => .inl (frame.paymentAt gloas i)⟩

private theorem AccountOperations.trans {mid : BeaconState preset fork}
    (first : AccountOperations gloas state mid) (second : AccountOperations gloas mid after) :
    AccountOperations gloas state after := by
  refine ⟨second.slot.trans first.slot, second.queue.trans first.queue, fun i => ?_⟩
  rcases second.each i with same | empty | ⟨kept | emptyW, earlier⟩
  · rw [same]
    exact first.each i
  · exact .inr (.inl empty)
  · rw [first.slot] at earlier
    rcases first.each i with same | empty | ⟨withdrawal | emptyW, -⟩
    · rw [same] at kept
      exact .inr (.inr ⟨.inl kept, earlier⟩)
    · rw [empty] at kept
      exact .inr (.inr ⟨.inr kept, earlier⟩)
    · exact .inr (.inr ⟨.inl (kept.trans withdrawal), earlier⟩)
    · exact .inr (.inr ⟨.inr (kept.trans emptyW), earlier⟩)
  · rw [first.slot] at earlier
    exact .inr (.inr ⟨.inr emptyW, earlier⟩)

private theorem AccountOperations.slash {slashed : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config state slashed whistleblower = .ok after) :
    AccountOperations gloas state after := by
  obtain ⟨last, proposer, frame, rfl⟩ :=
    slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  refine (AccountOperations.of_frame frame).trans ⟨rfl, rfl, fun i => ?_⟩
  rw [paymentAt_cancelProposerPayments]
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem AccountOperations.recordPaymentWeight (positive : preset.PaymentQuorumPositive)
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} (older : data.slot < state.slot)
    (epoch : current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch state)
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    AccountOperations gloas state after := by
  have olderNat := UInt64.lt_iff_toNat_lt.mp older
  have positionLt : attestationPaymentPosition preset current data.slot <
      currentPaymentPosition preset state.slot := by
    have offset := Nat.mod_lt data.slot.toNat positive.slotsPerEpoch_bounds.1
    unfold attestationPaymentPosition currentPaymentPosition epochSize
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero,
        Nat.zero_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · have same := congrArg UInt64.toNat (epoch rfl)
      rw [computeEpochAtSlot, UInt64.toNat_div, getCurrentEpoch_toNat] at same
      have offsetLt := mod_lt_of_div_eq olderNat same
      simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.add_lt_add_left offsetLt _)
  have fields := recordPaymentWeight_eq computed
  refine ⟨congrArg (·.slot) fields, by rw [fields], fun i => ?_⟩
  by_cases same : i = attestationPaymentPosition preset current data.slot
  · exact .inr (.inr ⟨.inl (paymentAt_recordPaymentWeight_withdrawal computed i),
      (by rwa [same])⟩)
  · exact .inl (paymentAt_recordPaymentWeight_other computed same)

private theorem accountOperations_processOperations (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    AccountOperations gloas state after :=
  processOperations_of_steps (gloas := gloas) (AccountOperations gloas) AccountOperations.trans
    AccountOperations.of_frame AccountOperations.slash
    (fun older epoch weighed => .recordPaymentWeight positive older epoch weighed) computed

private theorem account_bid {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    signed.message.slot = state.slot ∧ paymentQueue after gloas = paymentQueue state gloas ∧
      ∀ i, ∃ proposer, paymentAt after gloas i =
        if i = currentPaymentPosition preset state.slot ∧ 0 < signed.message.value then
          bidPayment signed.message proposer else paymentAt state gloas i := by
  obtain ⟨checked, recorded, recordOk, rfl⟩ := processExecutionPayloadBid_ok computed
  have slot := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.1
  by_cases paid : 0 < signed.message.value
  · obtain ⟨proposer, position, -, placed, rfl⟩ := recordBidPayment_of_pos paid recordOk
    rw [slot, UInt64.toNat_mod] at placed
    refine ⟨slot, rfl, fun i => ⟨proposer, ?_⟩⟩
    rw [paymentAt_set (state := state) rfl]
    simp only [placed, paid, and_true]
  · have free : signed.message.value = 0 :=
      Classical.byContradiction fun nonzero => paid (UInt64.pos_iff_ne_zero.mpr nonzero)
    rw [recordBidPayment_of_value_eq_zero free, Except.ok.injEq] at recordOk
    subst recorded
    exact ⟨slot, rfl, fun i => ⟨0, (by simp [paid, paymentAt])⟩⟩

private theorem account_processBlock
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- The pre-state satisfies the payment account invariants.
    {block : BeaconBlock preset fork} (holds : AccountFacts state gloas)
    -- Processing the block succeeds.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Intermediate states exist and bound each builder's post-block payment account plus debits.
    ∃ parented headed withdrawn, ∃ payload,
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      ∀ dropped, paymentQueue withdrawn gloas = (paymentQueue headed gloas).drop dropped →
      ∀ index, builderPaymentAccount after gloas index +
          owedBy index ((paymentQueue headed gloas).take dropped) ≤
        builderPaymentAccount state gloas index +
          builderPaymentBidValue index (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, bidOk, votedFrame, operatedOk, syncedFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have older := UInt64.lt_iff_toNat_lt.mp
    (latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk)
  obtain ⟨parentPayments, parentBound⟩ := account_parentPayload positive holds parentOk
  have parentInputs := payloadInputs_processParentExecutionPayload parentOk
  have headerSlot := (processBlockHeader_checks headedOk).1.trans parentInputs.slot
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
  have withdrawInputs := payloadInputs_processWithdrawals withdrawnOk
  refine ⟨parented, _, withdrawn, _, parentOk, headedOk, withdrawnOk, fun dropped dropEq => ?_⟩
  have withdrawPayments := processWithdrawals_payments gloas withdrawnOk
  obtain ⟨-, bidQueue, bidPayments⟩ := account_bid bidOk
  have bidInputs := payloadInputs_processExecutionPayloadBid bidOk
  have bidSlot : bidded.slot = withdrawn.slot := bidInputs.slot
  have bidHeader : bidded.latestBlockHeader = withdrawn.latestBlockHeader :=
    bidInputs.latestBlockHeader
  have operations := accountOperations_processOperations (gloas := gloas) positive operatedOk
  have opsInputs := payloadInputs_processOperations operatedOk
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  let position := currentPaymentPosition preset state.slot
  have withdrawSlot : withdrawn.slot = state.slot := withdrawInputs.slot.trans parentInputs.slot
  have finalSlot : after.slot = state.slot :=
    syncedFrame.slot.trans (operations.slot.trans
      (votedFrame.slot.trans (bidSlot.trans withdrawSlot)))
  have finalHeader : after.latestBlockHeader.slot = state.slot := by
    refine syncedFrame.headerSlot.trans ?_
    rw [opsInputs.latestBlockHeader, votedFrame.headerSlot]
    exact (congrArg (·.slot) bidHeader).trans
      ((congrArg (·.slot) withdrawInputs.latestBlockHeader).trans headerSlot)
  have finalBid : after.latestExecutionPayloadBid gloas = bid := by
    rw [syncedFrame.bid, opsInputs.latestExecutionPayloadBid, votedFrame.bid]
    exact latestExecutionPayloadBid_processExecutionPayloadBid bidOk
  have finalQueue : paymentQueue after gloas = (paymentQueue parented gloas).drop dropped := by
    rw [show paymentQueue after gloas = paymentQueue operated gloas by
      simp only [paymentQueue, syncedFrame.withdrawals], operations.queue,
      show paymentQueue voted gloas = paymentQueue bidded gloas by
        simp only [paymentQueue, votedFrame.withdrawals], bidQueue]
    exact dropEq
  have finalPosition : parentPosition after = some position := by
    rw [parentPosition_eq positive after, finalHeader, finalSlot, ite_eq_left rfl]
  have atVoted : ∀ i, ∃ proposer, paymentAt voted gloas i =
      if i = position ∧ 0 < bid.value then bidPayment bid proposer
      else paymentAt parented gloas i :=
    fun i => by
      obtain ⟨proposer, written⟩ := bidPayments i
      rw [withdrawSlot] at written
      refine ⟨proposer, ?_⟩
      rw [votedFrame.paymentAt, written]
      have kept : paymentAt withdrawn gloas i = paymentAt parented gloas i := by
        unfold paymentAt
        rw [withdrawPayments]
      rw [kept]
  have each : ∀ i, paymentAt after gloas i = paymentAt voted gloas i ∨
      paymentAt after gloas i = .empty ∨
      ((paymentAt after gloas i).withdrawal = (paymentAt voted gloas i).withdrawal ∨
        (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
        i < position :=
    fun i => by
      have step := operations.each i
      rw [votedFrame.slot, bidSlot, withdrawSlot] at step
      simpa only [syncedFrame.paymentAt] using step
  have parentLater : ∀ offset < epochSize preset,
      state.slot.toNat % epochSize preset ≤ offset →
      (paymentAt parented gloas (epochSize preset + offset)).weight = 0 ∧
        (paymentAt parented gloas (epochSize preset + offset)).withdrawal.amount = 0 := by
    intro offset inside past
    rcases parentPayments (epochSize preset + offset) with same | empty
    · rw [same]
      exact holds.later offset inside (fun epoch =>
        Nat.lt_of_lt_of_le (mod_lt_of_div_eq older epoch) past)
    · rw [empty]
      exact ⟨rfl, rfl⟩
  have votedOther : ∀ i, i ≠ position →
      paymentAt voted gloas i = paymentAt parented gloas i := by
    intro i apart
    obtain ⟨_, written⟩ := atVoted i
    simpa [apart] using written
  · intro index
    have pending : sumPositions (2 * epochSize preset) (pendingAccount after gloas index) ≤
        sumPositions (2 * epochSize preset) (paymentValue parented gloas index) := by
      apply sumPositions_le
      intro i _
      by_cases same : i = position
      · subst i
        simp [pendingAccount, finalPosition]
      · simp only [pendingAccount, finalPosition, Option.some.injEq, ite_eq_right (Ne.symm same)]
        rcases each i with kept | empty | ⟨withdrawal | emptyW, -⟩
        · simp only [paymentValue, kept, votedOther i same, Nat.le_refl]
        · simp only [paymentValue, empty, withdrawalValue_empty, Nat.zero_le]
        · simp only [paymentValue, withdrawal, votedOther i same, Nat.le_refl]
        · simp only [paymentValue, emptyW, withdrawalValue_empty, Nat.zero_le]
    have queue := owedBy_append (index := index) ((paymentQueue parented gloas).take dropped)
      ((paymentQueue parented gloas).drop dropped)
    rw [List.take_append_drop] at queue
    change _ + owedBy index ((paymentQueue parented gloas).take dropped) ≤ _
    have parent := parentBound index
    simp only [builderPaymentAccount_eq] at parent ⊢
    rw [finalQueue, finalBid]
    dsimp only [bid]
    omega

private theorem owedBy_payments (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) :
    owedBy index ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      sumPositions (2 * epochSize preset) (paymentValue state gloas index) := by
  have each := sum_map_range_getElem? (fun payment : BuilderPendingPayment =>
    withdrawalValue index payment.withdrawal) (state.builderPendingPayments gloas).elements.toList
  rw [Vector.length_toList] at each
  have direct : owedBy index
      ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      ((state.builderPendingPayments gloas).elements.toList.map
        fun payment : BuilderPendingPayment => withdrawalValue index payment.withdrawal).sum := by
    simp only [owedBy, List.map_map, Function.comp_def]
  rw [direct, ← each]
  apply congrArg List.sum
  apply List.map_congr_left
  intro position _
  simp only [paymentValue, paymentAt, Vector.getElem?_toList]
  cases (state.builderPendingPayments gloas).elements[position]? with
  | none => exact (withdrawalValue_empty index).symm
  | some payment => rfl

private theorem builderPaymentAccount_eq_debt (positive : preset.PaymentQuorumPositive)
    (holds : ParentFacts state gloas) (index : BuilderIndex) :
    builderPaymentAccount state gloas index =
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  simp only [builderPaymentAccount_eq, pendingBuilderTotal, owedBy_payments, paymentQueue]
  cases located : parentPaymentPosition state with
  | none =>
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have pending : sumPositions (2 * epochSize preset) (pendingAccount state gloas index) =
        sumPositions (2 * epochSize preset) (paymentValue state gloas index) :=
      sumPositions_congr fun i _ => by simp [pendingAccount, absent]
    rw [pending]
    have opened : latePaymentOpen state gloas = true := by
      unfold latePaymentOpen; rw [located]
    simp [lateBidValue, opened, builderPaymentBidValue]
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have inside : position.toNat < 2 * epochSize preset := parentPosition_lt positive found
    have split : sumPositions (2 * epochSize preset) (paymentValue state gloas index) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) +
          paymentValue state gloas index position.toNat := by
      have up := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := paymentValue state gloas index) (g := pendingAccount state gloas index)
        (a := 0) (c := paymentValue state gloas index position.toNat) inside
        (by simp [pendingAccount, found])
        (fun j _ apart => by simp [pendingAccount, found, Ne.symm apart])
      have down := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := pendingAccount state gloas index) (g := paymentValue state gloas index)
        (a := paymentValue state gloas index position.toNat) (c := 0) inside
        (by simp [pendingAccount, found])
        (fun j _ apart => by simp [pendingAccount, found, Ne.symm apart])
      simp only [sumPositions] at up down ⊢
      omega
    rw [split]
    rcases (holds position.toNat found).2 with zero | ⟨amount, builder⟩
    · have open_ : latePaymentOpen state gloas = true := by
        unfold latePaymentOpen; rw [located]; dsimp only; simp [zero]
      simp [paymentValue, withdrawalValue, zero, lateBidValue, open_, builderPaymentBidValue]
    · by_cases free : (state.latestExecutionPayloadBid gloas).value = 0
      · simp [paymentValue, withdrawalValue, amount, builder, free, lateBidValue,
          builderPaymentBidValue]
      · have closed : latePaymentOpen state gloas = false := by
          unfold latePaymentOpen; rw [located]; dsimp only; simp [amount, free]
        simp [paymentValue, withdrawalValue, amount, builder, lateBidValue, closed,
          builderPaymentBidValue]
        omega

private theorem parentFacts_of_fresh (fresh : ParentPaymentFresh state gloas) :
    ParentFacts state gloas := fun i found => by
  obtain ⟨position, located, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨weight, amount⟩ := fresh position located
  refine ⟨weight, amount.imp id fun same => ?_⟩
  simp [same, latestBidWithdrawal, bidPayment]

private theorem AccountFacts.of_fresh (positive : preset.PaymentQuorumPositive)
    (fresh : ParentPaymentFresh state gloas) (later : LaterPaymentsEmpty state gloas) :
    AccountFacts state gloas := by
  refine ⟨parentFacts_of_fresh fresh, fun offset inside past => ?_⟩
  · -- Each position of the second half after the latest block is after the parent payment.
    have empty := later (epochSize preset + offset) fun parent located => by
      have found : parentPosition state = some parent.toNat := by simp [parentPosition, located]
      rw [parentPosition_eq positive state] at found
      dsimp only [epochSize] at found ⊢
      have low := Nat.mod_lt state.latestBlockHeader.slot.toNat positive.slotsPerEpoch_bounds.1
      split at found
      · rename_i same
        have := past same
        have := Option.some.inj found
        omega
      · split at found
        · have := Option.some.inj found
          omega
        · nomatch found
    rw [empty]
    exact ⟨rfl, rfl⟩
end

section
variable {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}

private def paidUnder (named : ValidatorIndex) (queue : List BuilderPendingWithdrawal) : Nat :=
  (queue.map fun pending => if convertBuilderIndexToValidatorIndex pending.builderIndex = named
    then pending.amount.toNat else 0).sum

private theorem paidUnder_eq_owedBy {index : BuilderIndex} :
    ∀ {queue : List BuilderPendingWithdrawal}, (∀ pending ∈ queue,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0) →
    paidUnder (convertBuilderIndexToValidatorIndex index) queue = owedBy index queue
  | [], _ => rfl
  | pending :: rest, own => by
    have := paidUnder_eq_owedBy (queue := rest) fun other member =>
      own other (List.mem_cons_of_mem _ member)
    simp only [paidUnder, owedBy, List.map_cons, List.sum_cons] at this ⊢
    rw [this]
    congr 1
    by_cases same : pending.builderIndex = index
    · simp [same]
    · by_cases named : convertBuilderIndexToValidatorIndex pending.builderIndex =
          convertBuilderIndexToValidatorIndex index
      · rcases own pending List.mem_cons_self named with equal | zero
        · exact absurd equal same
        · simp [zero]
      · simp [same, named]

private theorem alias_of
    -- The fork is at or after Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- The state satisfies settled builder debt invariants.
    (holds : BuilderDebtSettled state gloas)
    -- The builder registry size fits below 2^40.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- The target builder index fits below 2^40.
    (small : index.toNat < 2 ^ 40) :
    -- Any pending withdrawal aliasing `index` either belongs to `index` or has zero amount.
    ∀ pending ∈ (state.builderPendingWithdrawals gloas).data.toList,
      convertBuilderIndexToValidatorIndex pending.builderIndex =
        convertBuilderIndexToValidatorIndex index →
        pending.builderIndex = index ∨ pending.amount = 0 := by
  intro pending member same
  by_cases inside : pending.builderIndex.toNat < 2 ^ 40
  · exact .inl ((convertBuilderIndexToValidatorIndex_inj inside small).mp same)
  · right
    have none : builderBalance state gloas pending.builderIndex = 0 :=
      Nat.eq_zero_of_not_pos fun positive => by
        have := builderIndex_lt_of_balance_pos positive
        omega
    have covered := holds.covered pending.builderIndex
    have := amount_le_owedBy member
    unfold pendingBuilderTotal at covered
    exact UInt64.toNat_inj.mp (by simp; omega)

private theorem getBuilderWithdrawals_loop_paid {prior : Array Withdrawal} {limit : UInt64} :
    -- The builder withdrawals loop pays a prefix of the pending queue into `result.withdrawals`.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
    ∃ read ≤ queue.length,
      result.processedCount = processed + read ∧
      ∀ named,
      withdrawnFrom result.withdrawals named = withdrawnFrom withdrawals named +
        paidUnder named (queue.take read)
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, Nat.le_refl _, rfl, fun _ => by simp [paidUnder]⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, Nat.zero_le _, rfl, fun _ => by simp [paidUnder]⟩
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨read, le, count, paid⟩ := getBuilderWithdrawals_loop_paid rest _ _ _ loopOk
      refine ⟨read + 1, by simpa using le, by omega, fun named => ?_⟩
      rw [paid, withdrawnFrom_push]
      simp only [paidUnder, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

private theorem getBuildersSweepWithdrawals_withdrawnFrom_zero
    -- The fork is at or after Gloas.
    {gloas : .glamsterdam ≤ fork}
    {start : WithdrawalIndex} {prior swept : Array Withdrawal} {next : WithdrawalIndex}
    {processed : Nat}
    -- The builder sweep withdrawals pass succeeds.
    (computed : getBuildersSweepWithdrawals state gloas start prior =
      .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed })
    -- The builder registry size fits below 2^40.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40) {index : BuilderIndex}
    -- The builder is present in the registry.
    {builder : Builder} (found : getBuilder state gloas index = .ok builder)
    -- The builder has not started to exit.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    -- The current epoch is before the sentinel epoch.
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH) :
    -- The builder sweep withdraws nothing from this builder.
    withdrawnFrom swept (convertBuilderIndexToValidatorIndex index) = 0 := by
  refine withdrawnFrom_eq_zero fun withdrawal member same => ?_
  obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
  obtain ⟨other, paid, _, named, paidOk, -, ready, -⟩ :=
    getBuildersSweepWithdrawals_pays computed k inside
  have equal : other = index := (convertBuilderIndexToValidatorIndex_inj
    (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp paidOk)).1; omega)
    (by have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1; omega)).mp
    (named.symm.trans same)
  subst equal
  rw [found, Except.ok.injEq] at paidOk
  subst paidOk
  rw [far] at ready
  exact early (Uint64.eq_of_le_max ready)

private theorem getValidatorsSweepWithdrawals_loop_registry {prior : Array Withdrawal}
    {epoch : Epoch} {count limit : Nat} :
    -- The validator sweep loop only emits validator indices within the validator registry.
    ∀ (visits : Nat) (withdrawals : Array Withdrawal) (next : WithdrawalIndex)
      (index : ValidatorIndex) (processed : Nat)
      {result : WithdrawalsPart},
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
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact inside
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, validatorOk, _, _, computed⟩ := computed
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
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
      exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
    · split at computed
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ (append appendedOk) rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left']
          at computed
        obtain ⟨_, _, rest⟩ := computed
        exact getValidatorsSweepWithdrawals_loop_registry visits _ _ _ _ inside rest

private theorem getExpectedWithdrawals_builder
    -- The fork is at or after Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The fork is at or after Capella.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The state satisfies settled builder debt invariants.
    (holds : BuilderDebtSettled state gloas)
    -- The validator registry size fits below 2^40.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry size fits below 2^40.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Computing expected withdrawals succeeds.
    (expectedOk : getExpectedWithdrawals state capella = .ok expected) {index : BuilderIndex}
    -- The builder index is in bounds.
    (member : index.toNat < (state.builders gloas).data.size) :
    -- Expected withdrawals for the builder split into pending-queue payments and sweep payments.
    ∃ (before swept : Array Withdrawal) (start next : WithdrawalIndex) (processed : Nat),
      getBuildersSweepWithdrawals state gloas start before =
        .ok { withdrawals := swept, withdrawalIndex := next, processedCount := processed } ∧
      withdrawnFrom before (convertBuilderIndexToValidatorIndex index) =
        owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
          expected.processedBuilderWithdrawalsCount.toNat) ∧
      withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
        withdrawnFrom (before ++ swept) (convertBuilderIndexToValidatorIndex index) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨builders, partials, swept, sweep, _, index2, index3, _, builderCount, _, sweptCount, _,
    whole, counted, buildersOk, -, partialsOk, -, sweptOk, -, sweepOk⟩ :=
    getExpectedWithdrawals_parts expectedOk
  replace buildersOk := buildersOk gloas
  replace partialsOk := partialsOk electra
  replace sweptOk := sweptOk gloas
  refine ⟨builders ++ partials, swept, index2, index3, sweptCount, sweptOk, ?_, ?_⟩
  · -- The queued builder withdrawals come first.
    unfold getBuilderWithdrawals at buildersOk
    simp only [bind_ok_iff, ensure_ok_iff] at buildersOk
    obtain ⟨_, _, _, _, loopOk⟩ := buildersOk
    obtain ⟨read, -, count, paid⟩ := getBuilderWithdrawals_loop_paid _ _ _ _ loopOk
    simp only at count paid
    subst count
    rw [counted]
    have none : withdrawnFrom partials (convertBuilderIndexToValidatorIndex index) = 0 := by
      refine withdrawnFrom_eq_zero fun withdrawal listed => ?_
      obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp listed)
      obtain ⟨pending, -, validator, -, -, same, validatorOk, -⟩ :=
        getPendingPartialWithdrawals_pays partialsOk k inside
      refine ne_convertBuilderIndexToValidatorIndex_of_lt ?_ index
      rw [same]
      have := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp validatorOk)).1
      omega
    have empty : withdrawnFrom #[] (convertBuilderIndexToValidatorIndex index) = 0 := rfl
    rw [withdrawnFrom_append, none, paid, empty, Nat.zero_add, Nat.add_zero]
    simp only [Nat.zero_add]
    have small : index.toNat < 2 ^ 40 := by omega
    refine paidUnder_eq_owedBy fun pending listed => ?_
    exact alias_of holds buildersFit small pending (List.mem_of_mem_take listed)
  · -- The sweep of validators pays validators of the registry, never a builder.
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    have registry := getValidatorsSweepWithdrawals_loop_registry _ _ _ _ _
      (fun _ absent => absurd absent (by simp)) loopOk
    have none : withdrawnFrom sweep (convertBuilderIndexToValidatorIndex index) = 0 :=
      withdrawnFrom_eq_zero fun withdrawal listed =>
        ne_convertBuilderIndexToValidatorIndex_of_lt
          (by have := registry withdrawal listed; omega) index
    rw [whole, withdrawnFrom_append, none, Nat.add_zero]

private theorem early (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (state : BeaconState preset fork) :
    getCurrentEpoch state < FAR_FUTURE_EPOCH := by
  rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat]
  have := Nat.div_le_div_left (a := state.slot.toNat) two (by omega)
  have h := state.slot.toNat_lt
  have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  omega

/-- Payload withdrawals take from a non-exiting builder only what consumed queue entries owe. -/
private theorem withdraw {gloas : .glamsterdam ≤ fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- Each epoch has at least two slots and builder debt is settled.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (holds : BuilderDebtSettled state gloas)
    -- The validator registry size fits below 2^40.
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    -- The builder registry size fits below 2^40.
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    -- Processing withdrawals succeeds.
    (computed : processWithdrawals state capella payload = .ok after)
    -- The builder is present in the registry.
    {index : BuilderIndex} {builder : Builder} (found : getBuilder state gloas index = .ok builder)
    -- The builder has not started to exit.
    (far : builder.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- Some prefix of pending builder withdrawals is consumed and matches the builder's debit.
    ∃ n, (after.builderPendingWithdrawals gloas).data.toList =
        (state.builderPendingWithdrawals gloas).data.toList.drop n ∧
      builderBalance after gloas index +
        owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take n) =
          builderBalance state gloas index := by
  have wo := computed
  unfold processWithdrawals at wo
  rw [dite_eq_left gloas] at wo
  by_cases full : isParentBlockFull state gloas = true
  · rw [ite_eq_left full] at wo
    obtain ⟨e, eo, ap⟩ := bind_ok_iff.mp wo
    have member := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp found)).1
    have paid := holds.processWithdrawals_builderBalance validatorsFit buildersFit full eo
      computed member
    refine ⟨_, (applyExpectedWithdrawals_builderQueues gloas (liftAccessor_ok.mp ap)).2, ?_⟩
    obtain ⟨before, swept, _, _, _, sweep, first, whole⟩ :=
      getExpectedWithdrawals_builder gloas holds validatorsFit buildersFit eo member
    rw [whole, withdrawnFrom_append, first, getBuildersSweepWithdrawals_withdrawnFrom_zero sweep
      buildersFit found far (fun h => (UInt64.lt_irrefl _ (h ▸ early two state)))] at paid
    simpa using paid
  · rw [ite_eq_right full] at wo
    simp only [pure, Except.pure, Except.ok.injEq] at wo
    subst wo
    exact ⟨0, by simp, by simp [owedBy]⟩
end

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t u : BeaconState p f}
  {g : .glamsterdam ≤ f} {i : BuilderIndex}

/-- The builder `b'` is `b`, with no less balance: the keys and the address stay. -/
private def Same (b b' : Builder) : Prop :=
  b'.pubkey = b.pubkey ∧ b'.xmssPubkey = b.xmssPubkey ∧
    b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = b.withdrawableEpoch ∧
    b.balance.toNat ≤ b'.balance.toNat

private theorem Same.refl (b : Builder) : Same b b := ⟨rfl, rfl, rfl, rfl, le_rfl⟩

private theorem Same.trans {a b d : Builder} (h : Same a b) (k : Same b d) : Same a d :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1,
    h.2.2.2.2.trans k.2.2.2.2⟩

/-- The entry `n` of the registry, if it has not begun to exit, stays and loses nothing. -/
private def Stays (g : .glamsterdam ≤ f) (n : ℕ) (s t : BeaconState p f) : Prop :=
  t.slot = s.slot ∧ ∀ b : Builder, (s.builders g).data[n]? = some b →
    b.withdrawableEpoch = FAR_FUTURE_EPOCH →
    ∃ b', (t.builders g).data[n]? = some b' ∧ Same b b'

private theorem Stays.refl (n : ℕ) (s : BeaconState p f) : Stays g n s s :=
  ⟨rfl, fun b h _ => ⟨b, h, .refl b⟩⟩

private theorem Stays.trans {n : ℕ} (h : Stays g n s t) (k : Stays g n t u) : Stays g n s u :=
  ⟨k.1.trans h.1, fun b e far => by
    obtain ⟨b1, e1, s1⟩ := h.2 b e far
    obtain ⟨b2, e2, s2⟩ := k.2 b1 e1 (s1.2.2.2.1.trans far)
    exact ⟨b2, e2, s1.trans s2⟩⟩

private theorem Stays.of_eq {n : ℕ} (a : t.slot = s.slot) (h : t.builders = s.builders) :
    Stays g n s t := ⟨a, fun b e _ => ⟨b, by rw [h]; exact e, .refl b⟩⟩

/-- Starting the exit of one builder leaves the others. -/
private theorem exit_other {j : BuilderIndex} {n : ℕ} (ne : j.toNat ≠ n)
    (ok : initiateBuilderExit c s g j = .ok t) : Stays g n s t := by
  simp only [initiateBuilderExit, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, set⟩ := ok
  obtain ⟨h, rfl⟩ := setBuilder_ok set
  refine ⟨by simp [BeaconState.putBuilder],
    fun b e _ => ⟨b, ?_, .refl b⟩⟩
  simp only [BeaconState.putBuilder]
  rw [Array.getElem?_set_ne _ ne]
  exact e

/-- A builder deposit takes nothing from a builder that has not begun to exit. -/
private theorem deposit (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {n : ℕ} {r : BuilderDepositRequest}
    (ok : processBuilderDepositRequest c K s g r = .ok t) : Stays g n s t := by
  rcases processBuilderDepositRequest_cases ok with rfl | ok
  · exact .refl _ _
  have fresh : ∀ b : Builder, (s.builders g).data[n]? = some b →
      b.withdrawableEpoch = FAR_FUTURE_EPOCH → getIndexForNewBuilder s g ≠ n := by
    intro b e far h
    have lt := (Array.getElem?_eq_some_iff.mp e).1
    unfold getIndexForNewBuilder at h
    simp only at h
    cases q : (s.builders g).data.findIdx? (isReusableBuilder (getCurrentEpoch s)) with
    | none => rw [q] at h; simp at h; omega
    | some k =>
      rw [q] at h
      simp only [Option.getD_some] at h
      subst h
      obtain ⟨lt', re, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp q
      rw [(Array.getElem?_eq_some_iff.mp e).2] at re
      simp only [isReusableBuilder, Bool.and_eq_true, decide_eq_true_eq, far] at re
      exact absurd (early two s) (UInt64.not_lt.mpr re.1)
  unfold applyBuilderDeposit at ok
  generalize findBuilderByPubkey s g (depositRegistryKey f r.pubkey) = found at ok
  rcases found with _ | k
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · obtain ⟨a, ao, ok⟩ := bind_ok_iff.mp ok
      have add : Stays g n s a := by
        simp only [addBuilderToRegistry, bind_ok_iff] at ao
        obtain ⟨_, _, ao⟩ := ao
        split at ao
        · cases ao
          refine ⟨rfl, fun b e far => ⟨b, ?_, .refl b⟩⟩
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ (fresh b e far)]
          exact e
        · cases ao
          refine ⟨rfl, fun b e far => ⟨b, ?_, .refl b⟩⟩
          have lt := (Array.getElem?_eq_some_iff.mp e).1
          simp only [Array.getElem?_push]
          rw [ite_eq_right (by omega)]
          exact e
      split at ok
      · obtain ⟨j, jo, ok⟩ := bind_ok_iff.mp ok
        have ex := liftAccessor_ok.mp ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at jo
        have jn := (Uint64.ofNatChecked_ok_iff.mp jo).2
        refine ⟨?_, fun b e far => ?_⟩
        · have := (exit_other (n := j.toNat + 1) (by omega) ex).1
          exact this.trans add.1
        · exact (add.trans (exit_other (by rw [jn]; exact fresh b e far) ex)).2 b e far
      · cases ok; exact add
    · cases ok; exact .refl _ _
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    dsimp only at ok
    refine ⟨?_, fun b e far => ?_⟩
    · split at ok <;>
      · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
        cases ok; rfl
    · by_cases h : k.val = n
      · subst h
        have eb : (s.builders g).data[k] = b := (Array.getElem?_eq_some_iff.mp e).2
        rw [eb, far, ite_eq_right (by simp)] at ok
        obtain ⟨w, wo, ok⟩ := bind_ok_iff.mp ok
        obtain ⟨v, vo, ok⟩ := bind_ok_iff.mp ok
        cases wo; cases ok
        rw [liftAccessor_ok, liftArith, mapError_ok_iff] at vo
        have vn := Uint64.addChecked_ok_iff.mp vo
        exact ⟨_, Array.getElem?_set_self k.isLt, rfl, rfl, rfl, far.symm,
          by change b.balance.toNat ≤ v.toNat; omega⟩
      · refine ⟨b, ?_, .refl b⟩
        split at ok <;>
        · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
          cases ok
          simp only [BeaconState.putBuilder]
          rw [Array.getElem?_set_ne _ h]
          exact e

/-- A request for an exit takes nothing from a builder, unless its own address sent it. -/
private theorem request {n : ℕ} {r : BuilderExitRequest}
    (ok : processBuilderExitRequest c s g r = .ok t) :
    t.slot = s.slot ∧ ∀ b : Builder, (s.builders g).data[n]? = some b →
      b.withdrawableEpoch = FAR_FUTURE_EPOCH →
      (r.sourceAddress = b.executionAddress ∧
        builderExitRegistryKey f r.pubkey = b.pubkey) ∨
      ∃ b', (t.builders g).data[n]? = some b' ∧ Same b b' := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨k, fo, -, ad, -, ex⟩
  · exact ⟨rfl, fun b e _ => .inr ⟨b, e, .refl b⟩⟩
  have small : k.val.toUInt64.toNat = k.val := by
    refine Uint64.toNat_toUInt64 (Nat.lt_of_not_le fun le => ?_)
    rw [processBuilderExitRequest_error_of_le (config := c) fo le] at ok; cases ok
  refine ⟨(exit_other (n := k.val.toUInt64.toNat + 1) (by omega) ex).1, fun b e far => ?_⟩
  by_cases h : k.val = n
  · subst h
    have eb : (s.builders g).data[k] = b := (Array.getElem?_eq_some_iff.mp e).2
    refine .inl ⟨by rw [← eb]; exact ad.symm, ?_⟩
    have := Array.findFinIdx?_eq_some_iff.mp fo
    rw [← eb]; exact (beq_iff_eq.mp this.1).symm
  · exact .inr ((exit_other (by omega) ex).2 b e far)

/-- The body holds a request for the exit of the builder `b`, sent from its own address. -/
private def Asked (g : .glamsterdam ≤ f) (B : BeaconBlockBody p f) (b : Builder) : Prop :=
  ∃ r ∈ ((B.parentExecutionRequests g).builderExits g).data.toList,
    r.sourceAddress = b.executionAddress ∧ builderExitRegistryKey f r.pubkey = b.pubkey

private theorem requests {n : ℕ} : ∀ {l : List BuilderExitRequest} {s t : BeaconState p f},
    l.foldlM (processBuilderExitRequest c · g ·) s = .ok t → ∀ b : Builder,
    (s.builders g).data[n]? = some b → b.withdrawableEpoch = FAR_FUTURE_EPOCH →
    (∃ r ∈ l, r.sourceAddress = b.executionAddress ∧
      builderExitRegistryKey f r.pubkey = b.pubkey) ∨
    ∃ b', (t.builders g).data[n]? = some b' ∧ Same b b'
  | [], s, t, ok, b, e, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok; exact .inr ⟨b, e, .refl b⟩
  | r :: l, s, t, ok, b, e, far => by
    rw [List.foldlM_cons] at ok
    obtain ⟨m, mo, ok⟩ := bind_ok_iff.mp ok
    rcases (request mo).2 b e far with h | ⟨b1, e1, s1⟩
    · exact .inl ⟨r, List.mem_cons_self, h⟩
    rcases requests ok b1 e1 (s1.2.2.2.1.trans far) with ⟨r', m', h⟩ | ⟨b2, e2, s2⟩
    · exact .inl ⟨r', List.mem_cons_of_mem _ m', h.1.trans s1.2.2.1, h.2.trans s1.1⟩
    · exact .inr ⟨b2, e2, s1.trans s2⟩

/-- A parent payload starts a non-exiting builder's exit only by a request from its address. -/
private theorem parent (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat) {B : BeaconBlockBody p f} {n : ℕ}
    (ok : processParentExecutionPayload c K s g B = .ok t) (b : Builder)
    (e : (s.builders g).data[n]? = some b) (far : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    Asked g B b ∨ ∃ b', (t.builders g).data[n]? = some b' ∧ Same b b' := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, s1, _, _, s2, s3, s4, _, _, s5, _, o1, od, ow, oc, ob, ox, -, ov, -, rfl⟩
  · exact .inr ⟨b, e, .refl b⟩
  have h1 : s1.builders = s.builders := settleParentPayment_builders o1
  have h2 : s2.builders = s1.builders := (builderFrame_validatorRequests od ow oc).builders
  have h5 := (processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest ov).builders
  have h3 : Stays g n s2 s3 := foldlM_ok_rel (Stays g n) (Stays.refl n) Stays.trans
    (fun _ _ _ ok => deposit two ok) ob
  obtain ⟨b1, e1, k1⟩ := h3.2 b (by rw [h2, h1]; exact e) far
  rcases requests ox b1 e1 (k1.2.2.2.1.trans far) with ⟨r, m, h⟩ | ⟨b2, e2, k2⟩
  · exact .inl ⟨r, m, h.1.trans k1.2.2.1, h.2.trans k1.1⟩
  · exact .inr ⟨b2, by change (s5.builders g).data[n]? = _; rw [h5]; exact e2, k1.trans k2⟩
end

section
variable {p : Preset} {f : Fork} {c : Config} {K : SignatureChecks} {s t : BeaconState p f}
  {g : .glamsterdam ≤ f} {i : BuilderIndex}

/-- A bid that costs a builder something passed the check of its signature. -/
private theorem signed {b : SignedExecutionPayloadBid p f}
    (ok : processExecutionPayloadBid c K s g b = .ok t)
    (cost : builderPaymentBidValue i b.message ≠ 0) : b.message.builderIndex = i ∧
      verifyExecutionPayloadBidSignature c K s g b = .ok true := by
  have e : b.message.builderIndex = i := by
    by_contra n
    exact cost (by simp only [builderPaymentBidValue]; exact ite_eq_right n)
  refine ⟨e, ?_⟩
  obtain ⟨ck, -⟩ := processExecutionPayloadBid_ok ok
  have h := (checkExecutionPayloadBid_ok_iff.mp ck).1
  unfold checkBidBuilder at h
  by_cases self : b.message.builderIndex = BUILDER_INDEX_SELF_BUILD
  · simp only [self, ite_true, ensure_ok_iff] at h
    refine absurd ?_ cost
    simp only [builderPaymentBidValue, h.1]
    by_cases z : b.message.builderIndex = i <;> simp [z]
  · simp only [self, ite_false, bind_ok_iff, ensure_ok_iff] at h
    clear ck cost ok
    grind

/-- What builder `i` owes and what is held back for its latest bid. -/
private abbrev held (s : BeaconState p f) (g : .glamsterdam ≤ f) (i : BuilderIndex) : ℕ :=
  pendingBuilderTotal s g i + lateBidValue s g i

private theorem balance_eq {b : Builder} (e : getBuilder s g i = .ok b) :
    builderBalance s g i = b.balance.toNat := by
  unfold builderBalance
  rw [getBuilder_eq_ok_iff.mp e]

/-- The check of a bid reads the keys of its builder and the signing domain only. -/
private theorem verify_congr {m : SignedExecutionPayloadBid p f} {b b' : Builder}
    -- The builder is present in `s`.
    (e : getBuilder s g m.message.builderIndex = .ok b)
    -- The builder is present in `t` with the same BLS key.
    (e' : getBuilder t g m.message.builderIndex = .ok b') (h1 : b'.pubkey = b.pubkey)
    -- The XMSS key and slot agree.
    (h2 : b'.xmssPubkey = b.xmssPubkey) (sl : t.slot = s.slot)
    -- The fork versions agree.
    (fv : t.forkVersions = s.forkVersions)
    -- The genesis validators root agrees.
    (gr : t.genesisValidatorsRoot = s.genesisValidatorsRoot) :
    -- Bid signature verification returns the same result in both states.
    verifyExecutionPayloadBidSignature c K s g m =
      verifyExecutionPayloadBidSignature c K t g m := by
  have d : getDomain c t DOMAIN_BEACON_BUILDER = getDomain c s DOMAIN_BEACON_BUILDER := by
    unfold getDomain getCurrentEpoch
    rw [sl, fv, gr]
  unfold verifyExecutionPayloadBidSignature builderSigningRoot
  rw [e, e', d]
  obtain ⟨_, _, _, _, _, _, _⟩ := b
  obtain ⟨_, _, _, _, _, _, _⟩ := b'
  cases h1
  cases h2
  rfl

/-- Two states whose entries `n` of the registry differ in the balance only. -/
private def Known (g : .glamsterdam ≤ f) (n : ℕ) (s t : BeaconState p f) : Prop :=
  ∀ b : Builder, (s.builders g).data[n]? = some b → ∃ b', (t.builders g).data[n]? = some b' ∧
    b'.pubkey = b.pubkey ∧ b'.xmssPubkey = b.xmssPubkey ∧
    b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = b.withdrawableEpoch

private theorem Known.trans {n : ℕ} {u : BeaconState p f} (h : Known g n s t) (k : Known g n t u) :
    Known g n s u := fun b e => by
  obtain ⟨b1, e1, h1, h2, h3, h4⟩ := h b e
  obtain ⟨b2, e2, k1, k2, k3, k4⟩ := k b1 e1
  exact ⟨b2, e2, k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩

private theorem Known.of_eq {n : ℕ} (h : t.builders = s.builders) : Known g n s t :=
  fun b e => ⟨b, by rw [h]; exact e, rfl, rfl, rfl, rfl⟩

/-- The withdrawals of a payload change no builder but in its balance. -/
private theorem known {n : ℕ} {capella : .shapella ≤ f}
    {payload : Until .glamsterdam f (ExecutionPayload p f)}
    (ok : processWithdrawals s capella payload = .ok t) : Known g n s t := by
  refine processWithdrawals_of (Known g n) (.of_eq rfl) (fun _ ap => ?_) ok
  obtain ⟨a, ao, -, bs⟩ := applyExpectedWithdrawals_balances ap
  refine Known.trans ?_ (.of_eq bs)
  unfold applyWithdrawals at ao
  rw [← Array.foldlM_toList] at ao
  refine foldlM_ok_rel (Known g n) (fun _ => .of_eq rfl) Known.trans (fun x w y ok => ?_) ao
  unfold applyWithdrawal at ok
  split at ok
  · obtain ⟨b, bo, set⟩ := bind_ok_iff.mp ok
    obtain ⟨h, rfl⟩ := setBuilder_ok set
    intro b' e
    simp only [BeaconState.putBuilder]
    by_cases q : (convertValidatorIndexToBuilderIndex w.validatorIndex).toNat = n
    · subst q
      cases (getBuilder_eq_ok_iff.mp bo).symm.trans e
      exact ⟨_, Array.getElem?_set_self h, rfl, rfl, rfl, rfl⟩
    · exact ⟨b', by rw [Array.getElem?_set_ne _ q]; exact e, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, set⟩ := decreaseBalance_ok ok
    unfold BeaconState.setBalance at set
    split at set <;> cases set
    exact .of_eq rfl

/-- In one block, a non-exiting builder exits only by request or loses at most its signed bid. -/
private theorem block
    -- The payment quorum is positive and each epoch has at least two slots.
    (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    -- Pre-state builder debt is covered.
    {E : ExecutionEngine p f} {B : BeaconBlock p f} (h : BuilderDebtCovered s g)
    -- Post-state builder debt is covered and validator count fits below 2^40.
    (h' : BuilderDebtCovered t g) (vf : t.validators.data.size ≤ 2 ^ 40)
    -- Builder count fits below 2^40 and block processing succeeds.
    (bf : (t.builders g).data.size ≤ 2 ^ 40) (ok : processBlock c K E s B = .ok t) {b : Builder}
    -- The builder is present and has not started to exit.
    (e : getBuilder s g i = .ok b) (far : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- Either the builder's address requested exit,
    Asked g B.body b ∨
    -- or the builder stays and its net stake falls by at most its signed bid.
    ((∃ b', getBuilder t g i = .ok b' ∧ b'.pubkey = b.pubkey ∧
      b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    builderBalance s g i + held t g i ≤ builderBalance t g i + held s g i +
      builderPaymentBidValue i (B.body.signedExecutionPayloadBid g).message ∧
    (builderPaymentBidValue i (B.body.signedExecutionPayloadBid g).message ≠ 0 →
      verifyExecutionPayloadBidSignature c K s g (B.body.signedExecutionPayloadBid g) =
        .ok true)) := by
  obtain ⟨u, v, w, d, o, q, y, uo, vo, wo, bo, f1, oo, f2, gr, sz⟩ := processBlock_gloas_steps g ok
  have hf := AccountFacts.of_fresh positive h.parentFresh h.laterEmpty
  have hf' := AccountFacts.of_fresh positive h'.parentFresh h'.laterEmpty
  obtain ⟨u', v', w', y', uo', vo', wo', led⟩ := account_processBlock positive hf ok
  cases uo.symm.trans uo'
  cases vo.symm.trans vo'
  have wy : w' = w := by
    unfold processWithdrawals at wo wo'
    rw [dite_eq_left g] at wo wo'
    exact Except.ok.inj (wo'.symm.trans wo)
  subst wy
  rcases parent two uo b (getBuilder_eq_ok_iff.mp e) far with a | ⟨b1, e1, k1⟩
  · exact .inl a
  refine .inr ?_
  have hv : v.builders = u.builders := by
    obtain ⟨_, _, e⟩ := processBlockHeader_eq vo
    rw [e]
  have ht : t.builders = w'.builders := by
    rw [f2.builders, processOperations_builders g oo, f1.builders,
      processExecutionPayloadBid_builders g bo]
  have ev : getBuilder v g i = .ok b1 := getBuilder_eq_ok_iff.mpr (by rw [hv]; exact e1)
  have far1 := k1.2.2.2.1.trans far
  have small : i.toNat < 2 ^ 40 := by
    have := (Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp ev)).1
    omega
  obtain ⟨n, qn, bal⟩ := withdraw two (h.headed uo vo).1 (Nat.le_trans gr vf) (by omega) wo ev far1
  have key := led n qn i
  rw [builderPaymentAccount_eq_debt positive hf.parent,
    builderPaymentAccount_eq_debt positive hf'.parent] at key
  have ew : builderBalance t g i = builderBalance w' g i := by unfold builderBalance; rw [ht]
  obtain ⟨b2, e2, k2⟩ : ∃ b2, getBuilder w' g i = .ok b2 ∧ b2.pubkey = b1.pubkey ∧
      b2.xmssPubkey = b1.xmssPubkey ∧
      b2.executionAddress = b1.executionAddress ∧ b2.withdrawableEpoch = b1.withdrawableEpoch := by
    obtain ⟨b2, e2, k⟩ := known (g := g) wo b1 (getBuilder_eq_ok_iff.mp ev)
    exact ⟨b2, getBuilder_eq_ok_iff.mpr e2, k⟩
  refine ⟨⟨b2, getBuilder_eq_ok_iff.mpr (by rw [ht]; exact getBuilder_eq_ok_iff.mp e2),
    k2.1.trans k1.1, k2.2.2.1.trans k1.2.2.1, k2.2.2.2.trans far1⟩, ?_, fun cost => ?_⟩
  · have := k1.2.2.2.2
    rw [balance_eq e, ew]
    rw [balance_eq ev] at bal
    simp only [held, paymentQueue] at key ⊢
    omega
  · obtain ⟨ix, sg⟩ := signed bo cost
    rw [← sg]
    have fr := (frame_processParentExecutionPayload uo).trans
      ((frame_processBlockHeader vo).trans (frame_processWithdrawals wo))
    have ex : getBuilder s g (B.body.signedExecutionPayloadBid g).message.builderIndex = .ok b := by
      rw [ix]; exact e
    have ex' : getBuilder w' g (B.body.signedExecutionPayloadBid g).message.builderIndex =
      .ok b2 := by rw [ix]; exact e2
    exact verify_congr ex ex' (k2.1.trans k1.1) (k2.2.1.trans k1.2.1) fr.slot fr.forkVersions
      fr.genesisValidatorsRoot
end

section
variable {p : Preset} {c : Config} {K : SignatureChecks} {i : BuilderIndex}

/-- One slot at one fork: the registry stays, and what is held for a builder does not grow. -/
private theorem slot {f : Fork} {g : .glamsterdam ≤ f} {s t : BeaconState p f}
    (positive : p.PaymentQuorumPositive) (h : ParentPaymentFresh s g)
    (ok : advanceSlot c K s = .ok t) :
    t.builders g = s.builders g ∧ held t g i ≤ held s g i := by
  refine ⟨advanceSlot_builders g ok, ?_⟩
  obtain ⟨next, cached, nextNat, -, cache, branch⟩ := advanceSlot_builderSplit (gloas := g) ok
  have e : t.slot = next := by
    rcases branch with ⟨-, rfl⟩ | ⟨-, _, _, -, _, _, tail⟩
    · rfl
    · exact tail.slot
  refine pendingBuilderTotal_add_lateBidValue_processSlots_le (slot := t.slot) (config := c)
    (checks := K) positive h ?_ i
  have n : t.slot.toNat = s.slot.toNat + 1 := by rw [e]; exact nextNat
  unfold processSlots
  refine bind_ok_iff.mpr ⟨(), ensure_ok_iff.mpr (UInt64.lt_iff_toNat_lt.mpr (by omega)), ?_⟩
  rw [n, Nat.add_sub_cancel_left]
  simp [advanceSlots, ok, bind, Except.bind, pure, Except.pure]

/-- Entry `i` of `y` remains builder `b` with net balance at least `m - d`. -/
private def Track (i : BuilderIndex) (b : Builder) (m d : ℕ) (y : ForkedBeaconState p) : Prop :=
  ∀ g : .glamsterdam ≤ y.fork, ∃ b', getBuilder y.state g i = .ok b' ∧
    b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
    (y.fork < .pq → b'.pubkey = b.pubkey) ∧
    m + held y.state g i ≤ builderBalance y.state g i + d

/-- State `y` comes from a PQ upgrade where builder `b` at `i` had no usable PQ registration. -/
private def Unregistered (c : Config) (i : BuilderIndex) (b : Builder)
    (y : ForkedBeaconState p) : Prop :=
  ∃ (pre : BeaconState p .hegota) (post : BeaconState p .pq) (b' : Builder),
    upgradeToPq c pre = .ok post ∧ y = ⟨.pq, post⟩ ∧
    getBuilder pre (by decide) i = .ok b' ∧ b'.pubkey = b.pubkey ∧
    b'.executionAddress = b.executionAddress ∧
    ∀ r ∈ (pre.builderPqRegistrations (by decide)).data, r.builderPubkey = b.pubkey →
      ∃ d ∈ (pre.builders (by decide)).data,
        (computeLegacyXmssPubkey d.pubkey.bytes).bytes = pqKey r.pqData

private theorem heze {b : Builder} {m d : ℕ} {pre : BeaconState p .glamsterdam}
    {post : BeaconState p .hegota}
    (h : Track i b m d ⟨.glamsterdam, pre⟩) (ok : upgradeToHeze c pre = .ok post) :
    Track i b m d ⟨.hegota, post⟩ := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  intro g
  obtain ⟨b', e, a, w, k, n⟩ := h (by dsimp only; decide)
  refine ⟨b', e, a, w, fun _ => k (by dsimp only; decide), ?_⟩
  have position : parentPaymentPosition (upgradeHezeFields c pre) = parentPaymentPosition pre := rfl
  have late : lateBidValue (upgradeHezeFields c pre) (by decide) i =
      lateBidValue pre (by decide) i := by
    unfold lateBidValue latePaymentOpen
    rw [position]
    rfl
  have total : pendingBuilderTotal (upgradeHezeFields c pre) (by decide) i =
      pendingBuilderTotal pre (by decide) i := rfl
  have bal : builderBalance (upgradeHezeFields c pre) (by decide) i =
      builderBalance pre (by decide) i := rfl
  change m + (pendingBuilderTotal (upgradeHezeFields c pre) (by decide) i +
    lateBidValue (upgradeHezeFields c pre) (by decide) i) ≤
      builderBalance (upgradeHezeFields c pre) (by decide) i + d
  rw [late, total, bal]
  exact n

private theorem pq {b : Builder} {m d : ℕ} {pre : BeaconState p .hegota} {post : BeaconState p .pq}
    (positive : p.PaymentQuorumPositive) (fresh : ParentPaymentFresh pre (by decide))
    (h : Track i b m d ⟨.hegota, pre⟩) (ok : upgradeToPq c pre = .ok post) :
    Unregistered c i b (⟨.pq, post⟩ : ForkedBeaconState p) ∨ Track i b m d ⟨.pq, post⟩ := by
  obtain ⟨b', e, a, w, k, n⟩ := h (by dsimp only; decide)
  have kb : b'.pubkey = b.pubkey := k (by dsimp only; decide)
  obtain ⟨sz, each⟩ := upgradeToPq_builders ok
  obtain ⟨lt, eb⟩ := Array.getElem?_eq_some_iff.mp (getBuilder_eq_ok_iff.mp e)
  have en := each ⟨i.toNat, lt⟩
  dsimp only [Fin.getElem_fin] at en eb
  rw [eb] at en
  generalize hs : Array.findRev? _ _ = sel at en
  cases sel with
  | some r =>
    dsimp only at en
    right
    intro g
    refine ⟨_, getBuilder_eq_ok_iff.mpr en, a, w, fun l => absurd l (by dsimp only; decide), ?_⟩
    have := pendingBuilderTotal_add_lateBidValue_upgradeToPq_le positive fresh ok i
    have bb : builderBalance post (by decide) i = builderBalance pre (by decide) i := by
      unfold builderBalance
      rw [en, getBuilder_eq_ok_iff.mp e]
    change m + held post (by decide) i ≤ builderBalance post (by decide) i + d
    rw [bb]
    exact (Nat.add_le_add_left this m).trans n
  | none =>
    refine .inl ⟨pre, post, b', ok, rfl, e, kb, a, fun r mr hr => ?_⟩
    rw [Array.findRev?_eq_find?_reverse] at hs
    have := Array.find?_eq_none.mp hs r (Array.mem_reverse.mpr mr)
    simp only [hr, kb, beq_self_eq_true, Bool.true_and, Bool.not_eq_true, Bool.not_eq_false',
      Array.any_eq_true'] at this
    obtain ⟨d, md, hd⟩ := this
    exact ⟨d, md, beq_iff_eq.mp hd⟩

/-- The upgrades due at a slot keep the track of a builder, or it had no PQ key at the PQ fork. -/
private theorem upgrades {b : Builder} {m d : ℕ} {x y : ForkedBeaconState p}
    (positive : p.PaymentQuorumPositive) (gx : .glamsterdam ≤ x.fork) (facts : ForkedPaymentFacts x)
    (h : Track i b m d x) (ok : processUpgrades c K x = .ok y) :
    (x.fork < .pq ∧ Unregistered c i b y) ∨ Track i b m d y := by
  refine (processUpgrades_induction (config := c) (checks := K) (property := fun z =>
    x.fork ≤ z.fork ∧ ForkedPaymentFacts z ∧
      ((x.fork < .pq ∧ Unregistered c i b z) ∨ Track i b m d z))
    (fun {u v} hyp nx => ?_) ⟨Nat.le_refl _, facts, .inr h⟩ ok).2.2
  obtain ⟨le, fu, hu⟩ := hyp
  refine ⟨Nat.le_trans le (Nat.le_of_lt v.property), upgradeNext_paymentFacts positive fu nx, ?_⟩
  obtain ⟨f, u⟩ := u
  have gu := Nat.le_trans gx le
  cases f
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    rcases hu with ⟨-, _, _, _, -, q, -⟩ | hu
    · cases q
    · exact .inr (heze hu wo)
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nx
    obtain ⟨w, wo, rfl⟩ := nx
    rcases hu with ⟨-, _, _, _, -, q, -⟩ | hu
    · cases q
    · rcases pq positive (fu (by dsimp only; decide)).covered.parentFresh hu wo with q | q
      · exact .inl ⟨Nat.lt_of_le_of_lt le (by dsimp only; decide), q⟩
      · exact .inr q
  case provisional => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  case pq => simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at nx
  all_goals exact absurd gu (by dsimp only; decide)
end

section
variable {p : Preset} {c : Config} {K : SignatureChecks} {i : BuilderIndex}

/-- The values of the bids of builder `i` in the blocks of a run from Gloas on. -/
private abbrev bids (i : BuilderIndex) {x y : ForkedBeaconState p} (run : Run c K x y) : List ℕ :=
  run.stepList fun st => st.casesOn (fun _ => []) fun {f _ _} _ signed _ _ =>
    if h : .glamsterdam ≤ f then
      [builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message] else []

/-- Run conclusion: a requested exit, missing PQ registration at PQ, or the signed-bid bound. -/
private def Goal (i : BuilderIndex) (b : Builder) (m d : ℕ) {x y : ForkedBeaconState p}
    (run : Run c K x y) : Prop :=
  (∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState p f) (E : ExecutionEngine p f)
    (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
    (ok : applySignedBlock c K E s B true = .ok t) (b' : Builder),
    run.Contains (.block E B due ok) ∧ getBuilder s h i = .ok b' ∧
    b'.executionAddress = b.executionAddress ∧ (f < .pq → b'.pubkey = b.pubkey) ∧
    Asked h B.message.body b') ∨
  (∃ (u v : ForkedBeaconState p) (ok : advanceSlotAcross c K u = .ok v),
    run.Contains (.slot ok) ∧ u.fork < .pq ∧ Unregistered c i b v) ∨
  (Track i b m (d + (bids i run).sum) y ∧
    ∀ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState p f) (E : ExecutionEngine p f)
      (B : SignedBeaconBlock p f) (due : upgradeDue c ⟨f, s⟩ = false)
      (ok : applySignedBlock c K E s B true = .ok t),
      run.Contains (.block E B due ok) →
      builderPaymentBidValue i (B.message.body.signedExecutionPayloadBid h).message ≠ 0 →
      ∃ b', getBuilder s h i = .ok b' ∧ b'.executionAddress = b.executionAddress ∧
        (f < .pq → b'.pubkey = b.pubkey) ∧
        verifyExecutionPayloadBidSignature c K s h (B.message.body.signedExecutionPayloadBid h) =
          .ok true)

private theorem walk (positive : p.PaymentQuorumPositive) (two : 2 ≤ p.SLOTS_PER_EPOCH.toNat)
    {x y : ForkedBeaconState p} (run : Run c K x y) (gx : .glamsterdam ≤ x.fork)
    (fx : ForkedPaymentFacts x) {b : Builder} {m d : ℕ} (h : Track i b m d x)
    (vf : y.state.validators.data.size ≤ 2 ^ 40)
    (bf : ∀ g : .glamsterdam ≤ y.fork, (y.state.builders g).data.size ≤ 2 ^ 40) :
    ForkedPaymentFacts y ∧ Goal i b m d run := by
  induction run with
  | nil =>
    exact ⟨fx, .inr (.inr ⟨by simpa [bids, Run.stepList] using h,
      fun _ _ _ _ _ _ _ _ q => nomatch q⟩)⟩
  | @snoc z y pre st ih =>
    have cs := st.chainStep
    have gz : .glamsterdam ≤ z.fork := Nat.le_trans gx (fork_le_of_chainSteps pre.chainSteps)
    have gy : .glamsterdam ≤ y.fork := Nat.le_trans gz cs.fork_le
    obtain ⟨fz, G⟩ := ih (Nat.le_trans cs.registryGrows vf)
      fun g => Nat.le_trans (cs.buildersGrowAcross g _) (bf gy)
    have fy := fz.chainStep positive two cs (fun _ => vf) bf
    refine ⟨fy, ?_⟩
    rcases G with ⟨f, h, s, t, E, B, due, ok, b', q, r⟩ | ⟨u, v, ok, q, r⟩ | ⟨tr, sg⟩
    · exact .inl ⟨f, h, s, t, E, B, due, ok, b', .earlier q st, r⟩
    · exact .inr (.inl ⟨u, v, ok, .earlier q st, r⟩)
    cases st with
    | slot ok =>
      obtain ⟨a, ao, up⟩ := bind_ok_iff.mp ok
      have ta : Track i b m (d + (bids i pre).sum) ⟨z.fork, a⟩ := fun g => by
        obtain ⟨b', e, h1, h2, h3, n⟩ := tr g
        obtain ⟨r1, r2⟩ := slot (i := i) positive (fz g).covered.parentFresh ao
        refine ⟨b', getBuilder_eq_ok_iff.mpr (by rw [r1]; exact getBuilder_eq_ok_iff.mp e), h1, h2,
          h3, ?_⟩
        have : builderBalance a g i = builderBalance z.state g i := by
          unfold builderBalance; rw [r1]
        change m + held a g i ≤ builderBalance a g i + _
        omega
      rcases upgrades (x := ⟨z.fork, a⟩) positive gz
        (fun g => (fz g).advanceSlot positive ao) ta up with ⟨l, q⟩ | q
      · exact .inr (.inl ⟨_, _, ok, .last pre _, l, q⟩)
      · refine .inr (.inr ⟨by simpa [bids, Run.stepList] using q, fun f h s t E B due ok q => ?_⟩)
        cases q with
        | earlier q _ => exact sg f h s t E B due ok q
    | @block f s t E B due ok =>
      obtain ⟨b1, e, h1, h2, h3, n⟩ := tr gz
      have po : processBlock c K E s B.message = .ok t := by
        obtain ⟨r, rfl⟩ := applySignedBlock_steps ok
        exact r.processedOk
      rcases block (i := i) positive two (fz gz).covered (fy gy).covered vf (bf gy) po e h2 with
        a | ⟨⟨b2, e2, k1, k2, k3⟩, le, sig⟩
      · exact .inl ⟨f, gz, s, t, E, B, due, ok, b1, .last pre _, e, h1, h3, a⟩
      refine .inr (.inr ⟨fun g => ⟨b2, e2, k2.trans h1, k3, fun l => k1.trans (h3 l), ?_⟩,
        fun f' h s' t' E' B' due' ok' q cost => ?_⟩)
      · have : (bids i (.snoc pre (.block E B due ok))).sum = (bids i pre).sum +
            builderPaymentBidValue i (B.message.body.signedExecutionPayloadBid gz).message := by
          have g' : Fork.glamsterdam ≤ f := gz
          simp [bids, Run.stepList, g']
        rw [this]
        change m + held s gz i ≤ builderBalance s gz i + _ at n
        have le' : builderBalance s gz i + held t gz i ≤ builderBalance t gz i + held s gz i +
          builderPaymentBidValue i (B.message.body.signedExecutionPayloadBid gz).message := le
        change m + held t gz i ≤ builderBalance t gz i + _
        clear le vf bf
        omega
      · cases q with
        | last => exact ⟨b1, e, h1, h3, sig cost⟩
        | earlier q _ => exact sg f' h s' t' E' B' due' ok' q cost
end

/-- From Gloas through PQ, a non-exiting builder loses stake only by prior debt and signed bids.

The two exceptions are a builder exit request from its address or lacking a PQ key at PQ. -/
theorem Run.builderStake_lowerBound_through_pq {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The chain starts from a valid genesis state.
    (genesis : Genesis config checks g)
    -- The prefix run reaches `x` from genesis.
    (before : Run config checks g x)
    -- The observed run advances from `x` to `y`.
    (run : Run config checks x y)
    -- The starting state `x` is at or after Gloas.
    (gloas : .glamsterdam ≤ x.fork)
    -- The ending state `y` is at or after Gloas.
    (gloas' : .glamsterdam ≤ y.fork)
    -- The final validator registry size fits below 2^40.
    (validatorsFit : y.state.validators.data.size ≤ 2 ^ 40)
    -- The final builder registry size fits below 2^40.
    (buildersFit : (y.state.builders gloas').data.size ≤ 2 ^ 40)
    {i : BuilderIndex} {b : Builder}
    -- The builder is present at index `i` in `x`.
    (found : getBuilder x.state gloas i = .ok b)
    -- The builder has not started to exit at `x`.
    (staying : b.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    -- The address of the builder asked for its exit.
    (∃ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
      (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
      (current : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t) (b' : Builder),
      run.Contains (.block engine signed current ok) ∧ getBuilder s h i = .ok b' ∧
      b'.executionAddress = b.executionAddress ∧ (f < .pq → b'.pubkey = b.pubkey) ∧
      ∃ r ∈ ((signed.message.body.parentExecutionRequests h).builderExits h).data.toList,
        r.sourceAddress = b.executionAddress ∧
        builderExitRegistryKey f r.pubkey = b'.pubkey) ∨
    -- The upgrade to PQ found no registration of a PQ key that counts for the builder.
    (∃ (u v : ForkedBeaconState preset) (ok : advanceSlotAcross config checks u = .ok v),
      run.Contains (.slot ok) ∧ u.fork < .pq ∧
      ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) (b' : Builder),
        upgradeToPq config pre = .ok post ∧ v = ⟨.pq, post⟩ ∧
        getBuilder pre (by decide) i = .ok b' ∧ b'.pubkey = b.pubkey ∧
        b'.executionAddress = b.executionAddress ∧
        ∀ r ∈ (pre.builderPqRegistrations (by decide)).data, r.builderPubkey = b.pubkey →
          ∃ d ∈ (pre.builders (by decide)).data,
            (computeLegacyXmssPubkey d.pubkey.bytes).bytes = pqKey r.pqData) ∨
    -- Or the builder is still there, and only its own bids lowered what it has.
    ((∃ b', getBuilder y.state gloas' i = .ok b' ∧
        b'.executionAddress = b.executionAddress ∧ b'.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
        (y.fork < .pq → b'.pubkey = b.pubkey) ∧
        b.balance.toNat +
            (pendingBuilderTotal y.state gloas' i + lateBidValue y.state gloas' i) ≤
          b'.balance.toNat +
            (pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) +
            (run.stepList fun step => step.casesOn (fun _ => []) fun {f _ _} _ signed _ _ =>
              if h : .glamsterdam ≤ f then
                [builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message]
              else []).sum) ∧
      ∀ (f : Fork) (h : .glamsterdam ≤ f) (s t : BeaconState preset f)
        (engine : ExecutionEngine preset f) (signed : SignedBeaconBlock preset f)
        (current : upgradeDue config ⟨f, s⟩ = false)
        (ok : applySignedBlock config checks engine s signed true = .ok t),
        run.Contains (.block engine signed current ok) →
        builderPaymentBidValue i (signed.message.body.signedExecutionPayloadBid h).message ≠ 0 →
        ∃ b', getBuilder s h i = .ok b' ∧ b'.executionAddress = b.executionAddress ∧
          (f < .pq → b'.pubkey = b.pubkey) ∧
          verifyExecutionPayloadBidSignature config checks s h
            (signed.message.body.signedExecutionPayloadBid h) = .ok true) := by
  have cs := run.chainSteps
  have fx := before.paymentFacts positive twoSlots genesis
    (fun _ => Nat.le_trans (registryGrows_of_chainSteps cs) validatorsFit)
    (fun g => Nat.le_trans (buildersGrowAcross_of_chainSteps cs g gloas') buildersFit)
  have start : Track i b b.balance.toNat
      (pendingBuilderTotal x.state gloas i + lateBidValue x.state gloas i) x :=
    fun _ => ⟨b, found, rfl, staying, fun _ => rfl, by rw [balance_eq found]⟩
  rcases (walk positive twoSlots run gloas fx start validatorsFit fun _ => buildersFit).2 with
    ⟨f, h, s, t, E, B, due, ok, b', q, e, a, k, r, m, r1, r2⟩ | q | ⟨tr, sg⟩
  · exact .inl ⟨f, h, s, t, E, B, due, ok, b', q, e, a, k, r, m, r1.trans a, r2⟩
  · exact .inr (.inl q)
  · obtain ⟨b', e, a, w, k, n⟩ := tr gloas'
    rw [balance_eq e] at n
    exact .inr (.inr ⟨⟨b', e, a, w, k, by rw [Nat.add_assoc b'.balance.toNat]; exact n⟩, sg⟩)

end BuilderStakePq

end EthLib.Consensus
