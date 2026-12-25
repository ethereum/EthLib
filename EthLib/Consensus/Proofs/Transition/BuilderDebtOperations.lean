module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
public import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: the operations of a block keep the builder debt invariant

[EIP-7732] adds the cancellation of the payments and their weight.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## Cancelled payments -/

/-- Cancelling the payments of a proposer empties each of its payments and keeps the others. -/
theorem paymentAt_cancelProposerPayments {gloas : .glamsterdam ≤ fork}
    {proposer : ValidatorIndex} (position : Nat) :
    paymentAt (cancelProposerPayments state gloas proposer) gloas position =
      if (paymentAt state gloas position).proposerIndex = proposer then .empty
      else paymentAt state gloas position := by
  have general : ∀ found : Option BuilderPendingPayment,
      (found.map fun payment =>
        if payment.proposerIndex = proposer then .empty else payment).getD .empty =
        if (found.getD .empty).proposerIndex = proposer then .empty else found.getD .empty := by
    intro found
    cases found <;> simp
  simp only [paymentAt, cancelProposerPayments, Serialization.Ssz.RootedVector.ofVector]
  rw [Vector.getElem?_map]
  exact general _

private theorem payments_cancelProposerPayments {gloas : .glamsterdam ≤ fork}
    {proposer : ValidatorIndex} :
    ((cancelProposerPayments state gloas proposer).builderPendingPayments gloas).elements.toList =
      (state.builderPendingPayments gloas).elements.toList.map fun payment =>
        if payment.proposerIndex = proposer then .empty else payment := by
  simp [cancelProposerPayments, Serialization.Ssz.RootedVector.ofVector, Vector.toList_map]

/-- Cancelling payments never raises the debt plus the reserve of each builder.

A cancelled parent payment moves its amount from the debt to the reserve. -/
private theorem pendingBuilderTotal_add_lateBidValue_cancelProposerPayments_le
    {gloas : .glamsterdam ≤ fork} {proposer : ValidatorIndex}
    (fresh : ParentPaymentFresh state gloas) (index : BuilderIndex) :
    pendingBuilderTotal (cancelProposerPayments state gloas proposer) gloas index +
        lateBidValue (cancelProposerPayments state gloas proposer) gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  obtain ⟨cancel, cancelDef⟩ : ∃ cancel : BuilderPendingPayment → BuilderPendingPayment,
      cancel = fun payment => if payment.proposerIndex = proposer then .empty else payment :=
    ⟨_, rfl⟩
  obtain ⟨payments, paymentsDef⟩ :=
    (⟨_, rfl⟩ : ∃ payments, payments = (state.builderPendingPayments gloas).elements.toList)
  have total : pendingBuilderTotal (cancelProposerPayments state gloas proposer) gloas index =
      owedBy index (state.builderPendingWithdrawals gloas).data.toList +
        owedBy index ((payments.map cancel).map (·.withdrawal)) := by
    simp only [pendingBuilderTotal, payments_cancelProposerPayments, cancelDef, paymentsDef]
    rfl
  -- A cancelled payment owes at most what it owed.
  have each : ∀ payment,
      owedBy index [(cancel payment).withdrawal] ≤ owedBy index [payment.withdrawal] := by
    intro payment
    simp only [cancelDef]
    split <;> simp [owedBy, BuilderPendingPayment.empty]
  have pointwise : owedBy index ((payments.map cancel).map (·.withdrawal)) ≤
      owedBy index (payments.map (·.withdrawal)) :=
    owedBy_le_of_forall (by simp) fun k _ inside => by
      simpa using each (payments[k]'(by simpa using inside))
  have bid : (cancelProposerPayments state gloas proposer).latestExecutionPayloadBid gloas =
      state.latestExecutionPayloadBid gloas := rfl
  rw [total]
  unfold pendingBuilderTotal
  rw [← paymentsDef]
  -- A cancelled payment other than that of the parent only lowers the debt.
  by_cases opened : latePaymentOpen (cancelProposerPayments state gloas proposer) gloas =
    latePaymentOpen state gloas
  · have late : lateBidValue (cancelProposerPayments state gloas proposer) gloas index =
        lateBidValue state gloas index := by
      simp only [lateBidValue, opened, bid]
    rw [late]
    omega
  -- The reserve opens only when the parent payment, with an amount, is cancelled.
  have position : parentPaymentPosition (cancelProposerPayments state gloas proposer) =
      parentPaymentPosition state := rfl
  unfold latePaymentOpen at opened
  rw [position] at opened
  rcases found : parentPaymentPosition state with _ | parent
  · simp [found] at opened
  rw [found] at opened
  simp only [paymentAt_cancelProposerPayments] at opened
  split at opened
  case isFalse => exact absurd rfl opened
  rename_i cancelled
  have amount : (paymentAt state gloas parent.toNat).withdrawal.amount ≠ 0 := by
    intro zero
    simp [zero, BuilderPendingPayment.empty] at opened
  have closed : lateBidValue state gloas index = 0 := by
    simp [lateBidValue, latePaymentOpen, found, amount]
  have reserved : lateBidValue (cancelProposerPayments state gloas proposer) gloas index =
      owedBy index [latestBidWithdrawal state gloas] := by
    simp [lateBidValue, latePaymentOpen, position, found, paymentAt_cancelProposerPayments,
      cancelled, BuilderPendingPayment.empty, owedBy, latestBidWithdrawal, bidPayment, bid]
  have pays := ((fresh parent found).2.resolve_left amount)
  have length : payments.length = 2 * preset.SLOTS_PER_EPOCH.toNat := by simp [paymentsDef]
  have inside : parent.toNat < payments.length := by
    rw [length]
    refine Nat.lt_of_not_le fun outside => amount ?_
    simp [paymentAt, outside, BuilderPendingPayment.empty]
  have read : paymentAt state gloas parent.toNat = payments[parent.toNat] := by
    rw [paymentAt_of_lt (length ▸ inside)]
    simp only [paymentsDef, Vector.getElem_toList]
    rfl
  -- Put the parent payment back in the cancelled list, then compare position by position.
  have moved := owedBy_set (index := index)
    (withdrawals := (payments.map cancel).map (·.withdrawal)) (k := parent.toNat)
    (by simpa using inside) payments[parent.toNat].withdrawal
  have gone : ((payments.map cancel).map (·.withdrawal))[parent.toNat]'(by simpa using inside) =
      BuilderPendingPayment.empty.withdrawal := by
    simp only [List.getElem_map, cancelDef, ← read, cancelled, ite_true]
  have back : owedBy index (((payments.map cancel).map (·.withdrawal)).set parent.toNat
      payments[parent.toNat].withdrawal) ≤ owedBy index (payments.map (·.withdrawal)) := by
    refine owedBy_le_of_forall (by simp) fun k _ _ => ?_
    simp only [List.getElem_set]
    split
    · subst_vars
      simp
    · simpa using each (payments[k]'(by simpa using ‹k < (payments.map _).length›))
  rw [read] at pays
  rw [gone, pays] at moved
  rw [pays] at back
  rw [closed, reserved]
  have empty : owedBy index [BuilderPendingPayment.empty.withdrawal] = 0 := by
    simp [owedBy, BuilderPendingPayment.empty]
  omega

/-- Cancelling the payments of the blocks of a proposer keeps the builder debt invariant. -/
theorem BuilderDebtCovered.cancelProposerPayments {gloas : .glamsterdam ≤ fork}
    {proposer : ValidatorIndex} (holds : BuilderDebtCovered state gloas) :
    BuilderDebtCovered (cancelProposerPayments state gloas proposer) gloas := by
  have position : parentPaymentPosition
      (EthLib.Consensus.cancelProposerPayments state gloas proposer) =
      parentPaymentPosition state := rfl
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun parent found => ?_,
    fun k later => ?_⟩
  · exact Nat.le_trans
      (pendingBuilderTotal_add_lateBidValue_cancelProposerPayments_le holds.parentFresh index)
      (holds.covered index)
  · refine (holds.exitedClear index builder found exited).mono
      (pendingBuilderTotal_add_lateBidValue_cancelProposerPayments_le holds.parentFresh index)
      (pendingPaymentsOwed_le_of_read (fun k => ?_) index)
    rw [paymentAt_cancelProposerPayments]
    split
    · exact .inr rfl
    · exact .inl rfl
  · rw [position] at found
    rw [paymentAt_cancelProposerPayments]
    split
    · simp [BuilderPendingPayment.empty]
    · exact holds.parentFresh parent found
  · rw [paymentAt_cancelProposerPayments,
      holds.laterEmpty k fun parent found => later parent (position ▸ found)]
    simp

/-- From Gloas, slashing a validator keeps the builder fields, then cancels payments of a proposer.
-/
theorem slashValidator_eq_cancelProposerPayments {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ∃ last proposer, BuilderFrame state last ∧
      after = Consensus.cancelProposerPayments last gloas proposer := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have loweredFrame : BuilderFrame run.marked run.lowered := by
    refine BuilderFrame.trans ?_ (builderFrame_decreaseBalance run.loweredOk)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have frame : BuilderFrame state run.whistleblowerPaid :=
    (builderFrame_initiateValidatorExit run.exitedOk).trans <|
      (builderFrame_setValidator run.markedOk).trans <|
      loweredFrame.trans <|
      (builderFrame_increaseBalance run.raisedOk).trans
        (builderFrame_increaseBalance run.whistleblowerPaidOk)
  -- The witness is the result with the payments from before the slashing.
  refine ⟨{ after with builderPendingPayments := state.builderPendingPayments }, slashedIndex,
    ?_, ?_⟩
  · -- The writes after the whistleblower is paid keep the builder fields other than the payments.
    rw [done, run.result_writes]
    exact ⟨frame.slot, frame.headerSlot, frame.builders, rfl, frame.withdrawals, frame.bid⟩
  -- The result cancels the payments of the state for the blocks of the slashed validator.
  · have cancelled : after.builderPendingPayments = fun _ => .ofVector
        ((state.builderPendingPayments gloas).elements.map fun payment =>
          if payment.proposerIndex = slashedIndex then .empty else payment) :=
      funext fun _ => slashValidator_payments gloas computed
    simp only [Consensus.cancelProposerPayments, ← cancelled]

/-- From Gloas, slashing a validator keeps the builder debt invariant. -/
theorem BuilderDebtCovered.slashValidator {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (holds : BuilderDebtCovered state gloas)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    BuilderDebtCovered after gloas := by
  obtain ⟨_, _, frame, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  exact (holds.of_frame frame).cancelProposerPayments

/-- From Gloas, slashing a validator keeps the builders. -/
private theorem builders_slashValidator {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    after.builders = state.builders := by
  obtain ⟨_, _, frame, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  exact frame.builders

/-- A slashing keeps each payment, or empties it. -/
theorem paymentAt_slashValidator {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after)
    (position : Nat) :
    paymentAt after gloas position = paymentAt state gloas position ∨
      paymentAt after gloas position = .empty := by
  obtain ⟨_, _, frame, rfl⟩ := slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  rw [paymentAt_cancelProposerPayments, frame.paymentAt gloas]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A slashing keeps the slot, and keeps or empties each pending payment. -/
theorem paymentWrites_slashValidator {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    PaymentWrites state after gloas :=
  ⟨(payloadInputs_slashValidator computed).slot, fun position =>
    (paymentAt_slashValidator computed position).imp_right .inl⟩

/-! ## Weighed payments -/

/-- Weighing a payment keeps the withdrawal of each payment. -/
private theorem recordPaymentWeight_withdrawals {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    (after.builderPendingPayments gloas).elements.toList.map (·.withdrawal) =
      (state.builderPendingPayments gloas).elements.toList.map (·.withdrawal) := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.map_set]
  apply List.ext_getElem (by simp)
  intro k _ _
  rw [List.getElem_set]
  split
  · subst_vars
    simp only [List.getElem_map, Vector.getElem_toList]
    rfl
  · rfl

/-- Weighing a payment keeps the withdrawal at each position. -/
theorem paymentAt_recordPaymentWeight_withdrawal {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (position : Nat) :
    (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal := by
  have same := congrArg (·[position]?) (recordPaymentWeight_withdrawals computed)
  simp only [List.getElem?_map, Vector.getElem?_toList] at same
  unfold paymentAt
  revert same
  cases (after.builderPendingPayments gloas).elements[position]? <;>
    cases (state.builderPendingPayments gloas).elements[position]? <;> simp

/-- Weighing a payment keeps the proposer that each payment names. -/
theorem paymentAt_recordPaymentWeight_proposerIndex {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (position : Nat) :
    (paymentAt after gloas position).proposerIndex =
      (paymentAt state gloas position).proposerIndex := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  rename_i inside
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  rw [paymentAt_set (state := state) rfl]
  split
  · rename_i same
    rw [same, paymentAt_of_lt inside]
  · rfl

/-- Weighing a payment keeps each payment at another position. -/
theorem paymentAt_recordPaymentWeight_other {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {position : Nat}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (other : position ≠ attestationPaymentPosition preset current data.slot) :
    paymentAt after gloas position = paymentAt state gloas position := by
  have kept := recordPaymentWeight_other computed other
  simp only [Serialization.Ssz.RootedVector.getElem?_eq] at kept
  simp only [paymentAt, kept]

/-- Weighing a payment with no amount leaves the state as it was. -/
theorem recordPaymentWeight_of_amount_eq_zero {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (zero : (paymentAt state gloas
      (attestationPaymentPosition preset current data.slot)).withdrawal.amount = 0) :
    after = state :=
  recordPaymentWeight_of_noWeight computed (.inr fun payment found => by
    rw [Serialization.Ssz.RootedVector.getElem?_eq] at found
    simpa only [paymentAt, found, Option.getD_some] using zero)

/-- Weighing a payment keeps each payment of no bid empty. -/
theorem paymentAt_recordPaymentWeight_empty {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {position : Nat}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (empty : paymentAt state gloas position = .empty) :
    paymentAt after gloas position = .empty := by
  by_cases weighed : position = attestationPaymentPosition preset current data.slot
  · rw [recordPaymentWeight_of_amount_eq_zero computed (by rw [← weighed, empty]; rfl)]
    exact empty
  · rw [paymentAt_recordPaymentWeight_other computed weighed]
    exact empty

/-- After the first slot, a current vote in its epoch never weighs the payment of the state's slot.

A vote of the current epoch at that position would be at the slot of the state.

The block root at that slot is not yet known, so weighing it fails. -/
theorem attestationPaymentPosition_ne_of_recordPaymentWeight
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The vote `data`, the flag `current` of the current epoch, two participations, the attesters.
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {current : Bool}
    {before updated : EpochParticipation preset fork} {attesters : List ValidatorIndex}
    -- The slot of the state is not the first slot.
    (started : state.slot ≠ 0)
    -- A vote of the current epoch is for a slot of that epoch.
    (epoch : current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch state)
    -- Weighing the payment of the vote takes `state` to `after`.
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    -- The weighed position is not that of the payment of the slot of the state.
    (preset.SLOTS_PER_EPOCH + state.slot % preset.SLOTS_PER_EPOCH).toNat ≠
      attestationPaymentPosition preset current data.slot := by
  obtain ⟨one, fits⟩ := positive.slotsPerEpoch_bounds
  intro same
  have stateLow := Nat.mod_lt state.slot.toNat one
  have dataLow := Nat.mod_lt data.slot.toNat one
  unfold attestationPaymentPosition at same
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod,
      UInt64.toNat_zero] at same
    omega
  -- A vote of the current epoch at the position of the parent is at the slot of the state.
  simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod] at same
  have epochs := congrArg UInt64.toNat (epoch rfl)
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at epochs
  have remainders : data.slot.toNat % preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    omega
  have slots := Nat.div_add_mod data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [epochs, remainders, Nat.div_add_mod] at slots
  have equal : data.slot = state.slot := UInt64.toNat_inj.mp slots.symm
  -- The block root at the slot of the state is not yet known.
  obtain ⟨_, sameOk⟩ := recordPaymentWeight_sameSlot computed
  simp [isAttestationSameSlot, getBlockRootAtSlot, equal, started, bind, Except.bind] at sameOk

/-- Weighing a payment keeps the builder debt invariant once a block has run its header. -/
private theorem BuilderDebtCovered.recordPaymentWeight
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The vote `data`, the flag `current` of the current epoch, two participations, the attesters.
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {current : Bool}
    {before updated : EpochParticipation preset fork} {attesters : List ValidatorIndex}
    -- The latest block header is at the slot of `state`.
    (header : state.latestBlockHeader.slot = state.slot)
    -- That slot is not the first slot.
    (started : state.slot ≠ 0)
    -- A vote of the current epoch is for a slot of that epoch.
    (epoch : current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch state)
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- Weighing the payment of the vote takes `state` to `after`.
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    -- The invariant holds at `after`.
    BuilderDebtCovered after gloas := by
  -- An attestation adds weight to the payment of the block of its slot.
  --
  -- It adds weight only to a payment with an amount.
  --
  -- Its slot is before the slot of the state, so it never weighs the payment of the block itself.
  obtain ⟨one, fits⟩ := positive.slotsPerEpoch_bounds
  have rest := recordPaymentWeight_eq computed
  have position : parentPaymentPosition after = parentPaymentPosition state := by
    rw [rest]
    rfl
  have total : ∀ index,
      pendingBuilderTotal after gloas index = pendingBuilderTotal state gloas index := by
    intro index
    unfold pendingBuilderTotal
    rw [recordPaymentWeight_withdrawals computed, rest]
  have opened : latePaymentOpen after gloas = latePaymentOpen state gloas := by
    unfold latePaymentOpen
    rw [position]
    split <;> simp only [paymentAt_recordPaymentWeight_withdrawal computed]
  have bid : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid := by rw [rest]
  have late : ∀ index, lateBidValue after gloas index = lateBidValue state gloas index :=
    fun _ => by simp only [lateBidValue, opened, bid]
  have owed : ∀ index,
      pendingPaymentsOwed after gloas index = pendingPaymentsOwed state gloas index := by
    intro index
    unfold pendingPaymentsOwed
    rw [recordPaymentWeight_withdrawals computed]
  have builders : after.builders = state.builders := by rw [rest]
  have balance : ∀ index, builderBalance after gloas index = builderBalance state gloas index :=
    fun _ => by simp only [builderBalance, builders]
  have parentAt : parentPaymentPosition state =
      some (preset.SLOTS_PER_EPOCH + state.slot % preset.SLOTS_PER_EPOCH) := by
    simp [parentPaymentPosition, slotPaymentPosition, header, getCurrentEpoch]
  -- The weighed position is not that of the parent.
  have apart := attestationPaymentPosition_ne_of_recordPaymentWeight positive started epoch computed
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun parent found => ?_,
    fun k later => ?_⟩
  · rw [total, late, balance]
    exact holds.covered index
  · rw [total, late, owed]
    exact holds.exitedClear index builder (by rwa [builders] at found) exited
  · rw [position, parentAt] at found
    cases found
    rw [paymentAt_recordPaymentWeight_other computed apart]
    simpa only [latestBidWithdrawal, bid] using holds.parentFresh _ parentAt
  · exact paymentAt_recordPaymentWeight_empty computed
      (holds.laterEmpty k fun parent found => later parent (position ▸ found))

/-- Setting the participation flags of an epoch keeps the builder fields. -/
private theorem builderFrame_setEpochParticipation {current : Bool}
    {participation : EpochParticipation preset fork} :
    BuilderFrame state (setEpochParticipation state current participation) := by
  rw [setEpochParticipation_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- From Gloas, an attestation keeps the builder fields, then weighs a payment. -/
private theorem processAttestation_eq_recordPaymentWeight
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The attestation takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- A state `raised`, a vote `data`, a flag `current`, two participations and the attesters.
    ∃ (raised : BeaconState preset fork) (data : AttestationData) (current : Bool)
      (before updated : EpochParticipation preset fork) (attesters : List ValidatorIndex),
      -- The step to `raised` keeps the builder fields and the two slots.
      BuilderFrame state raised ∧
        -- The vote is for a slot before that of `raised`.
        data.slot < raised.slot ∧
        -- A vote of the current epoch is for a slot of that epoch.
        (current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch raised) ∧
        -- Weighing the payment of the vote takes `raised` to `after`.
        recordPaymentWeight raised gloas data current before updated attesters = .ok after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have frame : BuilderFrame state run.raised :=
    builderFrame_setEpochParticipation.trans (builderFrame_increaseBalance run.raisedOk)
  -- The flags read the root of the block at the slot of the vote, which must be in the past.
  have flags := run.earnedOk
  unfold getAttestationParticipationFlagIndices at flags
  simp only [bind_ok_iff] at flags
  obtain ⟨_, _, _, _, _, read, -⟩ := flags
  refine ⟨run.raised, _, _, _, _, _, frame, ?_, fun current => ?_, run.weighedOk gloas⟩
  · rw [frame.slot]
    exact (getBlockRootAtSlot_read read).1
  · have epochs : getCurrentEpoch run.raised = getCurrentEpoch state := by
      unfold getCurrentEpoch
      rw [frame.slot]
    rw [epochs, ← run.slotEpochOk]
    simpa using current

/-- From Gloas, an attestation keeps the withdrawal of each payment. -/
theorem paymentAt_processAttestation_withdrawal {gloas : .glamsterdam ≤ fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (position : Nat) :
    (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal := by
  obtain ⟨raised, _, _, _, _, _, frame, -, -, weighed⟩ :=
    processAttestation_eq_recordPaymentWeight (gloas := gloas) computed
  rw [← frame.paymentAt gloas position]
  exact paymentAt_recordPaymentWeight_withdrawal weighed position

/-- From Gloas, an attestation keeps the proposer that each payment names. -/
theorem paymentAt_processAttestation_proposerIndex {gloas : .glamsterdam ≤ fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (position : Nat) :
    (paymentAt after gloas position).proposerIndex =
      (paymentAt state gloas position).proposerIndex := by
  obtain ⟨raised, _, _, _, _, _, frame, -, -, weighed⟩ :=
    processAttestation_eq_recordPaymentWeight (gloas := gloas) computed
  rw [← frame.paymentAt gloas position]
  exact paymentAt_recordPaymentWeight_proposerIndex weighed position

/-- From Gloas, an attestation keeps the builder debt invariant once a block has run its header.

The latest block must be at the slot of the state, and that slot must not be the first.

The preset must have a payment quorum of at least one gwei, as mainnet and minimal do. -/
theorem BuilderDebtCovered.processAttestation (positive : preset.PaymentQuorumPositive)
    {gloas : .glamsterdam ≤ fork} {parentSlot : Slot} {attestation : Attestation preset fork}
    (header : state.latestBlockHeader.slot = state.slot) (started : state.slot ≠ 0)
    (holds : BuilderDebtCovered state gloas)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    BuilderDebtCovered after gloas := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have frame : BuilderFrame state run.raised :=
    builderFrame_setEpochParticipation.trans (builderFrame_increaseBalance run.raisedOk)
  have epochs : getCurrentEpoch run.raised = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [frame.slot]
  refine (holds.of_frame frame).recordPaymentWeight positive
    (by rw [frame.headerSlot, frame.slot]; exact header) (by rw [frame.slot]; exact started)
    (fun current => ?_) (run.weighedOk gloas)
  rw [epochs, ← run.slotEpochOk]
  simpa using current

/-! ## The operations -/

/-- A step of an attester slashing keeps the builder debt invariant. -/
private theorem BuilderDebtCovered.slashIfSlashable {gloas : .glamsterdam ≤ fork}
    {step next : BeaconState preset fork × Bool} {index : ValidatorIndex}
    (holds : BuilderDebtCovered step.1 gloas)
    (computed : slashIfSlashable config step index = .ok next) :
    BuilderDebtCovered next.1 gloas := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny holds fun _ _ slashed => holds.slashValidator slashed

/-- From Gloas, a relation that each step of the operations keeps holds across them. -/
theorem processOperations_of_steps
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- A relation between two states.
    (keeps : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is transitive.
    (trans : ∀ {first second third}, keeps first second → keeps second third →
      keeps first third)
    -- A step that keeps the builder fields and the two slots keeps the relation.
    (frame : ∀ {first second}, BuilderFrame first second → keeps first second)
    -- A successful slashing of a validator keeps the relation.
    (slash : ∀ {first second} {slashedIndex : ValidatorIndex}
      {whistleblowerIndex : Option ValidatorIndex},
      slashValidator config first slashedIndex whistleblowerIndex = .ok second →
        keeps first second)
    -- Weighing a payment keeps the relation, for a vote that meets two conditions.
    (weigh : ∀ {first second} {data : AttestationData} {current : Bool}
      {before updated : EpochParticipation preset fork} {attesters : List ValidatorIndex},
      -- The vote is for a slot before that of the state.
      data.slot < first.slot →
      -- A vote of the current epoch is for a slot of that epoch.
      (current = true → computeEpochAtSlot preset data.slot = getCurrentEpoch first) →
      recordPaymentWeight first gloas data current before updated attesters = .ok second →
        keeps first second)
    -- The operations of the body take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The relation holds from `state` to `after`.
    keeps state after := by
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [opsRun.result_eq_changed]
  have proposers := foldlM_ok_invariant (fun s => keeps state s)
    (fun _ _ _ kept ok => by
      have slashed := slashValidator_of_processProposerSlashing ok
      exact trans kept (slash slashed)) (frame (BuilderFrame.refl state))
      opsRun.proposerSlashedOk
  have attesters := foldlM_ok_invariant (fun s => keeps state s)
    (fun s _ _ kept ok => by
      have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
      exact trans kept (foldlM_slashIfSlashable_rel keeps (fun _ => frame (BuilderFrame.refl _))
        trans (fun _ _ slashed => slash slashed) folded))
      proposers opsRun.attesterSlashedOk
  have attested := foldlM_ok_invariant (fun s => keeps state s)
    (fun _ _ _ kept ok => by
      obtain ⟨_, _, _, _, _, _, framed, older, epoch, recorded⟩ :=
        processAttestation_eq_recordPaymentWeight (gloas := gloas) ok
      exact trans kept (trans (frame framed) (weigh older epoch recorded))) attesters
    opsRun.attestedOk
  have exited := foldlM_ok_invariant (fun s => keeps state s)
    (fun _ _ _ kept ok =>
      trans kept (frame (builderFrame_initiateValidatorExit (processVoluntaryExit_initiates ok))))
    attested opsRun.exitedOk
  exact foldlM_ok_invariant (fun s => keeps state s)
    (fun _ _ _ kept ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      have set := run.nextOk
      exact trans kept (frame (builderFrame_setValidator set))) exited opsRun.changedOk

/-- From Gloas, the operations of a block keep the builder debt invariant.

The latest block must be at the slot of the state, and that slot must not be the first.

The preset must have a payment quorum of at least one gwei, as mainnet and minimal do. -/
theorem BuilderDebtCovered.processOperations (positive : preset.PaymentQuorumPositive)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (header : state.latestBlockHeader.slot = state.slot) (started : state.slot ≠ 0)
    (holds : BuilderDebtCovered state gloas)
    (computed : processOperations config checks state body parentSlot = .ok after) :
    BuilderDebtCovered after gloas := by
  -- The operations of a block run after its header and its bid.
  --
  -- The latest block is then the block itself, at the slot of the state.
  --
  -- So the payment of the parent, in the sense of the invariant, is the payment of the block's bid.
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [opsRun.result_eq_changed]
  -- A slashing of a proposer cancels the payments of its blocks.
  --
  -- The value of a cancelled payment of the block moves from the debt to the late-path reserve.
  --
  -- Any other cancelled payment only lowers the debt.
  have proposers := foldlM_ok_invariant (fun s => BuilderDebtCovered s gloas)
    (fun _ _ _ kept ok => by
      have slashed := slashValidator_of_processProposerSlashing ok
      exact kept.slashValidator slashed) holds opsRun.proposerSlashedOk
  have attesters := foldlM_ok_invariant (fun s => BuilderDebtCovered s gloas)
    (fun s _ _ kept ok => by
      have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
      exact foldlM_ok_invariant (fun step => BuilderDebtCovered step.1 gloas)
        (fun _ _ _ before ok => before.slashIfSlashable ok)
        (show BuilderDebtCovered (s, false).1 gloas from kept) folded) proposers
      opsRun.attesterSlashedOk
  -- The slashings keep the slot and the latest block header, which the attestations read.
  have slashed :=
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processProposerSlashing ok)
      opsRun.proposerSlashedOk).trans <|
    PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processAttesterSlashing ok)
      opsRun.attesterSlashedOk
  have attested := foldlM_ok_invariant
    (fun s => BuilderDebtCovered s gloas ∧ PayloadInputs state s)
    (fun _ _ _ ⟨kept, inputs⟩ ok =>
      ⟨kept.processAttestation positive
          (by rw [inputs.latestBlockHeader, inputs.slot]; exact header)
          (by rw [inputs.slot]; exact started) ok,
        inputs.trans (payloadInputs_processAttestation ok)⟩)
    ⟨attesters, slashed⟩ opsRun.attestedOk
  -- The other operations keep the builders, their payments, their withdrawals and the latest bid.
  have exited := foldlM_ok_invariant (fun s => BuilderDebtCovered s gloas)
    (fun _ _ _ kept ok =>
      kept.of_frame (builderFrame_initiateValidatorExit (processVoluntaryExit_initiates ok)))
    attested.1 opsRun.exitedOk
  exact foldlM_ok_invariant (fun s => BuilderDebtCovered s gloas)
    (fun _ _ _ kept ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      have set := run.nextOk
      exact kept.of_frame (builderFrame_setValidator set)) exited opsRun.changedOk

/-- From Gloas, the operations of a block keep the builders. -/
theorem processOperations_builders (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    after.builders = state.builders :=
  processOperations_of_steps (gloas := gloas) (fun first second => second.builders = first.builders)
    (fun one two => two.trans one) (fun frame => frame.builders)
    (fun slashed => builders_slashValidator (gloas := gloas) slashed)
    (fun _ _ weighed => by rw [recordPaymentWeight_eq weighed]) computed

/-! ## Emptied payments -/

/-- From Gloas, slashing a validator may only empty pending payments. -/
private theorem PaymentCancel.slashValidator {gloas : .glamsterdam ≤ fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    PaymentCancel state after gloas := by
  obtain ⟨last, proposer, frame, rfl⟩ :=
    slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  refine (PaymentCancel.of_frame frame).trans ⟨rfl, rfl, rfl, rfl, fun position => ?_⟩
  rw [paymentAt_cancelProposerPayments]
  split
  · exact Or.inr (by simp [BuilderPendingPayment.empty])
  · exact Or.inl rfl

/-- From Gloas, the operations of a block may only empty pending payments.

A slashing empties the payments of the blocks of the slashed proposer.

An attestation adds weight to a payment, and keeps its withdrawal. -/
theorem PaymentCancel.processOperations {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    PaymentCancel state after gloas :=
  processOperations_of_steps (gloas := gloas) (fun first second => PaymentCancel first second gloas)
    PaymentCancel.trans PaymentCancel.of_frame
    PaymentCancel.slashValidator
    (fun _ _ weighed => by
      have fields := recordPaymentWeight_eq weighed
      exact ⟨congrArg (·.slot) fields, congrArg (·.latestBlockHeader.slot) fields,
        congrArg (·.latestExecutionPayloadBid gloas) fields,
        congrArg (·.builderPendingWithdrawals gloas) fields, fun position =>
          Or.inl (paymentAt_recordPaymentWeight_withdrawal weighed position)⟩) computed

end EthLib.Consensus
