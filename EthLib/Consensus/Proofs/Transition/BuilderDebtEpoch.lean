module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Proofs.Transition.BuilderDebt
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the epoch step of the builder payments keeps the builder debt invariant

[EIP-7732] adds the builder payments and their epoch step.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

private theorem owedBy_shiftPayments {index : BuilderIndex}
    (payments : BuilderPendingPayments preset) :
    owedBy index ((shiftPayments payments).elements.toList.map (·.withdrawal)) =
      owedBy index ((payments.elements.toList.drop preset.SLOTS_PER_EPOCH.toNat).map
        (·.withdrawal)) := by
  rw [shiftPayments_elements_toList, List.map_append, owedBy_append]
  simp [owedBy, BuilderPendingPayment.empty]

private theorem saturatingSub_succ {epoch : UInt64} (noWrap : epoch + 1 ≠ 0) :
    Uint64.saturatingSub (epoch + 1) 1 = epoch := by
  unfold Uint64.saturatingSub
  have := epoch.toNat_lt
  split <;> rename_i order <;> revert order noWrap <;>
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
      UInt64.toNat_sub, UInt64.toNat_one, UInt64.toNat_zero] <;> omega

private theorem saturatingSub_ne_succ {epoch : UInt64} (noWrap : epoch + 1 ≠ 0) :
    Uint64.saturatingSub epoch 1 ≠ epoch → Uint64.saturatingSub epoch 1 ≠ epoch + 1 := by
  unfold Uint64.saturatingSub
  have := epoch.toNat_lt
  split <;> rename_i order <;> revert order noWrap <;>
    simp only [ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
      UInt64.toNat_sub, UInt64.toNat_one, UInt64.toNat_zero] <;> omega

private theorem ne_add_one (epoch : UInt64) : epoch ≠ epoch + 1 := by
  intro same
  have value := congrArg UInt64.toNat same
  simp only [UInt64.toNat_add, UInt64.toNat_one] at value
  omega

private theorem processBuilderPendingPayments_of_noWrap (positive : preset.PaymentQuorumPositive)
    {gloas : .glamsterdam ≤ fork} (holds : BuilderDebtCovered state gloas)
    (computed : processBuilderPendingPayments state gloas = .ok after) {next : Slot}
    (boundary : computeEpochAtSlot preset next = getCurrentEpoch state + 1)
    (noWrap : getCurrentEpoch state + 1 ≠ 0) :
    BuilderDebtCovered { after with slot := next } gloas := by
  obtain ⟨one, small⟩ := positive.slotsPerEpoch_bounds
  -- The step pays the payments of the previous epoch that reach the quorum, and drops the others.
  --
  -- The payments of the current epoch then move to the first half of the window.
  obtain ⟨quorum, found, queue, shifted⟩ := processBuilderPendingPayments_spec computed
  have least := getBuilderPaymentQuorumThreshold_pos positive found
  have same := processBuilderPendingPayments_eq computed
  have movedBuilders : ({ after with slot := next }).builders = state.builders := by
    rw [same]
  have movedBid : ({ after with slot := next }).latestExecutionPayloadBid =
      state.latestExecutionPayloadBid := by
    rw [same]
  have movedHeader : ({ after with slot := next }).latestBlockHeader.slot =
      state.latestBlockHeader.slot := by
    rw [same]
  have movedSlot : ({ after with slot := next }).slot = next := rfl
  have movedPayments : ({ after with slot := next }).builderPendingPayments gloas =
      shiftPayments (state.builderPendingPayments gloas) := shifted
  have movedQueue : (({ after with slot := next }).builderPendingWithdrawals gloas).data.toList =
      (state.builderPendingWithdrawals gloas).data.toList ++
        releasedPayments (state.builderPendingPayments gloas).elements.toList
          preset.SLOTS_PER_EPOCH.toNat quorum := queue
  generalize { after with slot := next } = moved at *
  have early := fun j => paymentAt_shiftPayments_early (position := j) movedPayments
  have beyond := fun j => paymentAt_shiftPayments_late (position := j) movedPayments
  have shiftedEmpty : ∀ j, (j < preset.SLOTS_PER_EPOCH.toNat →
      paymentAt state gloas (j + preset.SLOTS_PER_EPOCH.toNat) = .empty) →
      paymentAt moved gloas j = .empty := by
    intro j empty
    by_cases low : j < preset.SLOTS_PER_EPOCH.toNat
    · rw [early j low]
      exact empty low
    · exact beyond j (by omega)
  have balance : ∀ index, builderBalance moved gloas index = builderBalance state gloas index :=
    fun _ => by simp only [builderBalance, movedBuilders]
  have lateEq : latePaymentOpen moved gloas = latePaymentOpen state gloas →
      ∀ index, lateBidValue moved gloas index = lateBidValue state gloas index :=
    fun opened _ => by simp only [lateBidValue, opened, movedBid]
  have totalAfter : ∀ index, pendingBuilderTotal moved gloas index =
      owedBy index (state.builderPendingWithdrawals gloas).data.toList +
        owedBy index (releasedPayments (state.builderPendingPayments gloas).elements.toList
          preset.SLOTS_PER_EPOCH.toNat quorum) +
        owedBy index (((state.builderPendingPayments gloas).elements.toList.drop
          preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) := by
    intro index
    unfold pendingBuilderTotal
    rw [movedQueue, movedPayments, owedBy_append, owedBy_shiftPayments]
  have totalBefore : ∀ index, pendingBuilderTotal state gloas index =
      owedBy index (state.builderPendingWithdrawals gloas).data.toList +
        owedBy index (((state.builderPendingPayments gloas).elements.toList.take
          preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) +
        owedBy index (((state.builderPendingPayments gloas).elements.toList.drop
          preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) := by
    intro index
    unfold pendingBuilderTotal
    have split := congrArg (fun list => owedBy index (list.map (·.withdrawal)))
      (List.take_append_drop preset.SLOTS_PER_EPOCH.toNat
        (state.builderPendingPayments gloas).elements.toList)
    simp only [List.map_append, owedBy_append] at split
    omega
  -- A paid payment moves from the pending payments to the queued withdrawals, so no debt changes.
  --
  -- A dropped payment lowers the debt of its builder.
  have releasedLe : ∀ index, owedBy index (releasedPayments
      (state.builderPendingPayments gloas).elements.toList preset.SLOTS_PER_EPOCH.toNat quorum) ≤
      owedBy index (((state.builderPendingPayments gloas).elements.toList.take
        preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) :=
    fun _ => owedBy_filter_le _
  suffices step : (∀ index, pendingBuilderTotal moved gloas index +
      lateBidValue moved gloas index ≤
        pendingBuilderTotal state gloas index + lateBidValue state gloas index) ∧
      ParentPaymentFresh moved gloas ∧ LaterPaymentsEmpty moved gloas by
    refine ⟨fun index => ?_, fun index builder found exited => ?_, step.2.1, step.2.2⟩
    · rw [balance]
      exact Nat.le_trans (step.1 index) (holds.covered index)
    · have := holds.exitedClear index builder (by rwa [movedBuilders] at found) exited
      have := step.1 index
      omega
  suffices step : (∀ index, owedBy index (releasedPayments
      (state.builderPendingPayments gloas).elements.toList preset.SLOTS_PER_EPOCH.toNat quorum) +
        lateBidValue moved gloas index ≤
      owedBy index (((state.builderPendingPayments gloas).elements.toList.take
        preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) + lateBidValue state gloas index) ∧
      ParentPaymentFresh moved gloas ∧ LaterPaymentsEmpty moved gloas by
    refine ⟨fun index => ?_, step.2⟩
    rw [totalAfter, totalBefore]
    have := step.1 index
    omega
  have positionBefore : parentPaymentPosition state =
      if computeEpochAtSlot preset state.latestBlockHeader.slot = getCurrentEpoch state then
        some (preset.SLOTS_PER_EPOCH + state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH)
      else if computeEpochAtSlot preset state.latestBlockHeader.slot =
          Uint64.saturatingSub (getCurrentEpoch state) 1 then
        some (state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH)
      else none := rfl
  -- The next slot is in the next epoch, so the parent payment moves with the window.
  have positionAfter : parentPaymentPosition moved =
      if computeEpochAtSlot preset state.latestBlockHeader.slot = getCurrentEpoch state + 1 then
        some (preset.SLOTS_PER_EPOCH + state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH)
      else if computeEpochAtSlot preset state.latestBlockHeader.slot = getCurrentEpoch state then
        some (state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH)
      else none := by
    have current : getCurrentEpoch moved = getCurrentEpoch state + 1 := by
      unfold getCurrentEpoch
      rw [movedSlot]
      exact boundary
    unfold parentPaymentPosition slotPaymentPosition getPreviousEpoch
    rw [current, saturatingSub_succ noWrap, movedHeader]
  have offset : (state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH).toNat <
      preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by omega)
  have shiftedPosition : (preset.SLOTS_PER_EPOCH +
      state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH).toNat =
      preset.SLOTS_PER_EPOCH.toNat +
        (state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  generalize state.latestBlockHeader.slot % preset.SLOTS_PER_EPOCH = k
    at positionBefore positionAfter offset shiftedPosition
  generalize computeEpochAtSlot preset state.latestBlockHeader.slot = parent
    at positionBefore positionAfter
  generalize getCurrentEpoch state = epoch at positionBefore positionAfter noWrap
  by_cases current : parent = epoch
  · -- The parent payment moves from the second half to the first.
    --
    -- So a parent of the current epoch keeps its payment, now in the first half.
    have ahead : parent ≠ epoch + 1 := current ▸ ne_add_one epoch
    rw [ite_eq_left current] at positionBefore
    rw [ite_eq_right ahead, ite_eq_left current] at positionAfter
    have same : paymentAt moved gloas k.toNat =
        paymentAt state gloas (preset.SLOTS_PER_EPOCH + k).toNat := by
      rw [early _ offset, shiftedPosition, Nat.add_comm]
    have opened : latePaymentOpen moved gloas = latePaymentOpen state gloas := by
      simp only [latePaymentOpen, positionBefore, positionAfter, same]
    refine ⟨fun index => ?_, fun position found => ?_, fun j later => ?_⟩
    · rw [lateEq opened]
      have := releasedLe index
      omega
    · rw [positionAfter] at found
      cases found
      simp only [same, latestBidWithdrawal, movedBid]
      exact holds.parentFresh _ positionBefore
    · have after := later k positionAfter
      exact shiftedEmpty j fun _ => holds.laterEmpty _ fun parent found => by
        rw [positionBefore] at found
        cases found
        omega
  by_cases previous : parent = Uint64.saturatingSub epoch 1
  · -- A parent of the previous epoch leaves the window.
    --
    -- With a positive quorum its payment, which has no weight, is dropped and not paid.
    --
    -- Its value then moves from the debt of its builder to the value that the late path may queue.
    have ahead : parent ≠ epoch + 1 :=
      previous ▸ saturatingSub_ne_succ noWrap (previous ▸ current)
    rw [ite_eq_right current, ite_eq_left previous] at positionBefore
    rw [ite_eq_right ahead, ite_eq_right current] at positionAfter
    have opened : latePaymentOpen moved gloas = true := by
      simp only [latePaymentOpen, positionAfter]
    obtain ⟨weightless, amountOrBid⟩ := holds.parentFresh _ positionBefore
    refine ⟨fun index => ?_, fun position found => by simp [positionAfter] at found,
      fun j _ => shiftedEmpty j fun _ => holds.laterEmpty _ fun parent found => ?_⟩
    · have entry : ((state.builderPendingPayments gloas).elements.toList.take
          preset.SLOTS_PER_EPOCH.toNat)[k.toNat]'(by simp; omega) =
          paymentAt state gloas k.toNat := by
        rw [paymentAt_of_lt (by omega)]
        simp
        rfl
      have dropped : owedBy index (releasedPayments
          (state.builderPendingPayments gloas).elements.toList preset.SLOTS_PER_EPOCH.toNat
            quorum) + owedBy index [(((state.builderPendingPayments gloas).elements.toList.take
              preset.SLOTS_PER_EPOCH.toNat)[k.toNat]'(by simp; omega)).withdrawal] ≤
          owedBy index (((state.builderPendingPayments gloas).elements.toList.take
            preset.SLOTS_PER_EPOCH.toNat).map (·.withdrawal)) :=
        owedBy_filter_add_le (by simp; omega) (by
          simp only [entry, weightless]
          simp only [decide_eq_false_iff_not]
          intro reached
          exact absurd (UInt64.lt_of_lt_of_le least reached) (by decide))
      rw [entry] at dropped
      rcases amountOrBid with zero | paid
      · have openedBefore : latePaymentOpen state gloas = true := by
          simp [latePaymentOpen, positionBefore, zero]
        rw [lateEq (opened.trans openedBefore.symm)]
        omega
      · rw [paid] at dropped
        simp only [lateBidValue, opened, movedBid, and_true]
        have single : owedBy index [latestBidWithdrawal state gloas] =
            if (state.latestExecutionPayloadBid gloas).builderIndex = index then
              (state.latestExecutionPayloadBid gloas).value.toNat else 0 := by
          simp [owedBy, latestBidWithdrawal, bidPayment]
        rw [single] at dropped
        split <;> split at dropped <;> omega
    · rw [positionBefore] at found
      cases found
      omega
  · -- The parent payment is outside the window, or enters its second half empty.
    rw [ite_eq_right current, ite_eq_right previous] at positionBefore
    have openedBefore : latePaymentOpen state gloas = true := by
      simp only [latePaymentOpen, positionBefore]
    by_cases ahead : parent = epoch + 1
    · rw [ite_eq_left ahead] at positionAfter
      have empty : paymentAt moved gloas (preset.SLOTS_PER_EPOCH + k).toNat = .empty :=
        beyond _ (by omega)
      have opened : latePaymentOpen moved gloas = latePaymentOpen state gloas := by
        rw [openedBefore]
        simp only [latePaymentOpen, positionAfter, empty]
        rfl
      refine ⟨fun index => ?_, fun position found => ?_, fun j later => ?_⟩
      · rw [lateEq opened]
        have := releasedLe index
        omega
      · rw [positionAfter] at found
        cases found
        rw [empty]
        exact ⟨rfl, Or.inl rfl⟩
      · have after := later _ positionAfter
        exact beyond j (by omega)
    · rw [ite_eq_right ahead, ite_eq_right current] at positionAfter
      have opened : latePaymentOpen moved gloas = latePaymentOpen state gloas := by
        rw [openedBefore]
        simp only [latePaymentOpen, positionAfter]
      refine ⟨fun index => ?_, fun position found => by simp [positionAfter] at found,
        fun j _ => shiftedEmpty j fun _ => holds.laterEmpty _ fun parent found => by
          simp [positionBefore] at found⟩
      rw [lateEq opened]
      have := releasedLe index
      omega

/-- With a positive quorum, the step of the builder payments keeps the debt invariant.

It holds for the state after the step, moved to the next slot.

The next slot follows the slot of the state, and it is the first slot of an epoch. -/
theorem BuilderDebtCovered.processBuilderPendingPayments (positive : preset.PaymentQuorumPositive)
    {gloas : .glamsterdam ≤ fork} (holds : BuilderDebtCovered state gloas)
    (computed : processBuilderPendingPayments state gloas = .ok after) {next : Slot}
    (advance : next.toNat = state.slot.toNat + 1) (first : next % preset.SLOTS_PER_EPOCH = 0) :
    BuilderDebtCovered { after with slot := next } gloas := by
  have epochs := nextSlot_epoch_of_boundary advance first
  have small := next.toNat_lt
  have least : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 ≤ next.toNat := by
    rw [← epochs]
    exact Nat.div_le_self _ _
  have successor : (getCurrentEpoch state + 1).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
    rw [UInt64.toNat_add, getCurrentEpoch_toNat, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  refine processBuilderPendingPayments_of_noWrap positive holds computed ?_ ?_
  · apply UInt64.toNat_inj.mp
    rw [successor, computeEpochAtSlot, UInt64.toNat_div, epochs]
  · intro wraps
    have := congrArg UInt64.toNat wraps
    rw [successor] at this
    simp at this


/-! ## Debt freed and bids newly covered by epoch settlement -/

/-- Total pending payments for `index` in `payments` that fall below `quorum`. -/
def missedPaymentsOwed (payments : List BuilderPendingPayment) (quorum : Gwei)
    (index : BuilderIndex) : Nat :=
  owedBy index ((payments.filter (fun p => p.weight < quorum)).map (·.withdrawal))

private theorem owedBy_filter_split (payments : List BuilderPendingPayment) (quorum : Gwei)
    (index : BuilderIndex) :
    owedBy index ((payments.filter (fun p => quorum ≤ p.weight)).map (·.withdrawal)) +
      missedPaymentsOwed payments quorum index = owedBy index (payments.map (·.withdrawal)) := by
  unfold missedPaymentsOwed
  induction payments with
  | nil => simp [owedBy]
  | cons p payments ih =>
    by_cases paid : quorum ≤ p.weight
    · have kept : ¬ p.weight < quorum := Nat.not_lt.mpr paid
      simp only [List.filter_cons, decide_eq_true_eq, paid, kept, ↓reduceIte, List.map_cons,
        owedBy, List.sum_cons] at ih ⊢
      omega
    · have dropped : p.weight < quorum := Nat.lt_of_not_ge paid
      simp only [List.filter_cons, decide_eq_true_eq, paid, dropped, ↓reduceIte, List.map_cons,
        owedBy, List.sum_cons] at ih ⊢
      omega

private def bidCoverageDecision (minimum debt balance bid : Nat) : Except AccessorError Bool :=
  if 2 ^ 64 ≤ debt then .error (.balanceOverflow debt)
  else if 2 ^ 64 ≤ minimum + debt then .error (.arith .overflow)
  else .ok (Nat.ble (minimum + debt + bid) balance)

private theorem canBuilderCoverBid_eq_decision {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {builder : Builder}
    (found : getBuilder state gloas index = .ok builder) (bid : Gwei) :
    canBuilderCoverBid state gloas index bid =
      bidCoverageDecision preset.MIN_DEPOSIT_AMOUNT.toNat (pendingBuilderTotal state gloas index)
        builder.balance.toNat bid.toNat := by
  let debt := pendingBuilderTotal state gloas index
  cases amount : Uint64.ofNat? debt with
  | none =>
    have failure : getPendingBalanceToWithdrawForBuilder state gloas index =
        .error (.balanceOverflow debt) := by
      unfold getPendingBalanceToWithdrawForBuilder
      dsimp only [debt] at amount ⊢
      rw [amount]
      rfl
    have over := Uint64.ofNat?_eq_none_iff.mp amount
    change _ = bidCoverageDecision _ debt _ _
    rw [bidCoverageDecision, ite_eq_left over]
    simp only [canBuilderCoverBid, found, failure, bind, Except.bind]
  | some amount64 =>
    have size := Uint64.ofNat?_eq_some_iff.mp amount
    have fits : debt < 2 ^ 64 := size.symm ▸ amount64.toNat_lt
    have read : getPendingBalanceToWithdrawForBuilder state gloas index = .ok amount64 :=
      getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨fits, size.symm⟩
    change _ = bidCoverageDecision _ debt _ _
    rw [bidCoverageDecision, ite_eq_right (by omega), size]
    simp only [canBuilderCoverBid, found, read, bind, Except.bind]
    by_cases ok : preset.MIN_DEPOSIT_AMOUNT.toNat + amount64.toNat < 2 ^ 64
    · rw [liftArith, Uint64.addChecked_of_lt ok, ite_eq_right (by omega)]
      simp only [Except.mapError, pure, Except.pure]
      have plus : (preset.MIN_DEPOSIT_AMOUNT + amount64).toNat =
          preset.MIN_DEPOSIT_AMOUNT.toNat + amount64.toNat :=
        (Uint64.addChecked_ok_iff.mp (Uint64.addChecked_of_lt ok)).2
      by_cases low : builder.balance < preset.MIN_DEPOSIT_AMOUNT + amount64
      · have below := UInt64.lt_iff_toNat_lt.mp low
        rw [ite_eq_left low]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.ble_eq, Bool.false_eq_true, false_iff]
        omega
      · rw [ite_eq_right low]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Nat.ble_eq]
        have enough := UInt64.not_lt.mp low
        have room := UInt64.le_iff_toNat_le.mp enough
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ enough, plus]
        omega
    · simp only [liftArith, Uint64.addChecked, ok, ↓reduceIte, Except.mapError,
        ite_eq_left (Nat.le_of_not_gt ok)]

private theorem canBuilderCoverBid_ok_true_iff {gloas : .glamsterdam ≤ fork}
    {index : BuilderIndex} {builder : Builder}
    (found : getBuilder state gloas index = .ok builder) (bid : Gwei) :
    canBuilderCoverBid state gloas index bid = .ok true ↔
      preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index + bid.toNat ≤
        builder.balance.toNat := by
  have bound := builder.balance.toNat_lt
  rw [canBuilderCoverBid_eq_decision found, bidCoverageDecision]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · split
    · simp only [reduceCtorEq, false_iff]
      omega
    · simp

private theorem getBuilder_of_processBuilderPendingPayments {gloas : .glamsterdam ≤ fork}
    (settled : processBuilderPendingPayments state gloas = .ok after) (index : BuilderIndex) :
    getBuilder after gloas index = getBuilder state gloas index := by
  rw [processBuilderPendingPayments_eq settled]
  rfl

private theorem bidCoverageDecision_isOk_of_le {minimum old new balance bid : Nat}
    (freed : new ≤ old) (ok : (bidCoverageDecision minimum old balance bid).isOk) :
    (bidCoverageDecision minimum new balance bid).isOk := by
  by_cases fit : minimum + old < 2 ^ 64
  · rw [bidCoverageDecision, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [bidCoverageDecision] at ok
    by_cases over : 2 ^ 64 ≤ old
    · rw [ite_eq_left over] at ok
      contradiction
    · rw [ite_eq_right over, ite_eq_left (Nat.le_of_not_gt fit)] at ok
      contradiction

/-- Epoch settlement lowers each builder's pending total by its missed first-epoch payments. -/
theorem processBuilderPendingPayments_pendingBuilderTotal {gloas : .glamsterdam ≤ fork}
    -- The builder payment step advances `state` to `after`.
    (settled : processBuilderPendingPayments state gloas = .ok after) :
    -- The threshold is the quorum computed before settlement.
    ∃ quorum, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- Each builder's debt drops by exactly its missed payments in the first epoch.
      ∀ index, pendingBuilderTotal after gloas index +
        missedPaymentsOwed ((state.builderPendingPayments gloas).elements.toList.take
          preset.SLOTS_PER_EPOCH.toNat) quorum index = pendingBuilderTotal state gloas index := by
  obtain ⟨quorum, read, releases, shift⟩ := processBuilderPendingPayments_spec settled
  refine ⟨quorum, read, fun index => ?_⟩
  let payments := (state.builderPendingPayments gloas).elements.toList
  let n := preset.SLOTS_PER_EPOCH.toNat
  have split := owedBy_filter_split (payments.take n) quorum index
  have whole := congrArg (fun ps : List BuilderPendingPayment =>
    owedBy index (ps.map (·.withdrawal))) (List.take_append_drop n payments)
  rw [List.map_append, owedBy_append] at whole
  rw [pendingBuilderTotal, pendingBuilderTotal, releases, owedBy_append, shift,
    owedBy_shiftPayments, releasedPayments]
  dsimp only [payments, n] at split whole
  omega

/-- Epoch settlement preserves error-free bid coverage checks for every builder and bid. -/
theorem canBuilderCoverBid_isOk_of_processBuilderPendingPayments {gloas : .glamsterdam ≤ fork}
    -- The builder payment step advances `state` to `after`.
    (settled : processBuilderPendingPayments state gloas = .ok after)
    (index : BuilderIndex) (bid : Gwei)
    -- The bid coverage check succeeded before settlement.
    (ok : (canBuilderCoverBid state gloas index bid).isOk) :
    -- The bid coverage check still succeeds after settlement.
    (canBuilderCoverBid after gloas index bid).isOk := by
  obtain ⟨_, _, debt⟩ := processBuilderPendingPayments_pendingBuilderTotal settled
  have exactDebt := debt index
  have lookup := getBuilder_of_processBuilderPendingPayments settled index
  cases found : getBuilder state gloas index with
  | error e =>
    have before : canBuilderCoverBid state gloas index bid = .error e := by
      simp only [canBuilderCoverBid, found, bind, Except.bind]
    simp [before, Except.isOk, Except.toBool] at ok
  | ok builder =>
    have afterFound := lookup.trans found
    rw [canBuilderCoverBid_eq_decision found bid] at ok
    rw [canBuilderCoverBid_eq_decision afterFound bid]
    exact bidCoverageDecision_isOk_of_le (by omega) ok

/-- Epoch settlement keeps every covered builder bid covered. -/
theorem canBuilderCoverBid_true_of_processBuilderPendingPayments {gloas : .glamsterdam ≤ fork}
    -- The builder payment step advances `state` to `after`.
    (settled : processBuilderPendingPayments state gloas = .ok after)
    (index : BuilderIndex) (bid : Gwei)
    -- The builder could already cover the bid before settlement.
    (covered : canBuilderCoverBid state gloas index bid = .ok true) :
    -- The builder can still cover the bid after settlement.
    canBuilderCoverBid after gloas index bid = .ok true := by
  obtain ⟨_, _, debt⟩ := processBuilderPendingPayments_pendingBuilderTotal settled
  have exactDebt := debt index
  have lookup := getBuilder_of_processBuilderPendingPayments settled index
  cases found : getBuilder state gloas index with
  | error e =>
    have before : canBuilderCoverBid state gloas index bid = .error e := by
      simp only [canBuilderCoverBid, found, bind, Except.bind]
    simp [before] at covered
  | ok builder =>
    have afterFound := lookup.trans found
    have room := (canBuilderCoverBid_ok_true_iff found bid).mp covered
    apply (canBuilderCoverBid_ok_true_iff afterFound bid).mpr
    omega

/-- A registered builder's bid becomes covered at settlement iff canceled debt covers its shortfall. -/
theorem canBuilderCoverBid_newly_covered_iff_of_processBuilderPendingPayments
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The builder payment step advances `state` to `after`.
    (settled : processBuilderPendingPayments state gloas = .ok after)
    {index : BuilderIndex} {builder : Builder}
    -- The builder is registered before settlement.
    (found : getBuilder state gloas index = .ok builder) :
    -- The threshold is the quorum computed before settlement.
    ∃ quorum, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- A bid becomes newly covered iff its prior shortfall is at most the canceled debt.
      ∀ bid,
        (canBuilderCoverBid after gloas index bid = .ok true ∧
          canBuilderCoverBid state gloas index bid ≠ .ok true) ↔
        let required :=
          preset.MIN_DEPOSIT_AMOUNT.toNat + pendingBuilderTotal state gloas index + bid.toNat
        let canceled := missedPaymentsOwed
          ((state.builderPendingPayments gloas).elements.toList.take
            preset.SLOTS_PER_EPOCH.toNat) quorum index
        builder.balance.toNat < required ∧ required ≤ builder.balance.toNat + canceled := by
  obtain ⟨quorum, read, debt⟩ := processBuilderPendingPayments_pendingBuilderTotal settled
  refine ⟨quorum, read, fun bid => ?_⟩
  have exactDebt := debt index
  have afterFound := (getBuilder_of_processBuilderPendingPayments settled index).trans found
  rw [canBuilderCoverBid_ok_true_iff afterFound bid, ne_eq,
    canBuilderCoverBid_ok_true_iff found bid]
  dsimp only
  omega

end EthLib.Consensus
