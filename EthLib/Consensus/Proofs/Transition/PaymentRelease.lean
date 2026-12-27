module

public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Proofs.Transition.BuilderDebt
public import EthLib.Consensus.Proofs.Transition.ParentPayload
public import EthLib.Consensus.Proofs.Transition.Payload

/-!
# Proofs: the steps that pay the bid of a block

From Gloas the builder of a block pays its proposer through a pending payment.

Three paths queue the withdrawal of a payment.

* The payment of the parent settles it, when a child builds on the full parent.
* The payment of the parent queues the value of the parent bid, when that payment left the window.
* The epoch step pays each payment of the previous epoch that reaches the quorum.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- Whether the window holds the payment of the block at a slot, with a positive amount.

A bid is named by the slot of its block, since the slots of the blocks of a chain increase. -/
def PaymentInWindow (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (slot : Slot) : Prop :=
  ∃ position, slotPaymentPosition state slot = some position ∧
    0 < (paymentAt state gloas position.toNat).withdrawal.amount

/-- Whether the payment of the bid of the block at a slot may still be paid.

It is open while the window holds that payment with a positive amount.

It is also open when the block is the latest one and the latest bid is its bid.

The late path must then be open, and the bid must have a value. -/
def PaymentOpen (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) (slot : Slot) :
    Prop :=
  PaymentInWindow state gloas slot ∨
    (slot = state.latestBlockHeader.slot ∧ (state.latestExecutionPayloadBid gloas).slot = slot ∧
      latePaymentOpen state gloas = true ∧ 0 < (state.latestExecutionPayloadBid gloas).value)

/-- A latest bid with a value is at the slot of the latest block.

Only a bid with a value opens a payment, so the slot of a bid without one does not matter. -/
def ValuedBidAtLatestBlock (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop :=
  0 < (state.latestExecutionPayloadBid gloas).value →
    (state.latestExecutionPayloadBid gloas).slot = state.latestBlockHeader.slot

/-- A step that keeps the latest bid and the slot of the latest block keeps a valued bid there. -/
theorem ValuedBidAtLatestBlock.of_fields {gloas : .glamsterdam ≤ fork}
    (holds : ValuedBidAtLatestBlock state gloas)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (bid : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid) :
    ValuedBidAtLatestBlock after gloas := by
  unfold ValuedBidAtLatestBlock at *
  rw [header, bid]
  exact holds

/-- The withdrawal that pays the bid of the block at a slot.

It is the payment in the window, if the window holds it with a positive amount.

Otherwise it is the withdrawal of the latest bid, which the late path queues.

It is read only for an open payment. -/
def openWithdrawal (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (slot : Slot) : BuilderPendingWithdrawal :=
  match slotPaymentPosition state slot with
  | some position =>
    let payment := paymentAt state gloas position.toNat
    if 0 < payment.withdrawal.amount then payment.withdrawal else latestBidWithdrawal state gloas
  | none => latestBidWithdrawal state gloas

/-- A step that queues the withdrawals of a list of open payments, with no slot twice.

Each step lemma of this module has this shape. -/
structure PaymentRelease (state after : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (released : List Slot) : Prop where
  nodup : released.Nodup
  -- The withdrawals follow the queue before the step, in the order of the list.
  queue : (after.builderPendingWithdrawals gloas).data.toList =
    (state.builderPendingWithdrawals gloas).data.toList ++
      released.map (openWithdrawal state gloas)
  opened : ∀ slot ∈ released, PaymentOpen state gloas slot
  -- Each slot of the list is before the slot of the state.
  past : ∀ slot ∈ released, slot < state.slot
  -- A payment open after the step was open before it, or is at the slot of the state or later.
  --
  -- So a payment closed before the step opens only at the slot of the state or later.
  --
  -- So a payment of an earlier slot that is closed before the step stays closed after it.
  noReopen : ∀ slot, PaymentOpen after gloas slot →
    PaymentOpen state gloas slot ∨ state.slot ≤ slot
  -- A payment open before and after the step is paid by the same withdrawal.
  stable : ∀ slot, PaymentOpen after gloas slot → PaymentOpen state gloas slot →
    openWithdrawal after gloas slot = openWithdrawal state gloas slot
  -- The slot of the state does not go back.
  forward : state.slot ≤ after.slot

/-- Two releases between the same two states queue the same withdrawals. -/
theorem PaymentRelease.map_eq {gloas : .glamsterdam ≤ fork} {released other : List Slot}
    (one : PaymentRelease state after gloas released)
    (two : PaymentRelease state after gloas other) :
    released.map (openWithdrawal state gloas) = other.map (openWithdrawal state gloas) :=
  List.append_cancel_left (one.queue.symm.trans two.queue)

/-- The withdrawal that pays an open payment has a positive amount. -/
theorem openWithdrawal_amount_pos {gloas : .glamsterdam ≤ fork} {slot : Slot}
    (opened : PaymentOpen state gloas slot) :
    0 < (openWithdrawal state gloas slot).amount := by
  unfold openWithdrawal
  rcases opened with ⟨position, located, valued⟩ | ⟨-, -, -, valued⟩
  · rw [located]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true valued)]
    exact valued
  -- On the late path, the withdrawal is that of the payment when it has an amount.
  --
  -- Otherwise it is that of the latest bid, whose value is positive.
  · split
    · dsimp only
      split
      · assumption
      · exact valued
    · exact valued

/-- The withdrawal of the latest bid reads only the latest bid. -/
theorem latestBidWithdrawal_congr {gloas : .glamsterdam ≤ fork}
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas) :
    latestBidWithdrawal after gloas = latestBidWithdrawal state gloas := by
  simp only [latestBidWithdrawal, bid]

/-- Whether a payment is open reads only a few fields of the state.

They are the positions, the slot of the latest block, the latest bid and each pending withdrawal.
-/
theorem paymentOpen_congr {gloas : .glamsterdam ≤ fork}
    (positions : ∀ slot, slotPaymentPosition after slot = slotPaymentPosition state slot)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    (read : ∀ position,
      (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal)
    (paid : Slot) : PaymentOpen after gloas paid ↔ PaymentOpen state gloas paid := by
  have parent : parentPaymentPosition after = parentPaymentPosition state := by
    unfold parentPaymentPosition
    rw [header]
    exact positions _
  simp only [PaymentOpen, PaymentInWindow, positions, read, header, bid,
    latePaymentOpen_congr parent read]

/-- The withdrawal that pays a bid reads only the positions, the latest bid and the withdrawals.
-/
theorem openWithdrawal_congr {gloas : .glamsterdam ≤ fork}
    (positions : ∀ slot, slotPaymentPosition after slot = slotPaymentPosition state slot)
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    (read : ∀ position,
      (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal)
    (paid : Slot) : openWithdrawal after gloas paid = openWithdrawal state gloas paid := by
  simp only [openWithdrawal, positions, read, latestBidWithdrawal_congr bid]

/-- A step that keeps what the payments read releases no payment. -/
theorem PaymentRelease.of_fields
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The slot does not go back.
    (forward : state.slot ≤ after.slot)
    -- The position of each slot among the payments stays.
    (positions : ∀ slot, slotPaymentPosition after slot = slotPaymentPosition state slot)
    -- The slot of the latest block header stays.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- The latest bid stays.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- The withdrawal of the payment at each position stays.
    (read : ∀ position,
      (paymentAt after gloas position).withdrawal = (paymentAt state gloas position).withdrawal)
    -- The queue of builder withdrawals stays.
    (withdrawals :
      after.builderPendingWithdrawals gloas = state.builderPendingWithdrawals gloas) :
    -- The step releases no payment and queues no withdrawal.
    PaymentRelease state after gloas [] :=
  ⟨List.nodup_nil, by simp [withdrawals], nofun, nofun,
    fun slot opened => Or.inl ((paymentOpen_congr positions header bid read slot).mp opened),
    fun slot _ _ => openWithdrawal_congr positions bid read slot, forward⟩

/-- A step that keeps the builder fields releases no payment. -/
theorem PaymentRelease.of_frame {gloas : .glamsterdam ≤ fork} (frame : BuilderFrame state after) :
    PaymentRelease state after gloas [] :=
  .of_fields (frame.slot.symm ▸ UInt64.le_refl _) (slotPaymentPosition_congr frame.slot)
    frame.headerSlot
    (congrFun frame.bid gloas)
    (fun position => congrArg _ (frame.paymentAt gloas position))
    (congrFun frame.withdrawals gloas)

/-- A state releases no payment to itself. -/
theorem PaymentRelease.refl (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    PaymentRelease state state gloas [] :=
  .of_frame (.refl state)

/-- Steps that keep the builder fields, before a step and after it, keep what it releases. -/
theorem PaymentRelease.of_frames {gloas : .glamsterdam ≤ fork}
    {first last : BeaconState preset fork}
    {released : List Slot} (before : BuilderFrame first state)
    (release : PaymentRelease state after gloas released) (behind : BuilderFrame after last) :
    PaymentRelease first last gloas released := by
  have opensBefore := paymentOpen_congr (slotPaymentPosition_congr before.slot)
    before.headerSlot (congrFun before.bid gloas)
    (fun position => congrArg _ (before.paymentAt gloas position))
  have opensBehind := paymentOpen_congr (slotPaymentPosition_congr behind.slot)
    behind.headerSlot (congrFun behind.bid gloas)
    (fun position => congrArg _ (behind.paymentAt gloas position))
  have sameBefore := openWithdrawal_congr (slotPaymentPosition_congr before.slot)
    (congrFun before.bid gloas) (fun position => congrArg _ (before.paymentAt gloas position))
  have sameBehind := openWithdrawal_congr (slotPaymentPosition_congr behind.slot)
    (congrFun behind.bid gloas) (fun position => congrArg _ (behind.paymentAt gloas position))
  refine ⟨release.nodup, ?_, fun slot member => (opensBefore slot).mp (release.opened slot member),
    fun slot member => before.slot ▸ release.past slot member, ?_, ?_, ?_⟩
  · rw [congrFun behind.withdrawals gloas, release.queue, congrFun before.withdrawals gloas,
      ← funext sameBefore]
  · intro slot opened
    rw [← opensBefore, ← before.slot]
    exact release.noReopen slot ((opensBehind slot).mp opened)
  · intro slot openedLast openedFirst
    rw [sameBehind, ← sameBefore]
    exact release.stable slot ((opensBehind slot).mp openedLast)
      ((opensBefore slot).mpr openedFirst)
  · rw [← before.slot, behind.slot]
    exact release.forward

/-- A slot at the position of the parent payment is paid by the withdrawal of the latest bid.

The parent payment must have no weight, and pay the latest bid or have no amount. -/
theorem openWithdrawal_eq_latestBidWithdrawal {gloas : .glamsterdam ≤ fork}
    (fresh : ParentPaymentFresh state gloas) {slot : Slot}
    (atParent : slotPaymentPosition state slot = parentPaymentPosition state) :
    openWithdrawal state gloas slot = latestBidWithdrawal state gloas := by
  unfold openWithdrawal
  rw [atParent]
  cases located : parentPaymentPosition state with
  | none => rfl
  | some p =>
    dsimp only
    by_cases amount : 0 < (paymentAt state gloas p.toNat).withdrawal.amount
    · rw [ite_eq_left_of_eq_true _ _ (eq_true amount)]
      rcases (fresh p located).2 with zero | settles
      · rw [zero] at amount
        exact absurd amount (by decide)
      · exact settles
    · rw [ite_eq_right_of_eq_false _ _ (eq_false amount)]

/-- A step that may only empty pending payments releases no payment.

The parent payment must have no weight, and pay the latest bid or have no amount.

That hypothesis is part of the builder debt invariant.

An emptied parent payment may open the late path, which then pays the same withdrawal. -/
theorem PaymentRelease.of_cancel {gloas : .glamsterdam ≤ fork}
    (fresh : ParentPaymentFresh state gloas) (cancel : PaymentCancel state after gloas) :
    PaymentRelease state after gloas [] := by
  have positions := slotPaymentPosition_congr cancel.slot
  have bidW := latestBidWithdrawal_congr cancel.bid
  refine ⟨List.nodup_nil, by simp [cancel.withdrawals], nofun, nofun, ?_, ?_,
    cancel.slot.symm ▸ UInt64.le_refl _⟩
  · intro slot opened
    rcases opened with ⟨p, located, amount⟩ | ⟨isHeader, bidSlot, late, value⟩
    · refine Or.inl (Or.inl ⟨p, (positions slot).symm.trans located, ?_⟩)
      rcases cancel.read p.toNat with same | zero
      · rwa [← same]
      · rw [zero] at amount
        exact absurd amount (by decide)
    · have hdr : slot = state.latestBlockHeader.slot := isHeader.trans cancel.headerSlot
      have bidSlot' : (state.latestExecutionPayloadBid gloas).slot = slot := by
        rw [← cancel.bid]
        exact bidSlot
      have value' : 0 < (state.latestExecutionPayloadBid gloas).value := by
        rw [← cancel.bid]
        exact value
      by_cases lateBefore : latePaymentOpen state gloas = true
      · exact Or.inl (Or.inr ⟨hdr, bidSlot', lateBefore, value'⟩)
      · unfold latePaymentOpen at lateBefore
        cases located : parentPaymentPosition state with
        | none => simp [located] at lateBefore
        | some p =>
          simp only [located, beq_iff_eq] at lateBefore
          refine Or.inl (Or.inl ⟨p, by rw [hdr]; exact located, ?_⟩)
          exact UInt64.pos_iff_ne_zero.mpr lateBefore
  · intro slot openedAfter openedBefore
    unfold openWithdrawal
    rw [positions slot, bidW]
    cases located : slotPaymentPosition state slot with
    | none => rfl
    | some p =>
      dsimp only
      by_cases amount : 0 < (paymentAt after gloas p.toNat).withdrawal.amount
      · rcases cancel.read p.toNat with same | zero
        · have before : 0 < (paymentAt state gloas p.toNat).withdrawal.amount := by
            rwa [← same]
          rw [ite_eq_left_of_eq_true _ _ (eq_true amount),
            ite_eq_left_of_eq_true _ _ (eq_true before), same]
        · rw [zero] at amount
          exact absurd amount (by decide)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false amount)]
        by_cases before : 0 < (paymentAt state gloas p.toNat).withdrawal.amount
        · rw [ite_eq_left_of_eq_true _ _ (eq_true before)]
          have atHeader : slot = state.latestBlockHeader.slot := by
            rcases openedAfter with ⟨q, located', positive⟩ | ⟨isHeader, _⟩
            · rw [positions slot, located] at located'
              cases Option.some.inj located'
              exact absurd positive amount
            · exact isHeader.trans cancel.headerSlot
          have atParent := openWithdrawal_eq_latestBidWithdrawal fresh (slot := slot)
            (by rw [atHeader]; rfl)
          unfold openWithdrawal at atParent
          rw [located] at atParent
          dsimp only at atParent
          rw [ite_eq_left_of_eq_true _ _ (eq_true before)] at atParent
          exact atParent.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false before)]

/-- The late path is open when the window does not hold the parent payment with a positive amount.
-/
theorem latePaymentOpen_of_not_paymentInWindow {gloas : .glamsterdam ≤ fork}
    (window : ¬ PaymentInWindow state gloas state.latestBlockHeader.slot) :
    latePaymentOpen state gloas = true := by
  unfold latePaymentOpen parentPaymentPosition
  cases located : slotPaymentPosition state state.latestBlockHeader.slot with
  | none => rfl
  | some p =>
    simp only [beq_iff_eq]
    exact UInt64.le_zero_iff.mp (UInt64.not_lt.mp fun pos => window ⟨p, located, pos⟩)

/-- With the latest bid at the slot of the latest block and a positive value, that slot is open. -/
theorem paymentOpen_latestBlock {gloas : .glamsterdam ≤ fork}
    (bidSlot : (state.latestExecutionPayloadBid gloas).slot = state.latestBlockHeader.slot)
    (value : 0 < (state.latestExecutionPayloadBid gloas).value) :
    PaymentOpen state gloas state.latestBlockHeader.slot := by
  by_cases window : PaymentInWindow state gloas state.latestBlockHeader.slot
  · exact Or.inl window
  · exact Or.inr ⟨rfl, bidSlot, latePaymentOpen_of_not_paymentInWindow window, value⟩

/-- The payment of the parent queues at most the withdrawal of the parent's slot, if it is open. -/
theorem settleParentPayment_release
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Assume the parent is older than the state's slot, as a later step proves for the payload.
    (older : state.latestBlockHeader.slot < state.slot)
    -- Assume the debt invariant: the parent payment is weightless and pays the latest bid or none.
    (fresh : ParentPaymentFresh state gloas)
    -- Assume a latest bid with a value is at the parent's slot, as a later step proves.
    (bidMatches : ValuedBidAtLatestBlock state gloas)
    -- The step that settles the payment of the parent succeeds with the state `after`.
    (computed : settleParentPayment state gloas = .ok after) :
    -- The step releases the payments of some list `released`, with no slot twice.
    ∃ released : List Slot, PaymentRelease state after gloas released ∧
      -- That list holds at most the slot of the parent.
      released.Sublist [state.latestBlockHeader.slot] ∧
      -- The step queues the payment of the parent when the window holds it with a positive amount.
      (PaymentInWindow state gloas state.latestBlockHeader.slot ∨
          -- It also queues it when the window has no position for the slot of the parent.
          (slotPaymentPosition state state.latestBlockHeader.slot = none ∧
            -- That payment is still open, as the late path allows until the header moves.
            PaymentOpen state gloas state.latestBlockHeader.slot) →
        -- In both cases, the step releases exactly the payment of the parent.
        released = [state.latestBlockHeader.slot]) ∧
      -- After the step, the window does not hold the payment of the parent with a positive amount.
      ¬ PaymentInWindow after gloas state.latestBlockHeader.slot := by
  have same := settleParentPayment_eq computed
  have headerEq : after.latestBlockHeader = state.latestBlockHeader := by rw [same]
  have bidEq : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid := by rw [same]
  have slotEq : after.slot = state.slot := by rw [same]
  have forward : state.slot ≤ after.slot := by rw [slotEq]; exact UInt64.le_refl _
  have positions := slotPaymentPosition_congr slotEq
  unfold settleParentPayment at computed
  split at computed
  · rename_i index parent
    have settled := liftAccessor_ok.mp computed
    obtain ⟨inRange, payments, queue⟩ := settleBuilderPayment_spec settled
    have read := paymentAt_set payments
    rw [← paymentAt_of_lt inRange] at queue
    have atParent : slotPaymentPosition state state.latestBlockHeader.slot = some index := parent
    have closed : ¬ PaymentInWindow after gloas state.latestBlockHeader.slot := by
      rintro ⟨position, found, positive⟩
      rw [positions, atParent] at found
      cases found
      simp only [read, ↓reduceIte] at positive
      exact absurd positive (by decide)
    have bidWithdrawal := latestBidWithdrawal_congr (congrFun bidEq gloas)
    refine ⟨if 0 < (paymentAt state gloas index.toNat).withdrawal.amount then
      [state.latestBlockHeader.slot] else [], ⟨?_, ?_, ?_, ?_, ?_, ?_, forward⟩, ?_, ?_, closed⟩
    · split <;> simp
    · rw [queue]
      split <;> rename_i positive <;> simp [openWithdrawal, atParent, positive]
    · intro slot member
      split at member
      · rename_i positive
        rw [List.mem_singleton] at member
        subst member
        exact Or.inl ⟨index, atParent, positive⟩
      · cases member
    · intro slot member
      split at member
      · rw [List.mem_singleton] at member
        exact member ▸ older
      · cases member
    · rintro slot (⟨position, found, positive⟩ | ⟨atHeader, bidSlot, -, value⟩)
      · rw [positions] at found
        rw [read] at positive
        split at positive
        · exact absurd positive (by decide)
        · exact Or.inl (Or.inl ⟨position, found, positive⟩)
      · rw [headerEq] at atHeader
        rw [bidEq] at value bidSlot
        subst atHeader
        exact Or.inl (paymentOpen_latestBlock bidSlot value)
    · intro slot _ _
      by_cases atIndex : slotPaymentPosition state slot = some index
      · rw [openWithdrawal_eq_latestBidWithdrawal fresh (atIndex.trans parent.symm),
          ← bidWithdrawal]
        simp only [openWithdrawal, positions, atIndex, read, ↓reduceIte,
          BuilderPendingPayment.empty]
        rfl
      · unfold openWithdrawal
        rw [positions, bidWithdrawal]
        cases position : slotPaymentPosition state slot with
        | none => rfl
        | some p =>
          have other : p.toNat ≠ index.toNat := fun same =>
            atIndex (position.trans (congrArg some (UInt64.toNat_inj.mp same)))
          simp only [read, other, ↓reduceIte]
    · split <;> simp
    · rintro (⟨position, found, positive⟩ | ⟨missing, -⟩)
      · rw [atParent] at found
        cases found
        simp [positive]
      · rw [atParent] at missing
        cases missing
  · rename_i parent
    have atParent : slotPaymentPosition state state.latestBlockHeader.slot = none := parent
    dsimp only at computed
    split at computed
    · rename_i valued
      cases computed
      refine ⟨[state.latestBlockHeader.slot], ⟨by simp, ?_, ?_,
        fun _ member => List.mem_singleton.mp member ▸ older, fun _ opened => Or.inl opened,
        fun _ _ _ => rfl, forward⟩, List.Sublist.refl _, fun _ => rfl, ?_⟩
      · simp [openWithdrawal, atParent, latestBidWithdrawal, bidPayment]
      · intro slot member
        rw [List.mem_singleton] at member
        subst member
        exact Or.inr ⟨rfl, bidMatches valued, by simp [latePaymentOpen, parent], valued⟩
      · rintro ⟨position, found, -⟩
        rw [positions, atParent] at found
        cases found
    · rename_i valueless
      cases computed
      refine ⟨[], ⟨List.nodup_nil, by simp, nofun, nofun, fun _ opened => Or.inl opened,
        fun _ _ _ => rfl, forward⟩, List.nil_sublist _, ?_, ?_⟩
      · rintro (⟨position, found, -⟩ | ⟨-, ⟨position, found, -⟩ | ⟨-, -, -, value⟩⟩)
        · rw [atParent] at found
          cases found
        · rw [atParent] at found
          cases found
        · exact absurd value valueless
      · rintro ⟨position, found, -⟩
        rw [atParent] at found
        cases found

/-- The epoch step appends the withdrawals that reach quorum in increasing order of slot. -/
theorem processBuilderPendingPayments_release_ordered
    -- Assume the preset has a payment quorum of at least one gwei, as both presets do.
    (positive : preset.PaymentQuorumPositive)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Assume the parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- Assume a payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- Assume the window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The epoch step of the payments succeeds with the state `after`.
    (computed : processBuilderPendingPayments state gloas = .ok after) {next : Slot}
    -- The state after the step is read at the next slot, one after the slot of the state.
    (advance : next.toNat = state.slot.toNat + 1)
    -- That next slot is the first of an epoch.
    (first : next % preset.SLOTS_PER_EPOCH = 0) :
    -- The quorum that the step computes on the state before it is some `quorum`.
    ∃ quorum, ∃ released : List Slot, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- The slots strictly increase, even when the withdrawals of two payments agree.
      released.Pairwise (· < ·) ∧
      -- Read at the next slot, the step releases the payments of `released`, with no slot twice.
      PaymentRelease state { after with slot := next } gloas released ∧
      -- Each payment it pays is closed after it.
      (∀ slot ∈ released, ¬ PaymentOpen { after with slot := next } gloas slot) ∧
      -- It pays each payment of the previous epoch whose weight is at least the quorum it computes.
      (∀ slot position, slotPaymentPosition state slot = some position →
        position.toNat < preset.SLOTS_PER_EPOCH.toNat →
        quorum ≤ (paymentAt state gloas position.toNat).weight → slot ∈ released) ∧
      -- It pays no other payment.
      (∀ slot ∈ released, ∃ position, slotPaymentPosition state slot = some position ∧
        position.toNat < preset.SLOTS_PER_EPOCH.toNat ∧
        quorum ≤ (paymentAt state gloas position.toNat).weight) := by
  have bounds := positive.slotsPerEpoch_bounds
  have one := bounds.1
  obtain ⟨quorum, found, queue, shifted⟩ := processBuilderPendingPayments_spec computed
  have least := getBuilderPaymentQuorumThreshold_pos positive found
  have same := processBuilderPendingPayments_eq computed
  have movedHeader : ({ after with slot := next }).latestBlockHeader = state.latestBlockHeader := by
    rw [same]
  have movedBid : ({ after with slot := next }).latestExecutionPayloadBid =
      state.latestExecutionPayloadBid := by
    rw [same]
  have movedSlot : ({ after with slot := next }).slot = next := rfl
  have movedPayments : ({ after with slot := next }).builderPendingPayments gloas =
      shiftPayments (state.builderPendingPayments gloas) := shifted
  have movedQueue : (({ after with slot := next }).builderPendingWithdrawals gloas).data.toList =
      (state.builderPendingWithdrawals gloas).data.toList ++
        releasedPayments (state.builderPendingPayments gloas).elements.toList
          preset.SLOTS_PER_EPOCH.toNat quorum := queue
  generalize { after with slot := next } = moved at *
  -- The next slot starts the epoch after the current one.
  have movedEpoch : moved.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
    rw [movedSlot]
    exact nextSlot_epoch_of_boundary advance first
  have before := slotPaymentPosition_map_toNat bounds state
  have afterPosition := slotPaymentPosition_map_toNat bounds moved
  simp only [movedEpoch, Nat.add_sub_cancel] at afterPosition
  have early := fun j => paymentAt_shiftPayments_early (position := j) movedPayments
  have beyond := fun j => paymentAt_shiftPayments_late (position := j) movedPayments
  have weighted : ∀ i, i < preset.SLOTS_PER_EPOCH.toNat →
      quorum ≤ (paymentAt state gloas i).weight →
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≠ 0 ∧
        0 < (paymentAt state gloas i).withdrawal.amount := by
    intro i inside reached
    refine ⟨fun zero => ?_, paid i (UInt64.lt_of_lt_of_le least reached)⟩
    have genesisEpoch : getCurrentEpoch state = GENESIS_EPOCH := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, zero]
      rfl
    rw [genesis genesisEpoch i inside] at reached
    exact absurd (UInt64.lt_of_lt_of_le least reached) (by decide)
  have mulLe := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have slotSmall := state.slot.toNat_lt
  generalize state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = epoch
    at before afterPosition weighted mulLe
  -- After the genesis epoch, the epoch before ends where the epoch of the state starts.
  have step : epoch ≠ 0 → (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_EPOCH.toNat = epoch * preset.SLOTS_PER_EPOCH.toNat := fun nonzero => by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero nonzero)]
  have fits : ∀ i, i < preset.SLOTS_PER_EPOCH.toNat →
      i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    intro i inside
    by_cases zero : epoch = 0
    · subst zero
      simp only [Nat.zero_sub, Nat.zero_mul, Nat.add_zero]
      omega
    · have := step zero
      omega
  have slotNat : ∀ i, i < preset.SLOTS_PER_EPOCH.toNat →
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)).toNat =
        i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat :=
    fun i inside => UInt64.toNat_ofNat_of_lt' (fits i inside)
  have slotEpoch : ∀ i, i < preset.SLOTS_PER_EPOCH.toNat →
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)).toNat /
        preset.SLOTS_PER_EPOCH.toNat = epoch - 1 := by
    intro i inside
    rw [slotNat i inside, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt inside,
      Nat.zero_add]
  have slotOffset : ∀ i, i < preset.SLOTS_PER_EPOCH.toNat →
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)).toNat %
        preset.SLOTS_PER_EPOCH.toNat = i := by
    intro i inside
    rw [slotNat i inside, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt inside]
  obtain ⟨chosen, chosenIff, chosenOrder, chosenEq⟩ : ∃ chosen : List Nat,
      (∀ i, i ∈ chosen ↔
        i < preset.SLOTS_PER_EPOCH.toNat ∧ quorum ≤ (paymentAt state gloas i).weight) ∧
      chosen.Pairwise (· < ·) ∧
      releasedPayments (state.builderPendingPayments gloas).elements.toList
          preset.SLOTS_PER_EPOCH.toNat quorum =
        chosen.map fun i => (paymentAt state gloas i).withdrawal := by
    exact ⟨_, fun i => by simp, List.pairwise_lt_range.filter _,
      releasedPayments_eq_map state gloas quorum⟩
  -- A chosen position is that of a slot of the previous epoch, which leaves the window.
  have chosenPosition : ∀ i ∈ chosen, ∃ p, slotPaymentPosition state
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)) = some p ∧ p.toNat = i := by
    intro i member
    obtain ⟨inside, reached⟩ := (chosenIff i).mp member
    have nonzero := (weighted i inside reached).1
    apply Option.map_eq_some_iff.mp
    rw [before, slotEpoch i inside, slotOffset i inside]
    split
    · omega
    · simp
  have chosenGone : ∀ i ∈ chosen, slotPaymentPosition moved
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)) = none := by
    intro i member
    obtain ⟨inside, reached⟩ := (chosenIff i).mp member
    have nonzero := (weighted i inside reached).1
    apply Option.map_eq_none_iff.mp
    rw [afterPosition, slotEpoch i inside]
    split
    · omega
    · split
      · omega
      · rfl
  have closes : ∀ i ∈ chosen, PaymentOpen state gloas
      (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)) ∧
      ¬ PaymentOpen moved gloas
        (UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)) := by
    intro i member
    obtain ⟨p, located, atIndex⟩ := chosenPosition i member
    obtain ⟨inside, reached⟩ := (chosenIff i).mp member
    refine ⟨Or.inl ⟨p, located, atIndex ▸ (weighted i inside reached).2⟩, ?_⟩
    rintro (⟨q, kept, -⟩ | ⟨atHeader, -, -, -⟩)
    · rw [chosenGone i member] at kept
      cases kept
    · rw [movedHeader] at atHeader
      rw [atHeader] at located
      rw [← atIndex, (fresh p located).1] at reached
      exact absurd (UInt64.lt_of_lt_of_le least reached) (by decide)
  -- A payment that the window holds after the step was one epoch later in the window before it.
  have shiftedWindow : ∀ slot n, slotPaymentPosition moved slot = some n →
      0 < (paymentAt moved gloas n.toNat).withdrawal.amount →
      ∃ p, slotPaymentPosition state slot = some p ∧
        paymentAt moved gloas n.toNat = paymentAt state gloas p.toNat := by
    intro slot n located amount
    have onNat : (slotPaymentPosition moved slot).map UInt64.toNat = some n.toNat := by
      rw [located]
      rfl
    rw [afterPosition] at onNat
    split at onNat
    · have later : n.toNat = preset.SLOTS_PER_EPOCH.toNat +
          slot.toNat % preset.SLOTS_PER_EPOCH.toNat := (Option.some.inj onNat).symm
      rw [beyond _ (by omega)] at amount
      exact absurd amount (by decide)
    · split at onNat
      · rename_i current
        have offset : n.toNat = slot.toNat % preset.SLOTS_PER_EPOCH.toNat :=
          (Option.some.inj onNat).symm
        have earlier : (slotPaymentPosition state slot).map UInt64.toNat =
            some (n.toNat + preset.SLOTS_PER_EPOCH.toNat) := by
          rw [before, ite_eq_left_of_eq_true _ _ (eq_true current), offset, Nat.add_comm]
        obtain ⟨p, source, shifted⟩ := Option.map_eq_some_iff.mp earlier
        refine ⟨p, source, ?_⟩
        rw [shifted]
        exact early _ (by rw [offset]; exact Nat.mod_lt _ one)
      · cases onNat
  -- Adding the first slot of the previous epoch preserves order because neither sum wraps.
  have ordered : (chosen.map fun i =>
      UInt64.ofNat (i + (epoch - 1) * preset.SLOTS_PER_EPOCH.toNat)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine chosenOrder.imp_of_mem fun {a b} memA memB lt => ?_
    rw [UInt64.lt_iff_toNat_lt, slotNat a ((chosenIff a).mp memA).1,
      slotNat b ((chosenIff b).mp memB).1]
    exact Nat.add_lt_add_right lt _
  refine ⟨quorum, _, found, ordered, ⟨ordered.imp (fun lt => UInt64.ne_of_lt lt),
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [movedQueue, chosenEq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i member
    obtain ⟨p, located, atIndex⟩ := chosenPosition i member
    obtain ⟨inside, reached⟩ := (chosenIff i).mp member
    simp only [Function.comp_apply, openWithdrawal, located, atIndex,
      (weighted i inside reached).2, ↓reduceIte]
  · intro slot member
    obtain ⟨i, picked, rfl⟩ := List.mem_map.mp member
    exact (closes i picked).1
  · intro slot member
    obtain ⟨i, picked, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, reached⟩ := (chosenIff i).mp picked
    have := step (weighted i inside reached).1
    rw [UInt64.lt_iff_toNat_lt, slotNat i inside]
    omega
  · rintro slot (⟨n, located, amount⟩ | ⟨atHeader, bidSlot, -, value⟩)
    · obtain ⟨p, source, same⟩ := shiftedWindow slot n located amount
      exact Or.inl (Or.inl ⟨p, source, same ▸ amount⟩)
    · rw [movedHeader] at atHeader
      rw [movedBid] at bidSlot value
      subst atHeader
      exact Or.inl (paymentOpen_latestBlock bidSlot value)
  · intro slot opened _
    by_cases window : PaymentInWindow moved gloas slot
    · obtain ⟨n, located, amount⟩ := window
      obtain ⟨p, source, same⟩ := shiftedWindow slot n located amount
      simp only [openWithdrawal, located, source, ← same, amount, ↓reduceIte]
    · rcases opened with inWindow | ⟨atHeader, -, -, -⟩
      · exact absurd inWindow window
      rw [movedHeader] at atHeader
      subst atHeader
      rw [openWithdrawal_eq_latestBidWithdrawal fresh rfl]
      have bidWithdrawal := latestBidWithdrawal_congr (congrFun movedBid gloas)
      unfold openWithdrawal
      cases located : slotPaymentPosition moved state.latestBlockHeader.slot with
      | none => exact bidWithdrawal
      | some n =>
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun amount => window ⟨n, located, amount⟩)]
        exact bidWithdrawal
  · rw [UInt64.le_iff_toNat_le, movedSlot]
    omega
  · intro slot member
    obtain ⟨i, picked, rfl⟩ := List.mem_map.mp member
    exact (closes i picked).2
  · intro slot p located inside reached
    have onNat : (slotPaymentPosition state slot).map UInt64.toNat = some p.toNat := by
      rw [located]
      rfl
    rw [before] at onNat
    split at onNat
    · have := Option.some.inj onNat
      omega
    · split at onNat
      · rename_i previous
        have offset : slot.toNat % preset.SLOTS_PER_EPOCH.toNat = p.toNat :=
          Option.some.inj onNat
        apply List.mem_map.mpr
        refine ⟨p.toNat, (chosenIff _).mpr ⟨inside, reached⟩, ?_⟩
        apply UInt64.toNat_inj.mp
        rw [slotNat _ inside, ← offset, ← previous]
        exact Nat.mod_add_div' _ _
      · cases onNat
  · intro slot member
    obtain ⟨i, picked, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, located, atIndex⟩ := chosenPosition i picked
    obtain ⟨inside, reached⟩ := (chosenIff i).mp picked
    exact ⟨p, located, atIndex ▸ inside, atIndex ▸ reached⟩

/-- With a positive quorum, the epoch step of the payments queues withdrawals of open payments. -/
theorem processBuilderPendingPayments_release
    -- Assume the preset has a payment quorum of at least one gwei, as both presets do.
    (positive : preset.PaymentQuorumPositive)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Assume the parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- Assume a payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- Assume the window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The epoch step of the payments succeeds with the state `after`.
    (computed : processBuilderPendingPayments state gloas = .ok after) {next : Slot}
    -- The state after the step is read at the next slot, one after the slot of the state.
    (advance : next.toNat = state.slot.toNat + 1)
    -- That next slot is the first of an epoch.
    (first : next % preset.SLOTS_PER_EPOCH = 0) :
    -- The quorum that the step computes on the state before it is some `quorum`.
    ∃ quorum, ∃ released : List Slot, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      -- Read at the next slot, the step releases the payments of `released`, with no slot twice.
      PaymentRelease state { after with slot := next } gloas released ∧
      -- Each payment it pays is closed after it.
      (∀ slot ∈ released, ¬ PaymentOpen { after with slot := next } gloas slot) ∧
      -- It pays each payment of the previous epoch whose weight is at least the quorum it computes.
      (∀ slot position, slotPaymentPosition state slot = some position →
        position.toNat < preset.SLOTS_PER_EPOCH.toNat →
        quorum ≤ (paymentAt state gloas position.toNat).weight → slot ∈ released) ∧
      -- It pays no other payment.
      (∀ slot ∈ released, ∃ position, slotPaymentPosition state slot = some position ∧
        position.toNat < preset.SLOTS_PER_EPOCH.toNat ∧
        quorum ≤ (paymentAt state gloas position.toNat).weight) := by
  obtain ⟨quorum, released, found, _, rest⟩ :=
    processBuilderPendingPayments_release_ordered positive fresh paid genesis computed advance first
  exact ⟨quorum, released, found, rest⟩

/-- After the header of a block, a payment is open only in the window or at the slot of the state.

The latest block then has the slot of the state, which the late path reads. -/
theorem processBlockHeader_paymentOpen {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} (computed : processBlockHeader state block = .ok after) :
    ∀ slot, PaymentOpen after gloas slot →
      PaymentInWindow after gloas slot ∨ slot = state.slot := by
  obtain ⟨slotEq, -⟩ := processBlockHeader_checks computed
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq computed
  rintro slot (window | ⟨atHeader, -, -, -⟩)
  · exact Or.inl window
  · exact Or.inr (atHeader.trans slotEq)

/-- The header of a block releases no payment. -/
theorem processBlockHeader_release {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) :
    PaymentRelease state after gloas [] := by
  have lateSlot := processBlockHeader_paymentOpen (gloas := gloas) computed
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq computed
  refine ⟨List.nodup_nil, by simp, nofun, nofun, fun slot opened => ?_,
    fun slot _ _ => ?_, UInt64.le_refl _⟩
  · rcases lateSlot slot opened with window | atSlot
    · exact Or.inl (Or.inl window)
    · exact Or.inr (atSlot ▸ UInt64.le_refl _)
  · simp only [openWithdrawal, paymentAt, latestBidWithdrawal]
    rfl

/-- With a positive quorum, the bid of a block releases no payment. -/
theorem processExecutionPayloadBid_release
    -- Assume the preset has a payment quorum of at least one gwei, as both presets do.
    (positive : preset.PaymentQuorumPositive)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadBid preset fork}
    -- Assume the payment of the slot of the state is not open, as a later step proves in a block.
    (fresh : ¬ PaymentOpen state gloas state.slot)
    -- The bid step succeeds with the state `after`.
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    -- The step releases no payment and queues no withdrawal.
    PaymentRelease state after gloas [] := by
  -- The bid step reads the positive quorum only for the bounds on the slots of an epoch.
  have bounds := positive.slotsPerEpoch_bounds
  obtain ⟨checked, recorded, record, rfl⟩ := processExecutionPayloadBid_ok computed
  obtain ⟨-, -, bidSlot, -⟩ := checkExecutionPayloadBid_ok_iff.mp checked
  -- Whatever the bid writes, it writes at the position of the slot of the state only.
  have common : ∀ (written : BeaconState preset fork) (own : UInt64),
      written.slot = state.slot → written.latestBlockHeader = state.latestBlockHeader →
      written.latestExecutionPayloadBid gloas = signed.message →
      written.builderPendingWithdrawals gloas = state.builderPendingWithdrawals gloas →
      slotPaymentPosition state state.slot = some own →
      (∀ n, n ≠ own.toNat → paymentAt written gloas n = paymentAt state gloas n) →
      PaymentRelease state written gloas [] := by
    intro written own slotEq headerEq bidEq queue atOwn other
    have positions := slotPaymentPosition_congr (state := state) (after := written) slotEq
    have lateOnly : ∀ slot, PaymentOpen written gloas slot →
        PaymentInWindow written gloas slot ∨ slot = state.slot := by
      rintro slot (window | ⟨-, atBid, -, -⟩)
      · exact Or.inl window
      · rw [bidEq] at atBid
        exact Or.inr (atBid.symm.trans bidSlot)
    have windowOff : ∀ slot, PaymentInWindow written gloas slot → slot ≠ state.slot →
        ∃ p, slotPaymentPosition state slot = some p ∧
          0 < (paymentAt written gloas p.toNat).withdrawal.amount ∧
          paymentAt written gloas p.toNat = paymentAt state gloas p.toNat := by
      rintro slot ⟨p, found, positive⟩ differ
      rw [positions] at found
      refine ⟨p, found, positive, other _ fun same => differ ?_⟩
      exact slotPaymentPosition_injective bounds found
        (by rw [atOwn, UInt64.toNat_inj.mp same])
    refine ⟨List.nodup_nil, by simp [queue], nofun, nofun, ?_, ?_, ?_⟩
    · intro slot opened
      rcases lateOnly slot opened with window | atSlot
      · by_cases atState : slot = state.slot
        · exact Or.inr (atState ▸ UInt64.le_refl _)
        · obtain ⟨p, found, positive, same⟩ := windowOff slot window atState
          exact Or.inl (Or.inl ⟨p, found, same ▸ positive⟩)
      · exact Or.inr (atSlot ▸ UInt64.le_refl _)
    · intro slot opened before
      have differ : slot ≠ state.slot := fun atState => fresh (atState ▸ before)
      rcases lateOnly slot opened with window | atSlot
      · obtain ⟨p, found, positive, same⟩ := windowOff slot window differ
        have kept : 0 < (paymentAt state gloas p.toNat).withdrawal.amount := same ▸ positive
        simp only [openWithdrawal, positions, found, same, kept, ↓reduceIte]
      · exact absurd atSlot differ
    · rw [slotEq]
      exact UInt64.le_refl _
  have atState : ∃ own, slotPaymentPosition state state.slot = some own ∧
      own.toNat =
        preset.SLOTS_PER_EPOCH.toNat + state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
    have := slotPaymentPosition_map_toNat bounds state state.slot
    simp only [↓reduceIte] at this
    obtain ⟨own, found, value⟩ := Option.map_eq_some_iff.mp this
    exact ⟨own, found, value⟩
  obtain ⟨own, atOwn, ownValue⟩ := atState
  by_cases paid : 0 < signed.message.value
  · obtain ⟨proposer, position, -, placed, rfl⟩ := recordBidPayment_of_pos paid record
    refine common _ own rfl rfl rfl rfl atOwn fun n differ => ?_
    rw [paymentAt_set (state := state) (inside := position.isLt) rfl n]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun same => ?_)
    rw [placed, bidSlot, UInt64.toNat_mod] at same
    omega
  · have free : signed.message.value = 0 :=
      UInt64.le_zero_iff.mp (UInt64.not_lt.mp paid)
    rw [recordBidPayment_of_value_eq_zero free, Except.ok.injEq] at record
    subst record
    exact common _ own rfl rfl rfl rfl atOwn fun n _ => rfl

end EthLib.Consensus
