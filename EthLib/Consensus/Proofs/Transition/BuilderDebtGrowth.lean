module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Base.Proofs.List

/-!
# Proofs: slots never raise what a builder owes plus its reserve, and a block adds at most its bid

From Gloas, slots never raise what a builder owes plus the value reserved for it.

A block raises it by at most the value of its bid, when the builder made it.

[EIP-7732] adds the builders, their bids, their payments and their withdrawals.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
  {gloas : .glamsterdam ≤ fork}

/-! ## The account of the builders -/

/-- A weight on what builders owe: a number for each builder and amount, zero on a zero amount. -/
structure BuilderPaymentWeight where
  -- The weight of an amount that a builder owes.
  weigh : BuilderIndex → Gwei → Nat
  -- An amount of zero weighs nothing.
  weigh_zero : ∀ builder, weigh builder 0 = 0

/-- The weight of what one builder owes: the amounts it owes, and zero for the other builders. -/
def BuilderPaymentWeight.debt (index : BuilderIndex) : BuilderPaymentWeight where
  weigh builder amount := if builder = index then amount.toNat else 0
  weigh_zero _ := by simp

/-- The weight of what builders owe, with the latest bid in place of the payment of the parent.

It sums the queued withdrawals, the pending payments but that of the parent, and the latest bid.
-/
def builderPaymentAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (weight : BuilderPaymentWeight) : Nat :=
  ((state.builderPendingWithdrawals gloas).data.toList.map fun withdrawal =>
      weight.weigh withdrawal.builderIndex withdrawal.amount).sum +
    ((List.range (2 * preset.SLOTS_PER_EPOCH.toNat)).map fun position =>
      if (parentPaymentPosition state).map UInt64.toNat = some position then 0 else
        weight.weigh (paymentAt state gloas position).withdrawal.builderIndex
          (paymentAt state gloas position).withdrawal.amount).sum +
    weight.weigh (state.latestExecutionPayloadBid gloas).builderIndex
      (state.latestExecutionPayloadBid gloas).value

private abbrev epochSize (preset : Preset) := preset.SLOTS_PER_EPOCH.toNat

private abbrev parentPosition (state : BeaconState preset fork) :=
  (parentPaymentPosition state).map UInt64.toNat

private abbrev paymentQueue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :=
  (state.builderPendingWithdrawals gloas).data.toList

private abbrev withdrawalValue (weight : BuilderPaymentWeight)
    (withdrawal : BuilderPendingWithdrawal) :=
  weight.weigh withdrawal.builderIndex withdrawal.amount

private abbrev queueWeight (weight : BuilderPaymentWeight)
    (queue : List BuilderPendingWithdrawal) :=
  (queue.map (withdrawalValue weight)).sum

private theorem queueWeight_append {weight : BuilderPaymentWeight}
    (first second : List BuilderPendingWithdrawal) :
    queueWeight weight (first ++ second) =
      queueWeight weight first + queueWeight weight second := by
  simp [queueWeight]

private abbrev bidWeight (weight : BuilderPaymentWeight) (bid : ExecutionPayloadBid preset fork) :=
  weight.weigh bid.builderIndex bid.value

private abbrev paymentValue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (weight : BuilderPaymentWeight) (position : Nat) :=
  withdrawalValue weight (paymentAt state gloas position).withdrawal

private abbrev sumPositions (count : Nat) (value : Nat → Nat) :=
  ((List.range count).map value).sum

private abbrev pendingAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (weight : BuilderPaymentWeight) (position : Nat) :=
  if parentPosition state = some position then 0 else paymentValue state gloas weight position

/-- The value of a bid if the builder made it, and zero otherwise. -/
def builderPaymentBidValue (index : BuilderIndex) (bid : ExecutionPayloadBid preset fork) : Nat :=
  if bid.builderIndex = index then bid.value.toNat else 0

/-- The payment of the parent has no weight, and pays the latest bid or has no amount.

The slots need only this fact. -/
private abbrev ParentFacts (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Prop :=
  ∀ position, (parentPaymentPosition state).map UInt64.toNat = some position →
    (paymentAt state gloas position).weight = 0 ∧
      ((paymentAt state gloas position).withdrawal.amount = 0 ∨
        ((paymentAt state gloas position).withdrawal.amount =
            (state.latestExecutionPayloadBid gloas).value ∧
          (paymentAt state gloas position).withdrawal.builderIndex =
            (state.latestExecutionPayloadBid gloas).builderIndex))

/-- The facts on the payments that a block needs.

The payment of the parent is as above.

The positions of the second half after the latest block have no weight and no amount.

All of them are after it when the latest block is of an earlier epoch. -/
private structure AccountFacts (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop where
  parent : ParentFacts state gloas
  -- The late positions are in the current epoch, after the latest block.
  later : ∀ offset < preset.SLOTS_PER_EPOCH.toNat,
    (state.latestBlockHeader.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      state.latestBlockHeader.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < offset) →
    (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).weight = 0 ∧
      (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).withdrawal.amount = 0

private theorem builderPaymentAccount_eq (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (weight : BuilderPaymentWeight) :
    builderPaymentAccount state gloas weight =
      queueWeight weight (paymentQueue state gloas) +
        sumPositions (2 * epochSize preset) (pendingAccount state gloas weight) +
          bidWeight weight (state.latestExecutionPayloadBid gloas) := rfl

private theorem sumPositions_le {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i ≤ g i) : sumPositions count f ≤ sumPositions count g :=
  sum_map_le_sum_map fun i member => each i (List.mem_range.mp member)

private theorem sumPositions_congr {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i = g i) : sumPositions count f = sumPositions count g :=
  Nat.le_antisymm (sumPositions_le fun i hi => Nat.le_of_eq (each i hi))
    (sumPositions_le fun i hi => Nat.le_of_eq (each i hi).symm)

private theorem sumPositions_halves (count : Nat) (f : Nat → Nat) :
    sumPositions (2 * count) f = sumPositions count f +
      sumPositions count (fun i => f (count + i)) := by
  simp only [sumPositions, Nat.two_mul, List.range_add, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem queueWeight_filter_positions (weight : BuilderPaymentWeight)
    (withdrawal : Nat → BuilderPendingWithdrawal) (keep : Nat → Prop) [DecidablePred keep]
    (positions : List Nat) :
    queueWeight weight ((positions.filter fun i => decide (keep i)).map withdrawal) =
      (positions.map fun i => if keep i then withdrawalValue weight (withdrawal i) else 0).sum := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
    by_cases kept : keep i <;> simp [queueWeight, kept] at ih ⊢ <;> rw [ih]

private theorem withdrawalValue_empty (weight : BuilderPaymentWeight) :
    withdrawalValue weight BuilderPendingPayment.empty.withdrawal = 0 :=
  weight.weigh_zero _

private theorem parentPosition_eq
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    (state : BeaconState preset fork) :
    -- The position of the parent payment depends on the epoch of the latest block header.
    parentPosition state =
      -- In the current epoch, it is the offset of that slot in the second half of the window.
      if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset then
        some (epochSize preset + state.latestBlockHeader.slot.toNat % epochSize preset)
      -- In the epoch before, it is the offset of that slot in the first half.
      else if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset - 1 then
        some (state.latestBlockHeader.slot.toNat % epochSize preset)
      -- In any other epoch, there is none.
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

private theorem account_same_epoch
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The step keeps the slot of the latest block header.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- The step keeps the latest bid.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- The step keeps the queue of builder withdrawals.
    (queue : paymentQueue after gloas = paymentQueue state gloas)
    -- The step keeps the payment at each position.
    (payments : ∀ i, paymentAt after gloas i = paymentAt state gloas i)
    -- The step stays in the same epoch.
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset)
    -- The payment of the parent at `state` has no weight and pays the latest bid or nothing.
    (holds : ParentFacts state gloas) :
    -- The same holds at `after`.
    ParentFacts after gloas ∧
      -- What each builder owes, with the latest bid for the parent payment, stays.
      ∀ weight, builderPaymentAccount after gloas weight =
        builderPaymentAccount state gloas weight := by
  have position : parentPosition after = parentPosition state := by
    rw [parentPosition_eq positive after, parentPosition_eq positive state, header, epoch]
  refine ⟨?_, ?_⟩
  · intro i found
    change parentPosition after = some i at found
    rw [payments, bid]
    exact holds i (position.symm.trans found)
  · intro weight
    have sums : sumPositions (2 * epochSize preset) (pendingAccount after gloas weight) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas weight) :=
      sumPositions_congr fun i _ => by simp only [pendingAccount, paymentValue, position, payments]
    simp only [builderPaymentAccount_eq, queue, bid, sums]

private theorem account_next_epoch
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The step keeps the slot of the latest block header.
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    -- The step keeps the latest bid.
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    -- The quorum of the epoch is positive.
    {quorum : Gwei} (quorumPos : 0 < quorum)
    -- The queue of builder withdrawals gains the payments of the first half released at quorum.
    (queue : paymentQueue after gloas = paymentQueue state gloas ++
      releasedPayments (state.builderPendingPayments gloas).elements.toList
        (epochSize preset) quorum)
    -- The pending payments shift by one epoch.
    (payments : after.builderPendingPayments gloas =
      shiftPayments (state.builderPendingPayments gloas))
    -- The step moves to the next epoch.
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset + 1)
    -- The payment of the parent at `state` has no weight and pays the latest bid or nothing.
    (holds : ParentFacts state gloas) :
    -- The same holds at `after`.
    ParentFacts after gloas ∧
      -- What each builder owes, with the latest bid for the parent payment, does not grow.
      ∀ weight, builderPaymentAccount after gloas weight ≤
        builderPaymentAccount state gloas weight := by
  let size := epochSize preset
  let offset := state.latestBlockHeader.slot.toNat % size
  let oldEpoch := state.slot.toNat / size
  let headerEpoch := state.latestBlockHeader.slot.toNat / size
  have offsetLt : offset < size := Nat.mod_lt _ positive.slotsPerEpoch_bounds.1
  have oldPosition : parentPosition state =
      if headerEpoch = oldEpoch then some (size + offset)
      else if headerEpoch = oldEpoch - 1 then some offset else none :=
    parentPosition_eq positive state
  have nextPosition : parentPosition after =
      if headerEpoch = oldEpoch + 1 then some (size + offset)
      else if headerEpoch = oldEpoch then some offset else none := by
    rw [parentPosition_eq positive after, header, epoch, Nat.add_sub_cancel]
  have newFirst : headerEpoch = oldEpoch → parentPosition after = some offset := by
    intro same
    simp [nextPosition, same]
  have late : ∀ i, size ≤ i → paymentAt after gloas i = .empty :=
    fun _ beyond => paymentAt_shiftPayments_late payments beyond
  refine ⟨?_, ?_⟩
  · intro i found
    change parentPosition after = some i at found
    rw [nextPosition] at found
    split at found
    · have eq := Option.some.inj found
      rw [← eq, late (size + offset) (Nat.le_add_right _ _)]
      exact ⟨rfl, .inl rfl⟩
    · split at found
      · rename_i same
        have eq := Option.some.inj found
        rw [← eq, paymentAt_shiftPayments_early payments offsetLt, Nat.add_comm offset size, bid]
        exact holds (size + offset) (by simp [oldPosition, same])
      · nomatch found
  · intro weight
    let release := fun i =>
      if quorum ≤ (paymentAt state gloas i).weight then paymentValue state gloas weight i else 0
    have released : queueWeight weight
        (releasedPayments (state.builderPendingPayments gloas).elements.toList size quorum) =
        sumPositions size release := by
      rw [releasedPayments_eq_map]
      exact queueWeight_filter_positions weight _ _ _
    have emptySecond : sumPositions size (fun i => pendingAccount after gloas weight (size + i)) =
        0 := by
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro value member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      simp only [pendingAccount, paymentValue, late _ (by omega : size ≤ size + i),
        withdrawalValue_empty, ite_self]
    have firstBound : sumPositions size release ≤
        sumPositions size (pendingAccount state gloas weight) := by
      apply sumPositions_le
      intro i _
      by_cases parent : parentPosition state = some i
      · -- The latest payment has no weight, so a positive quorum cannot release it.
        have weight := (holds i parent).1
        simp [release, pendingAccount, weight, parent, UInt64.not_le.mpr quorumPos]
      · simp only [pendingAccount, ite_eq_right parent, release]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    have secondBound : sumPositions size (pendingAccount after gloas weight) ≤
        sumPositions size (fun i => pendingAccount state gloas weight (size + i)) := by
      apply sumPositions_le
      intro i inside
      have moved := paymentAt_shiftPayments_early payments inside
      rw [Nat.add_comm i size] at moved
      by_cases parent : parentPosition state = some (size + i)
      · -- The shifted entry remains the latest payment and stays outside the pending sum.
        have same : headerEpoch = oldEpoch := by
          by_cases same : headerEpoch = oldEpoch
          · exact same
          · rw [oldPosition, ite_eq_right same] at parent
            split at parent
            · have := Option.some.inj parent
              omega
            · nomatch parent
        have eq : offset = i := by
          rw [oldPosition, ite_eq_left same] at parent
          have := Option.some.inj parent
          omega
        simp [pendingAccount, parent, newFirst same, eq]
      · simp only [pendingAccount, ite_eq_right parent, paymentValue, moved]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    simp only [builderPaymentAccount_eq]
    rw [queue, queueWeight_append, released, bid,
      sumPositions_halves size (pendingAccount after gloas weight),
      sumPositions_halves size (pendingAccount state gloas weight), emptySecond]
    omega

private theorem account_advanceSlot (positive : preset.PaymentQuorumPositive)
    (holds : ParentFacts state gloas)
    (computed : advanceSlot config checks state = .ok after) :
    ParentFacts after gloas ∧
      ∀ weight, builderPaymentAccount after gloas weight ≤
        builderPaymentAccount state gloas weight := by
  obtain ⟨next, cached, nextNat, -, cache, branch⟩ := advanceSlot_builderSplit (gloas := gloas)
    computed
  rcases branch with ⟨inside, rfl⟩ | ⟨boundary, pending, paid, -, before, paidOk, tail⟩
  · have epoch := nextSlot_epoch_of_inside (preset := preset) nextNat inside
    have result := account_same_epoch (after := { cached with slot := next }) positive
      cache.headerSlot (congrFun cache.bid gloas)
      (congrArg (fun f => (f gloas).data.toList) cache.withdrawals)
      (cache.paymentAt gloas) epoch holds
    exact ⟨result.1, fun weight => Nat.le_of_eq (result.2 weight)⟩
  · have frame := cache.trans before
    obtain ⟨quorum, found, queued, shifted⟩ := processBuilderPendingPayments_spec paidOk
    have fields := processBuilderPendingPayments_eq paidOk
    apply account_next_epoch positive (quorum := quorum)
    · exact tail.headerSlot.trans ((congrArg (·.latestBlockHeader.slot) fields).trans
        frame.headerSlot)
    · exact (congrFun tail.bid gloas).trans
        ((congrArg (·.latestExecutionPayloadBid gloas) fields).trans (congrFun frame.bid gloas))
    · exact getBuilderPaymentQuorumThreshold_pos positive found
    · change (after.builderPendingWithdrawals gloas).data.toList = _
      rw [tail.withdrawals, queued, frame.withdrawals, frame.payments]
    · rw [tail.payments, shifted, frame.payments]
    · rw [tail.slot]
      exact nextSlot_epoch_of_boundary (preset := preset) nextNat boundary
    · exact holds

private theorem account_processSlots (positive : preset.PaymentQuorumPositive)
    {slot : Slot} (holds : ParentFacts state gloas)
    (computed : processSlots config checks state slot = .ok after) :
    ParentFacts after gloas ∧
      ∀ weight, builderPaymentAccount after gloas weight ≤
        builderPaymentAccount state gloas weight :=
  relation_of_processSlots (fun s t => ParentFacts s gloas → ParentFacts t gloas ∧
      ∀ weight, builderPaymentAccount t gloas weight ≤ builderPaymentAccount s gloas weight)
    (fun _ holds => ⟨holds, fun _ => Nat.le_refl _⟩)
    (fun one two holds =>
      let ⟨middleHolds, first⟩ := one holds
      let ⟨lastHolds, second⟩ := two middleHolds
      ⟨lastHolds, fun weight => Nat.le_trans (second weight) (first weight)⟩)
    (fun ok holds => account_advanceSlot positive holds ok) computed holds

private theorem parentPayment_value_le (holds : AccountFacts state gloas)
    {position : Nat} (found : parentPosition state = some position)
    (weight : BuilderPaymentWeight) :
    paymentValue state gloas weight position ≤
      bidWeight weight (state.latestExecutionPayloadBid gloas) := by
  rcases (holds.parent position found).2 with zero | ⟨amount, builder⟩
  · simp [paymentValue, withdrawalValue, zero, weight.weigh_zero]
  · simp only [paymentValue, withdrawalValue, bidWeight, builder, amount, Nat.le_refl]

private theorem queueWeight_optionalWithdrawal_le (weight : BuilderPaymentWeight)
    (withdrawal : BuilderPendingWithdrawal) :
    queueWeight weight (if 0 < withdrawal.amount then [withdrawal] else []) ≤
      withdrawalValue weight withdrawal := by
  split
  · simp [queueWeight, withdrawalValue]
  · exact Nat.zero_le _

private theorem account_settleParentPayment
    (holds : AccountFacts state gloas)
    (computed : settleParentPayment state gloas = .ok after) (weight : BuilderPaymentWeight) :
    queueWeight weight (paymentQueue after gloas) +
      sumPositions (2 * epochSize preset) (paymentValue after gloas weight) ≤
      builderPaymentAccount state gloas weight := by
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
    have pending : sumPositions (2 * epochSize preset) (paymentValue after gloas weight) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas weight) :=
      sumPositions_congr fun i _ => by
        simp [pendingAccount, absent, paymentValue, paymentAt, unchanged]
    have appended := queueWeight_optionalWithdrawal_le weight (latestBidWithdrawal state gloas)
    change queueWeight weight (if 0 < (state.latestExecutionPayloadBid gloas).value then
      [latestBidWithdrawal state gloas] else []) ≤
        bidWeight weight (state.latestExecutionPayloadBid gloas) at appended
    simp only [builderPaymentAccount_eq]
    rw [computesQueue, queueWeight_append, pending]
    omega
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have settled : settleBuilderPayment state gloas position = .ok after := by
      simpa only [settleParentPayment, located, liftAccessor_ok] using computed
    obtain ⟨inside, filled, queued⟩ := settleBuilderPayment_spec settled
    have entry := paymentAt_of_lt (state := state) (gloas := gloas) inside
    have appended := Nat.le_trans
      (queueWeight_optionalWithdrawal_le weight (paymentAt state gloas position.toNat).withdrawal)
      (parentPayment_value_le holds found weight)
    rw [entry] at appended
    have here : paymentAt after gloas position.toNat = .empty := by
      rw [paymentAt_set filled, ite_eq_left rfl]
    have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
      (f := paymentValue after gloas weight) (g := pendingAccount state gloas weight)
      (a := queueWeight weight (paymentQueue after gloas))
      (c := queueWeight weight (paymentQueue state gloas) +
        bidWeight weight (state.latestExecutionPayloadBid gloas))
      inside (by
        dsimp only [paymentQueue]
        rw [queued, queueWeight_append]
        dsimp only
        simp only [paymentValue, here, withdrawalValue_empty, pendingAccount, found, Nat.add_zero]
        omega) (fun i _ apart => by
        simp only [paymentValue, paymentAt_set filled, ite_eq_right apart, pendingAccount, found,
          Option.some.injEq, ite_eq_right (Ne.symm apart), Nat.le_refl])
    simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
    omega

private theorem account_parentPayload
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork}
    -- The facts on the payments that a block needs hold at `state`.
    (holds : AccountFacts state gloas)
    -- The parent payload of the body takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- Each position keeps its payment or becomes empty.
    (∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
      paymentAt after gloas i = .empty) ∧
      -- What each builder owes at `after`, queued and pending, is at most its account at `state`.
      ∀ weight, queueWeight weight (paymentQueue after gloas) +
        sumPositions (2 * epochSize preset) (paymentValue after gloas weight) ≤
          -- The account is what it owes at `state`, with the latest bid for the parent payment.
          builderPaymentAccount state gloas weight := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, same⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, requested, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · subst after
    refine ⟨fun _ => .inl rfl, fun weight => ?_⟩
    cases located : parentPosition state with
    | none =>
      have kept : sumPositions (2 * epochSize preset) (pendingAccount state gloas weight) =
          sumPositions (2 * epochSize preset) (paymentValue state gloas weight) :=
        sumPositions_congr fun i _ => by simp [pendingAccount, located]
      rw [builderPaymentAccount_eq, kept]
      exact Nat.le_add_right _ _
    | some position =>
      have inside : position < 2 * epochSize preset := parentPosition_lt positive located
      have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := paymentValue state gloas weight) (g := pendingAccount state gloas weight)
        (a := queueWeight weight (paymentQueue state gloas))
        (c := queueWeight weight (paymentQueue state gloas) +
          bidWeight weight (state.latestExecutionPayloadBid gloas))
        inside (by
          simp only [pendingAccount, located, ↓reduceIte, Nat.add_zero]
          exact Nat.add_le_add_left (parentPayment_value_le holds located weight) _)
        (fun i _ apart => by simp [pendingAccount, located, Ne.symm apart])
      simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
      omega
  · have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
    obtain ⟨-, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
    -- From PQ the voluntary exits of validators keep the builder fields too.
    have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
      (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
    have read : ∀ i, paymentAt requested gloas i = paymentAt settled gloas i :=
      fun i => by simp only [paymentAt, voluntary.payments, payments, validators.payments]
    refine ⟨fun i => ?_, fun weight => ?_⟩
    · change paymentAt requested gloas i = _ ∨ paymentAt requested gloas i = _
      rw [read]
      exact paymentAt_settleParentPayment settledOk i
    · change queueWeight weight (paymentQueue requested gloas) +
        sumPositions _ (paymentValue requested gloas weight) ≤ _
      rw [show paymentQueue requested gloas = paymentQueue settled gloas by
        simp only [paymentQueue, voluntary.withdrawals, withdrawals, validators.withdrawals]]
      have kept : sumPositions (2 * epochSize preset) (paymentValue requested gloas weight) =
          sumPositions (2 * epochSize preset) (paymentValue settled gloas weight) :=
        sumPositions_congr fun i _ => by simp only [paymentValue, read]
      rw [kept]
      exact account_settleParentPayment holds settledOk weight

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

/-- Weighing the payment of an earlier vote touches a position before that of the slot. -/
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
    -- A vote of the current epoch is at an earlier offset of the same epoch.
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
    -- The facts on the account hold at `state`.
    {block : BeaconBlock preset fork} (holds : AccountFacts state gloas)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The facts on the account hold at `after`.
    AccountFacts after gloas ∧
      -- The parent payload, the header and the withdrawals of the block give these states.
      ∃ parented headed withdrawn, ∃ payload,
        processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
        processBlockHeader parented block = .ok headed ∧
        processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
        -- When the withdrawals drop the first `read` queued withdrawals,
        ∀ read, paymentQueue withdrawn gloas = (paymentQueue headed gloas).drop read →
        -- the account after, plus what each builder owes in those, grows by at most the bid.
        ∀ weight, builderPaymentAccount after gloas weight +
            queueWeight weight ((paymentQueue headed gloas).take read) ≤
          builderPaymentAccount state gloas weight +
            bidWeight weight (block.body.signedExecutionPayloadBid gloas).message := by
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
  have finalQueue : ∀ read, paymentQueue withdrawn gloas = (paymentQueue parented gloas).drop read →
      paymentQueue after gloas = (paymentQueue parented gloas).drop read := by
    intro read dropEq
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
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i found
    change parentPosition after = some i at found
    rw [finalPosition] at found
    have same := Option.some.inj found
    subst i
    rcases each position with kept | empty | ⟨-, earlier⟩
    · obtain ⟨proposer, written⟩ := atVoted position
      rw [kept, written, finalBid]
      by_cases paid : 0 < bid.value
      · simp only [paid, true_and, ↓reduceIte]
        exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      · simp only [paid, and_false, ↓reduceIte]
        obtain ⟨weight, amount⟩ := parentLater (state.slot.toNat % epochSize preset)
          (Nat.mod_lt _ positive.slotsPerEpoch_bounds.1) (Nat.le_refl _)
        exact ⟨weight, .inl amount⟩
    · rw [empty]
      exact ⟨rfl, .inl rfl⟩
    · exact (Nat.lt_irrefl _ earlier).elim
  · intro offset inside later
    rw [finalHeader, finalSlot] at later
    have beyond := later rfl
    have apart : epochSize preset + offset ≠ position := by
      dsimp only [position, currentPaymentPosition, epochSize]
      omega
    rcases each (epochSize preset + offset) with kept | empty | ⟨-, earlier⟩
    · rw [kept, votedOther _ apart]
      exact parentLater offset inside (Nat.le_of_lt beyond)
    · rw [empty]
      exact ⟨rfl, rfl⟩
    · dsimp only [position, currentPaymentPosition, epochSize] at earlier ⊢
      omega
  · refine ⟨parented, _, withdrawn, _, parentOk, headedOk, withdrawnOk,
      fun read dropEq weight => ?_⟩
    -- The new entry is already counted by the latest bid.
    have pending : sumPositions (2 * epochSize preset) (pendingAccount after gloas weight) ≤
        sumPositions (2 * epochSize preset) (paymentValue parented gloas weight) := by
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
    -- The withdrawals pay the queued withdrawals that they read.
    have queue := queueWeight_append (weight := weight) ((paymentQueue parented gloas).take read)
      ((paymentQueue parented gloas).drop read)
    rw [List.take_append_drop] at queue
    change _ + queueWeight weight ((paymentQueue parented gloas).take read) ≤ _
    have parent := parentBound weight
    simp only [builderPaymentAccount_eq] at parent ⊢
    rw [finalQueue read dropEq, finalBid]
    dsimp only [bid]
    omega

/-! ## What a builder owes -/

private theorem queueWeight_debt {index : BuilderIndex} (queue : List BuilderPendingWithdrawal) :
    queueWeight (.debt index) queue = owedBy index queue := rfl

/-- A sum over the payments of the window adds up what they owe a builder. -/
private theorem owedBy_payments (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) :
    owedBy index ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      sumPositions (2 * epochSize preset) (paymentValue state gloas (.debt index)) := by
  have each := sum_map_range_getElem? (fun payment : BuilderPendingPayment =>
    withdrawalValue (.debt index) payment.withdrawal)
    (state.builderPendingPayments gloas).elements.toList
  rw [Vector.length_toList] at each
  have direct : owedBy index
      ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal)) =
      ((state.builderPendingPayments gloas).elements.toList.map
        fun payment : BuilderPendingPayment =>
          withdrawalValue (.debt index) payment.withdrawal).sum := by
    simp only [owedBy, List.map_map, Function.comp_def]
    rfl
  rw [direct, ← each]
  apply congrArg List.sum
  apply List.map_congr_left
  intro position _
  simp only [paymentValue, paymentAt, Vector.getElem?_toList]
  cases (state.builderPendingPayments gloas).elements[position]? with
  | none => exact (withdrawalValue_empty (.debt index)).symm
  | some payment => rfl

/-- With the facts on the payments, the account is what the builder owes plus its reserve. -/
private theorem builderPaymentAccount_eq_debt (positive : preset.PaymentQuorumPositive)
    (holds : ParentFacts state gloas) (index : BuilderIndex) :
    builderPaymentAccount state gloas (.debt index) =
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  simp only [builderPaymentAccount_eq, pendingBuilderTotal, owedBy_payments, paymentQueue,
    queueWeight_debt]
  cases located : parentPaymentPosition state with
  | none =>
    -- The parent payment has left the window, so the reserve holds the latest bid.
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have pending : sumPositions (2 * epochSize preset) (pendingAccount state gloas (.debt index)) =
        sumPositions (2 * epochSize preset) (paymentValue state gloas (.debt index)) :=
      sumPositions_congr fun i _ => by simp [pendingAccount, absent]
    rw [pending]
    simp [lateBidValue, latePaymentOpen, located, bidWeight, BuilderPaymentWeight.debt]
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have inside : position.toNat < 2 * epochSize preset := parentPosition_lt positive found
    -- The window sums to its other positions plus the parent payment.
    have split : sumPositions (2 * epochSize preset) (paymentValue state gloas (.debt index)) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas (.debt index)) +
          paymentValue state gloas (.debt index) position.toNat := by
      have up := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := paymentValue state gloas (.debt index))
        (g := pendingAccount state gloas (.debt index))
        (a := 0) (c := paymentValue state gloas (.debt index) position.toNat) inside
        (by simp [pendingAccount, found])
        (fun j _ apart => by simp [pendingAccount, found, Ne.symm apart])
      have down := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := pendingAccount state gloas (.debt index))
        (g := paymentValue state gloas (.debt index))
        (a := paymentValue state gloas (.debt index) position.toNat) (c := 0) inside
        (by simp [pendingAccount, found])
        (fun j _ apart => by simp [pendingAccount, found, Ne.symm apart])
      simp only [sumPositions] at up down ⊢
      omega
    rw [split]
    -- The parent payment pays the latest bid, or has no amount and leaves the reserve open.
    rcases (holds position.toNat found).2 with zero | ⟨amount, builder⟩
    · have open_ : latePaymentOpen state gloas = true := by
        simp [latePaymentOpen, located, zero]
      simp [paymentValue, withdrawalValue, zero, lateBidValue, open_, bidWeight,
        BuilderPaymentWeight.debt]
    · by_cases free : (state.latestExecutionPayloadBid gloas).value = 0
      · simp [paymentValue, withdrawalValue, amount, builder, free, lateBidValue, bidWeight,
          BuilderPaymentWeight.debt]
      · have closed : latePaymentOpen state gloas = false := by
          simp [latePaymentOpen, located, amount, free]
        simp [paymentValue, withdrawalValue, amount, builder, lateBidValue, closed, bidWeight,
          BuilderPaymentWeight.debt]
        omega

/-- A fresh parent payment gives the fact on it that the slots need. -/
private theorem parentFacts_of_fresh (fresh : ParentPaymentFresh state gloas) :
    ParentFacts state gloas := fun i found => by
  obtain ⟨position, located, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨weight, amount⟩ := fresh position located
  refine ⟨weight, amount.imp id fun same => ?_⟩
  simp [same, latestBidWithdrawal, bidPayment]

/-- The parent payment and the empty later positions give the facts that a block needs. -/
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

/-- From Gloas, with a fresh parent payment, the account of a builder is its debt plus reserve. -/
theorem builderPaymentAccount_debt (positive : preset.PaymentQuorumPositive)
    (fresh : ParentPaymentFresh state gloas) (index : BuilderIndex) :
    builderPaymentAccount state gloas (.debt index) =
      pendingBuilderTotal state gloas index + lateBidValue state gloas index :=
  builderPaymentAccount_eq_debt positive (parentFacts_of_fresh fresh) index

/-- From Gloas, a slot never raises the account of the builders, under any weight.

The payment of the parent must be fresh. -/
theorem builderPaymentAccount_advanceSlot_le (positive : preset.PaymentQuorumPositive)
    (fresh : ParentPaymentFresh state gloas)
    (computed : advanceSlot config checks state = .ok after) (weight : BuilderPaymentWeight) :
    builderPaymentAccount after gloas weight ≤ builderPaymentAccount state gloas weight :=
  (account_advanceSlot positive (parentFacts_of_fresh fresh) computed).2 weight

/-- From Gloas, slots never raise what a builder owes plus the value reserved for it.

The payment of the parent must be fresh, as the invariant on the debt of the builders gives.

The preset needs a positive payment quorum, as mainnet and minimal have. -/
theorem pendingBuilderTotal_add_lateBidValue_processSlots_le
    (positive : preset.PaymentQuorumPositive) {slot : Slot} (fresh : ParentPaymentFresh state gloas)
    (computed : processSlots config checks state slot = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index + lateBidValue after gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index := by
  have holds := parentFacts_of_fresh fresh
  obtain ⟨afterHolds, bound⟩ := account_processSlots positive holds computed
  rw [← builderPaymentAccount_eq_debt positive holds,
    ← builderPaymentAccount_eq_debt positive afterHolds]
  exact bound (.debt index)

/-- From Gloas, a block raises the account of the builders by at most the weight of its bid.

What its withdrawals pay from the queued withdrawals counts against the bid. -/
theorem builderPaymentAccount_add_paid_processBlock_le
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive) {block : BeaconBlock preset fork}
    -- The payment of the parent is fresh.
    (fresh : ParentPaymentFresh state gloas)
    -- The payments after the latest block are empty.
    (later : LaterPaymentsEmpty state gloas)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    {parented headed withdrawn : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The withdrawals read the payload `payload`, which they ignore from Gloas.
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The parent payload of the block takes `state` to `parented`.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header of the block takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed)
    -- The withdrawals of the block take `headed` to `withdrawn`.
    (withdrawnOk : processWithdrawals headed capella payload = .ok withdrawn) {read : Nat}
    -- The withdrawals drop the first `read` queued withdrawals.
    (dropped : (withdrawn.builderPendingWithdrawals gloas).data.toList =
      (headed.builderPendingWithdrawals gloas).data.toList.drop read)
    -- The weight of each amount.
    (weight : BuilderPaymentWeight) :
    -- The account after, plus the weight of the first `read` queued withdrawals,
    builderPaymentAccount after gloas weight +
        (((headed.builderPendingWithdrawals gloas).data.toList.take read).map
          fun withdrawal => weight.weigh withdrawal.builderIndex withdrawal.amount).sum ≤
      -- is at most the account before, plus the weight of the bid of the block.
      builderPaymentAccount state gloas weight +
        weight.weigh (block.body.signedExecutionPayloadBid gloas).message.builderIndex
          (block.body.signedExecutionPayloadBid gloas).message.value := by
  have holds := AccountFacts.of_fresh positive fresh later
  obtain ⟨-, parented', headed', withdrawn', payload', parentOk', headedOk',
    withdrawnOk', bound⟩ := account_processBlock positive holds computed
  cases parentOk.symm.trans parentOk'
  cases headedOk.symm.trans headedOk'
  -- From Gloas, the withdrawals do not read the payload.
  have same : withdrawn' = withdrawn := by
    unfold processWithdrawals at withdrawnOk withdrawnOk'
    rw [dite_eq_left gloas] at withdrawnOk withdrawnOk'
    exact Except.ok.inj (withdrawnOk'.symm.trans withdrawnOk)
  subst same
  exact bound read dropped weight

/-- From Gloas, a block raises what a builder owes plus its reserve by at most its bid.

What its withdrawals pay from the queued withdrawals of the builder counts against the bid.

The bid counts only when the builder made it. -/
theorem pendingBuilderTotal_add_lateBidValue_add_paid_processBlock_le
    -- The payment quorum is positive.
    (positive : preset.PaymentQuorumPositive) {block : BeaconBlock preset fork}
    -- The payment of the parent is fresh.
    (fresh : ParentPaymentFresh state gloas)
    -- The payments after the latest block are empty.
    (later : LaterPaymentsEmpty state gloas)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    {parented headed withdrawn : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork}
    -- The withdrawals read the payload `payload`, which they ignore from Gloas.
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- The parent payload of the block takes `state` to `parented`.
    (parentOk : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The header of the block takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed)
    -- The withdrawals of the block take `headed` to `withdrawn`.
    (withdrawnOk : processWithdrawals headed capella payload = .ok withdrawn) {read : Nat}
    -- The withdrawals drop the first `read` queued withdrawals.
    (dropped : (withdrawn.builderPendingWithdrawals gloas).data.toList =
      (headed.builderPendingWithdrawals gloas).data.toList.drop read)
    -- The builder is at `index`.
    (index : BuilderIndex) :
    -- What the builder owes and its reserve after, plus what it owes in the first `read`
    pendingBuilderTotal after gloas index + lateBidValue after gloas index +
        owedBy index ((headed.builderPendingWithdrawals gloas).data.toList.take read) ≤
      -- withdrawals, are at most what it owes and its reserve before, plus the bid of the block.
      pendingBuilderTotal state gloas index + lateBidValue state gloas index +
        builderPaymentBidValue index (block.body.signedExecutionPayloadBid gloas).message := by
  have bound := builderPaymentAccount_add_paid_processBlock_le positive fresh later computed
    parentOk headedOk withdrawnOk dropped (.debt index)
  obtain ⟨afterHolds, -⟩ := account_processBlock positive
    (AccountFacts.of_fresh positive fresh later) computed
  rw [builderPaymentAccount_eq_debt positive (parentFacts_of_fresh fresh),
    builderPaymentAccount_eq_debt positive afterHolds.parent] at bound
  exact bound

/-- From Gloas, a block raises what a builder owes plus its reserve by at most the block's bid.

The bid counts only when the builder made it.

The parent payment must be fresh and the later payments empty, as the debt invariant gives.

The preset needs a positive payment quorum, as mainnet and minimal have. -/
theorem pendingBuilderTotal_add_lateBidValue_processBlock_le
    (positive : preset.PaymentQuorumPositive) {block : BeaconBlock preset fork}
    (fresh : ParentPaymentFresh state gloas) (later : LaterPaymentsEmpty state gloas)
    (computed : processBlock config checks engine state block = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index + lateBidValue after gloas index ≤
      pendingBuilderTotal state gloas index + lateBidValue state gloas index +
        builderPaymentBidValue index (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨parented, headed, withdrawn, _, _, _, _, parentOk, headedOk, withdrawnOk, -⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨read, dropped⟩ := processWithdrawals_of
    (fun s t => ∃ n, (t.builderPendingWithdrawals gloas).data.toList =
      (s.builderPendingWithdrawals gloas).data.toList.drop n)
    ⟨0, rfl⟩
    (fun _ applied => ⟨_, (applyExpectedWithdrawals_builderQueues gloas applied).2⟩)
    withdrawnOk
  have bound := pendingBuilderTotal_add_lateBidValue_add_paid_processBlock_le positive fresh later
    computed parentOk headedOk withdrawnOk dropped index
  omega

end EthLib.Consensus
