module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.ParentPayload

/-!
# Proofs: the parent payload

These proofs state what the step on the payload of the parent checks and changes.

They cover an empty parent and a full parent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- From Gloas, a payload holds no request exactly when each of its five lists is empty. -/
theorem ExecutionRequests.isEmpty_iff {requests : ExecutionRequests preset fork} :
    requests.isEmpty gloas = true ↔
      requests.deposits.data = #[] ∧ requests.withdrawals.data = #[] ∧
        requests.consolidations.data = #[] ∧ (requests.builderDeposits gloas).data = #[] ∧
        (requests.builderExits gloas).data = #[] := by
  simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff, and_assoc]

/-- An empty parent leaves the state as it is when the block carries no request. -/
theorem processParentExecutionPayload_of_empty {body : BeaconBlockBody preset fork}
    (empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash)
    (noRequest : (body.parentExecutionRequests gloas).isEmpty gloas = true) :
    processParentExecutionPayload config checks state gloas body = .ok state := by
  simp [processParentExecutionPayload, empty, noRequest, ensure, bind, Except.bind, pure,
    Except.pure]

/-- An empty parent rejects a block that carries a request. -/
theorem processParentExecutionPayload_of_empty_requests {body : BeaconBlockBody preset fork}
    (empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash)
    (requests : (body.parentExecutionRequests gloas).isEmpty gloas = false) :
    processParentExecutionPayload config checks state gloas body =
      .error (.parentRequestsNotEmpty ((body.parentExecutionRequests gloas).count gloas)) := by
  simp [processParentExecutionPayload, empty, requests, ensure, bind, Except.bind]

/-- A full parent settles the payment of its builder, then runs each list of its requests in order.

The types of the requests bound their counts, so no step checks them. -/
theorem applyParentExecutionPayload_ok {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited bits,
      settleParentPayment state gloas = .ok settled ∧
      -- The deposits run first, then the withdrawals and the consolidations.
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      -- The requests of builders run last.
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      -- It then marks the slot of the parent as having a payload.
      writeCircular (exited.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The hash of the parent bid becomes the latest block hash.
      after = { exited with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList] at computed
  obtain ⟨settled, settledOk, _, ⟨deposited, depositsOk,
    withdrawn, withdrawalsOk, consolidated, consolidationsOk, builderDeposited, buildersOk,
    exitsOk⟩, bits, written, rfl⟩ := computed
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, _, bits, settledOk,
    depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, liftAccessor_ok.mp written,
    rfl⟩

/-- A parent payload step that succeeds finds the parent empty or full.

An empty parent takes no request and leaves the state as it is.

A full parent settles the payment of its builder, then runs each list of its requests in order.

The checks of the root and the counts of the requests come before, and are left out here. -/
theorem processParentExecutionPayload_ok {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      (body.parentExecutionRequests gloas).isEmpty gloas = true ∧ after = state) ∨
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      ∃ settled deposited withdrawn consolidated builderDeposited exited bits,
        settleParentPayment state gloas = .ok settled ∧
        -- The deposits run first, then the withdrawals and the consolidations.
        (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
          (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
        (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
          (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
          .ok withdrawn ∧
        (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
          (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
          .ok consolidated ∧
        -- The requests of builders run last.
        ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
          (processBuilderDepositRequest config checks · gloas ·) consolidated =
          .ok builderDeposited ∧
        ((body.parentExecutionRequests gloas).builderExits gloas).data.toList.foldlM
          (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
        -- It then marks the slot of the parent as having a payload.
        writeCircular (exited.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The hash of the parent bid becomes the latest block hash.
        after = { exited with
          executionPayloadAvailability := fun _ => ⟨bits⟩
          latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash }) := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · rename_i empty
    obtain ⟨_, noRequest, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    exact .inl ⟨empty, ensure_ok_iff.mp noRequest, done.symm⟩
  rename_i full
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, -, -, applied⟩ := computed
  exact .inr ⟨Decidable.of_not_not full, applyParentExecutionPayload_ok applied⟩

/-- A full parent makes the hash of its bid the latest block hash. -/
theorem applyParentExecutionPayload_latestBlockHash {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  rfl

/-- A full parent marks its slot as having a payload.

The bit of its slot, modulo the length of the record, is set. -/
theorem applyParentExecutionPayload_available {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    (after.executionPayloadAvailability gloas).bits[
      (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, written, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  exact getElem?_writeCircular written

/-- The payment of the parent's builder changes only the queues of builder payments and withdrawals.
-/
theorem settleParentPayment_eq (computed : settleParentPayment state gloas = .ok after) :
    after = { state with
      builderPendingWithdrawals := after.builderPendingWithdrawals
      builderPendingPayments := after.builderPendingPayments } := by
  unfold settleParentPayment at computed
  split at computed
  · have set := liftAccessor_ok.mp computed
    unfold settleBuilderPayment at set
    split at set
    · cases set
      rfl
    · cases set
  · dsimp only at computed
    split at computed <;> cases computed <;> rfl

/-- The payment of the parent's builder changes no pending payment but the one it settles.

That one is at the position of the parent's slot, when the parent is of this epoch or the last. -/
theorem settleParentPayment_payments
    (computed : settleParentPayment state gloas = .ok after) (index : Nat)
    (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat)
    (other : (parentPaymentPosition state).map UInt64.toNat ≠ some index) :
    (after.builderPendingPayments gloas)[index] = (state.builderPendingPayments gloas)[index] := by
  unfold settleParentPayment at computed
  split at computed
  · rename_i position settled
    obtain ⟨_, payments, _⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp computed)
    rw [settled] at other
    simp only [Option.map_some, ne_eq, Option.some.injEq] at other
    simp only [payments]
    exact Serialization.Ssz.RootedVector.getElem_set_ne _ _ _ _ other
  · dsimp only at computed
    split at computed <;> cases computed <;> rfl

/-- The payment of the parent's builder keeps the registry of builders. -/
theorem settleParentPayment_builders (computed : settleParentPayment state gloas = .ok after) :
    after.builders = state.builders := by
  rw [settleParentPayment_eq computed]

private theorem builderPendingPayments_set_set_empty
    (payments : BuilderPendingPayments preset) (index : Nat)
    (inside : index < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (payments.set index .empty inside).set index .empty inside =
      payments.set index .empty inside :=
  Serialization.Ssz.RootedVector.ext (by simp)

private theorem settleBuilderPayment_replay {position : UInt64}
    (computed : settleBuilderPayment state gloas position = .ok after) :
    settleBuilderPayment after gloas position = .ok after := by
  unfold settleBuilderPayment at computed
  split at computed
  · rename_i inside
    cases computed
    unfold settleBuilderPayment
    rw [dite_eq_left inside]
    simp only [builderPendingPayments_set_set_empty]
    simp [BuilderPendingPayment.empty]
  · cases computed

/-- Settling again at the parent's payment position leaves the settled state as it is. -/
theorem settleParentPayment_replay_of_some {position : UInt64}
    (located : parentPaymentPosition state = some position)
    (computed : settleParentPayment state gloas = .ok after) :
    settleParentPayment after gloas = .ok after := by
  have samePosition : parentPaymentPosition after = some position := by
    rw [settleParentPayment_eq computed]
    exact located
  simp only [settleParentPayment, located] at computed
  simp only [settleParentPayment, samePosition]
  exact liftAccessor_ok.mpr (settleBuilderPayment_replay (liftAccessor_ok.mp computed))

/-- Settling a zero bid outside the payment window leaves the state as it is. -/
theorem settleParentPayment_of_none_of_zero
    (outside : parentPaymentPosition state = none)
    (zero : (state.latestExecutionPayloadBid gloas).value = 0) :
    settleParentPayment state gloas = .ok state := by
  simp [settleParentPayment, outside, zero]

private theorem settleParentPayment_of_none_of_pos
    (outside : parentPaymentPosition state = none)
    (positive : 0 < (state.latestExecutionPayloadBid gloas).value) :
    settleParentPayment state gloas = .ok { state with
      builderPendingWithdrawals := fun _ =>
        ⟨(state.builderPendingWithdrawals gloas).data.push
          ⟨(state.latestExecutionPayloadBid gloas).feeRecipient,
            (state.latestExecutionPayloadBid gloas).value,
            (state.latestExecutionPayloadBid gloas).builderIndex⟩⟩ } := by
  unfold settleParentPayment
  rw [outside]
  simp only [positive, ↓reduceIte]

/-- Settling a positive bid outside the payment window appends the same withdrawal on replay. -/
theorem settleParentPayment_replay_of_none_of_pos
    (outside : parentPaymentPosition state = none)
    (positive : 0 < (state.latestExecutionPayloadBid gloas).value) :
    let bid := state.latestExecutionPayloadBid gloas
    let withdrawal : BuilderPendingWithdrawal := ⟨bid.feeRecipient, bid.value, bid.builderIndex⟩
    let withdrawals := (state.builderPendingWithdrawals gloas).data
    ∃ first second : BeaconState preset fork,
      settleParentPayment state gloas = .ok first ∧
      settleParentPayment first gloas = .ok second ∧
      (first.builderPendingWithdrawals gloas).data = withdrawals.push withdrawal ∧
      (second.builderPendingWithdrawals gloas).data =
        (withdrawals.push withdrawal).push withdrawal ∧
      second ≠ first := by
  intro bid withdrawal withdrawals
  let first : BeaconState preset fork :=
    { state with builderPendingWithdrawals := fun _ => ⟨withdrawals.push withdrawal⟩ }
  have firstStep : settleParentPayment state gloas = .ok first :=
    settleParentPayment_of_none_of_pos outside positive
  have outsideFirst : parentPaymentPosition first = none := outside
  have positiveFirst : 0 < (first.latestExecutionPayloadBid gloas).value := positive
  refine ⟨first, _, firstStep, settleParentPayment_of_none_of_pos outsideFirst positiveFirst,
    rfl, rfl, ?_⟩
  intro same
  have sizes := congrArg
    (fun s : BeaconState preset fork => (s.builderPendingWithdrawals gloas).data.size) same
  change ((withdrawals.push withdrawal).push withdrawal).size =
    (withdrawals.push withdrawal).size at sizes
  simp only [Array.size_push] at sizes
  omega

end EthLib.Consensus
