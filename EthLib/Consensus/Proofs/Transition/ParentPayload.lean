module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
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

/-- From Gloas, a payload holds no request exactly when each of its lists is empty. -/
theorem ExecutionRequests.isEmpty_iff {requests : ExecutionRequests preset fork} :
    requests.isEmpty gloas = true ↔
      requests.deposits.data = #[] ∧ requests.withdrawals.data = #[] ∧
        requests.consolidations.data = #[] ∧ (requests.builderDeposits gloas).data = #[] ∧
        (requests.builderExits gloas).data = #[] ∧ requests.pqCount = 0 := by
  simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq,
    and_assoc]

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

/-- The requests of a full parent run one list after the other, the PQ registrations last. -/
theorem processParentRequests_ok {requests : ExecutionRequests preset fork}
    -- The requests take `state` to `after`.
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    -- The states between the lists exist.
    ∃ deposited withdrawn consolidated builderDeposited exited,
      -- The deposit requests run first and take `state` to `deposited`.
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) state = .ok deposited ∧
      -- The withdrawal requests then take `deposited` to `withdrawn`.
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      -- The consolidation requests then take `withdrawn` to `consolidated`.
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      -- The deposit requests of builders then take `consolidated` to `builderDeposited`.
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      -- The exit requests of builders then take `builderDeposited` to `exited`.
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      -- The PQ registration requests run last and take `exited` to `after`.
      processParentPqRegistrations exited requests = .ok after := by
  simp only [bind_ok_iff, processParentRequests, ← Array.foldlM_toList] at computed
  obtain ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidated, consolidationsOk,
    builderDeposited, buildersOk, exited, exitsOk, registered⟩ := computed
  exact ⟨deposited, withdrawn, consolidated, builderDeposited, exited, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered⟩

/-- A full parent settles its builder payment, then runs each list of its requests in order. -/
theorem applyParentExecutionPayload_ok
    -- The requests have counts that their types bound, so no step checks them.
    {requests : ExecutionRequests preset fork}
    -- The payload of the parent, with the requests `requests`, takes `state` to `after`.
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    -- The states between the steps, the two lists of registrations and the new bits exist.
    ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
      builderRegistrations bits,
      -- Settling the payment of the builder of the parent takes `state` to `settled`.
      settleParentPayment state gloas = .ok settled ∧
      -- The deposit requests run first and take `settled` to `deposited`.
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
      -- The withdrawal requests then take `deposited` to `withdrawn`.
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn ∧
      -- The consolidation requests then take `withdrawn` to `consolidated`.
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated ∧
      -- The deposit requests of builders then take `consolidated` to `builderDeposited`.
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      -- The exit requests of builders then take `builderDeposited` to `exited`.
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      -- The PQ registration requests run last among the requests and write only their lists.
      processParentPqRegistrations exited requests = .ok { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } ∧
      -- The slot of the parent is then marked as having a payload, which gives the bits `bits`.
      writeCircular (exited.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The state `after` is `exited` with four fields replaced.
      after = { exited with
        -- The two lists of PQ registrations are those that the requests wrote.
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations
        -- The availability bits are `bits`.
        executionPayloadAvailability := fun _ => ⟨bits⟩
        -- The latest block hash is the block hash of the parent bid.
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨settled, settledOk, _, requested, bits, written, rfl⟩ := computed
  obtain ⟨deposited, withdrawn, consolidated, builderDeposited, exited, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered⟩ := processParentRequests_ok requested
  obtain ⟨validatorRegistrations, builderRegistrations, rfl⟩ :=
    processParentPqRegistrations_eq registered
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, bits, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered, liftAccessor_ok.mp written, rfl⟩

/-- A block applies the requests of a full parent only after checking the bid commitment. -/
theorem processParentExecutionPayload_cases {body : BeaconBlockBody preset fork}
    -- The block processes the parent payload successfully.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- An empty parent carries no requests and leaves the state unchanged.
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      (body.parentExecutionRequests gloas).isEmpty gloas = true ∧ after = state) ∨
    -- For a full parent, the block builds on the parent bid.
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      -- The requests match the root in that bid.
      parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
        (body.parentExecutionRequests gloas) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      -- The block applies these requests.
      applyParentExecutionPayload config checks state gloas (body.parentExecutionRequests gloas) =
        .ok after) := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · rename_i empty
    obtain ⟨_, noRequest, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    exact .inl ⟨empty, ensure_ok_iff.mp noRequest, done.symm⟩
  rename_i full
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, root, -, rfl, applied⟩ := computed
  exact .inr ⟨Decidable.of_not_not full, root, applied⟩

/-- A parent payload step that succeeds finds the parent empty or full. -/
theorem processParentExecutionPayload_ok {body : BeaconBlockBody preset fork}
    -- The payload of the parent, as the body names it, takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- Either the parent is empty: the bid of the block does not build on the parent bid.
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      -- The block then carries no request, and the state stays as it is.
      (body.parentExecutionRequests gloas).isEmpty gloas = true ∧ after = state) ∨
    -- Or the parent is full: the bid of the block builds on the block hash of the parent bid.
    ((body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (state.latestExecutionPayloadBid gloas).blockHash ∧
      -- The states between the steps exist; the checks of the root and the counts are left out.
      ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
        builderRegistrations bits,
        -- Settling the payment of the builder of the parent takes `state` to `settled`.
        settleParentPayment state gloas = .ok settled ∧
        -- The deposit requests run first and take `settled` to `deposited`.
        (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
          (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
        -- The withdrawal requests then take `deposited` to `withdrawn`.
        (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
          (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
          .ok withdrawn ∧
        -- The consolidation requests then take `withdrawn` to `consolidated`.
        (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
          (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
          .ok consolidated ∧
        -- The deposit requests of builders then take `consolidated` to `builderDeposited`.
        ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
          (processBuilderDepositRequest config checks · gloas ·) consolidated =
          .ok builderDeposited ∧
        -- The exit requests of builders then take `builderDeposited` to `exited`.
        ((body.parentExecutionRequests gloas).builderExits gloas).data.toList.foldlM
          (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
        -- The PQ registration requests run last among the requests and write only their lists.
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) =
          .ok { exited with
            validatorPqRegistrations := validatorRegistrations
            builderPqRegistrations := builderRegistrations } ∧
        -- The slot of the parent is then marked as having a payload, which gives the bits `bits`.
        writeCircular (exited.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The state `after` is `exited` with four fields replaced.
        after = { exited with
          -- The two lists of PQ registrations are those that the requests wrote.
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations
          -- The availability bits are `bits`.
          executionPayloadAvailability := fun _ => ⟨bits⟩
          -- The latest block hash is the block hash of the parent bid.
          latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash }) := by
  rcases processParentExecutionPayload_cases computed with empty | ⟨full, -, applied⟩
  · exact .inl empty
  · exact .inr ⟨full, applyParentExecutionPayload_ok applied⟩

/-- The state reached just before the builder deposits of a full parent. -/
def ParentBuilderDepositsStart (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork)
    (start : BeaconState preset fork) : Prop :=
  -- The block builds on the parent and carries requests that match its bid.
  (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
    (state.latestExecutionPayloadBid gloas).blockHash ∧
  parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
    (body.parentExecutionRequests gloas) =
    .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
  -- The payment settles, then the three lists of validator requests run in order.
  ∃ settled deposited withdrawn,
    settleParentPayment state gloas = .ok settled ∧
    (body.parentExecutionRequests gloas).deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited ∧
    (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn ∧
    (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok start

/-- A full parent makes the hash of its bid the latest block hash. -/
theorem applyParentExecutionPayload_latestBlockHash {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  rfl

/-- A full parent marks its slot as having a payload.

The bit of its slot, modulo the length of the record, is set. -/
theorem applyParentExecutionPayload_available {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    (after.executionPayloadAvailability gloas).bits[
      (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, written, rfl⟩ :=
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

/-- Settling again at the parent's payment position leaves the settled state as it is. -/
theorem settleParentPayment_idem_of_isSome
    (located : (parentPaymentPosition state).isSome)
    (computed : settleParentPayment state gloas = .ok after) :
    settleParentPayment after gloas = .ok after := by
  obtain ⟨position, located⟩ := Option.isSome_iff_exists.mp located
  have samePosition : parentPaymentPosition after = some position := by
    rw [settleParentPayment_eq computed]
    exact located
  simp only [settleParentPayment, located] at computed
  simp only [settleParentPayment, samePosition]
  exact liftAccessor_ok.mpr (settleBuilderPayment_idem (liftAccessor_ok.mp computed))

/-- Settling a zero bid outside the payment window leaves the state as it is. -/
theorem settleParentPayment_of_none_of_zero
    (outside : parentPaymentPosition state = none)
    (zero : (state.latestExecutionPayloadBid gloas).value = 0) :
    settleParentPayment state gloas = .ok state := by
  simp [settleParentPayment, outside, zero]

/-- Settling a positive bid outside the payment window appends its withdrawal to the queue. -/
theorem settleParentPayment_of_none_of_pos
    -- From Gloas, the parent has no payment position in the window.
    (outside : parentPaymentPosition state = none)
    -- The value of the latest bid is positive.
    (positive : 0 < (state.latestExecutionPayloadBid gloas).value) :
    -- Settling the payment of the parent appends one builder withdrawal to the queue.
    settleParentPayment state gloas = .ok { state with
      builderPendingWithdrawals := fun _ =>
        ⟨(state.builderPendingWithdrawals gloas).data.push
          -- The withdrawal pays the value of the bid to its fee recipient, from its builder.
          { feeRecipient := (state.latestExecutionPayloadBid gloas).feeRecipient
            amount := (state.latestExecutionPayloadBid gloas).value
            builderIndex := (state.latestExecutionPayloadBid gloas).builderIndex }⟩ } := by
  unfold settleParentPayment
  rw [outside]
  simp only [positive, ↓reduceIte]

/-- Settling again keeps the settled state, unless a positive bid is outside the payment window. -/
theorem settleParentPayment_idem_iff (computed : settleParentPayment state gloas = .ok after) :
    settleParentPayment after gloas = .ok after ↔
      (parentPaymentPosition state = none →
        (state.latestExecutionPayloadBid gloas).value = 0) := by
  cases located : parentPaymentPosition state with
  | some _ =>
    simp only [reduceCtorEq, false_implies, iff_true]
    exact settleParentPayment_idem_of_isSome (by simp [located]) computed
  | none =>
    simp only [true_implies]
    by_cases zero : (state.latestExecutionPayloadBid gloas).value = 0
    · rw [settleParentPayment_of_none_of_zero located zero, Except.ok.injEq] at computed
      subst computed
      exact iff_of_true (settleParentPayment_of_none_of_zero located zero) zero
    · have positive := UInt64.pos_iff_ne_zero.mpr zero
      refine iff_of_false ?_ zero
      -- The settled state is still outside the window, with the same positive bid.
      have outsideAfter : parentPaymentPosition after = none := by
        rw [settleParentPayment_eq computed]
        exact located
      have positiveAfter : 0 < (after.latestExecutionPayloadBid gloas).value := by
        rw [settleParentPayment_eq computed]
        exact positive
      rw [settleParentPayment_of_none_of_pos outsideAfter positiveAfter, Except.ok.injEq]
      -- So settling it again makes its queue of withdrawals one longer.
      intro same
      have sizes := congrArg
        (fun s : BeaconState preset fork => (s.builderPendingWithdrawals gloas).data.size) same
      simp only [Array.size_push] at sizes
      omega

end EthLib.Consensus
