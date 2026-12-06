module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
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

/-- A parent payload step succeeds only when four lists of requests fit their limits.

An empty parent takes no request, and a full parent checks the four counts. -/
theorem processParentExecutionPayload_counts {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (body.parentExecutionRequests gloas).withdrawals.data.size ≤
        preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat ∧
      (body.parentExecutionRequests gloas).consolidations.data.size ≤
        preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat ∧
      ((body.parentExecutionRequests gloas).builderDeposits gloas).data.size ≤
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ∧
      ((body.parentExecutionRequests gloas).builderExits gloas).data.size ≤
        preset.MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ heze : .hegota ≤ fork,
        ((body.parentExecutionRequests gloas).validatorPqRegistrations heze).data.size ≤
          preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat ∧
        ((body.parentExecutionRequests gloas).builderPqRegistrations heze).data.size ≤
          preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  -- A bid that does not build on the parent bid finds the parent empty.
  split at computed
  · obtain ⟨_, empty, -⟩ := bind_ok_iff.mp computed
    rw [ensure_ok_iff] at empty
    simp only [ExecutionRequests.isEmpty, ExecutionRequests.pqCount, Bool.and_eq_true,
      Array.isEmpty_iff, beq_iff_eq] at empty
    obtain ⟨⟨⟨⟨⟨-, withdrawals⟩, consolidations⟩, builderDeposits⟩, exits⟩, registrations⟩ := empty
    refine ⟨by simp [withdrawals], by simp [consolidations], by simp [builderDeposits],
      by simp [exits], fun heze => ?_⟩
    simp only [heze, ↓reduceDIte] at registrations
    omega
  -- A full parent checks the root of its requests, then their counts.
  · simp only [bind_ok_iff, ensure_ok_iff, applyParentExecutionPayload, checkCount] at computed
    obtain ⟨_, -, _, -, _, withdrawals, _, consolidations, _, builderDeposits, _, exits, _,
      registrations, -⟩ := computed
    refine ⟨withdrawals, consolidations, builderDeposits, exits, fun heze => ?_⟩
    simp only [ExecutionRequests.checkPqCounts, heze, ↓reduceDIte, bind_ok_iff, checkCount,
      ensure_ok_iff] at registrations
    obtain ⟨_, validators, builders⟩ := registrations
    exact ⟨validators, builders⟩

/-- From Heze, the requests for a full parent of a slot before the fork take the Gloas root.

They must hold no PQ registration, or the step fails with their number. -/
theorem parentRequestsRoot_of_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (heze : .hegota ≤ fork)
    (before : computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH) :
    parentRequestsRoot config parentBid gloas requests =
      if requests.pqCount = 0 then
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot (requests.toGloas gloas))
      else .error (.preForkParentPqRegistrations requests.pqCount) := by
  by_cases none : requests.pqCount = 0 <;>
    simp [parentRequestsRoot, heze, before, none, ensure, bind, Except.bind]

/-- The requests for any other full parent take their own root. -/
theorem parentRequestsRoot_of_not_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork}
    (late : ¬(.hegota ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH)) :
    parentRequestsRoot config parentBid gloas requests =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  simp only [parentRequestsRoot, late, ↓reduceIte]

/-- A full parent settles the payment of its builder, then runs each list of its requests in order.

The checks of the counts of the requests come before, and are left out here. -/
theorem applyParentExecutionPayload_ok {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
      builderRegistrations bits,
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
      -- From Heze the PQ registrations of validators, then those of builders, run.
      processParentPqRegistrations exited requests = .ok { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } ∧
      -- It then marks the slot of the parent as having a payload.
      writeCircular (exited.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The hash of the parent bid becomes the latest block hash.
      after = { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList] at computed
  obtain ⟨_, -, _, -, _, -, _, -, _, -, settled, settledOk, _, ⟨deposited, depositsOk,
    withdrawn, withdrawalsOk, consolidated, consolidationsOk, builderDeposited, buildersOk,
    exited, exitsOk, registered⟩, bits, written, rfl⟩ := computed
  obtain ⟨validatorRegistrations, builderRegistrations, rfl⟩ :=
    processParentPqRegistrations_eq registered
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, bits, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered, liftAccessor_ok.mp written, rfl⟩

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
      ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
        builderRegistrations bits,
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
        -- From Heze the PQ registrations of validators, then those of builders, run.
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) = .ok { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } ∧
        -- It then marks the slot of the parent as having a payload.
        writeCircular (exited.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The hash of the parent bid becomes the latest block hash.
        after = { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations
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

end EthLib.Consensus
