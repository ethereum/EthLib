module

public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Preregistrations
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
      (∀ heze : .hegota ≤ fork,
        ((body.parentExecutionRequests gloas).validatorPqRegistrations heze).data.size ≤
          preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat ∧
        ((body.parentExecutionRequests gloas).builderPqRegistrations heze).data.size ≤
          preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) ∧
      ∀ pq : .pq ≤ fork,
        ((body.parentExecutionRequests gloas).validatorPreregistrations pq).data.size ≤
          preset.MAX_VALIDATOR_PREREGISTRATION_REQUESTS_PER_PAYLOAD.toNat ∧
        ((body.parentExecutionRequests gloas).builderPreregistrations pq).data.size ≤
          preset.MAX_BUILDER_PREREGISTRATION_REQUESTS_PER_PAYLOAD.toNat ∧
        ((body.parentExecutionRequests gloas).voluntaryExits pq).data.size ≤
          preset.MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD.toNat := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  -- A bid that does not build on the parent bid finds the parent empty.
  split at computed
  · obtain ⟨_, empty, -⟩ := bind_ok_iff.mp computed
    rw [ensure_ok_iff] at empty
    simp only [ExecutionRequests.isEmpty, ExecutionRequests.pqCount,
      ExecutionRequests.pqOnlyCount, Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at empty
    obtain ⟨⟨⟨⟨⟨⟨-, withdrawals⟩, consolidations⟩, builderDeposits⟩, exits⟩, registrations⟩,
      others⟩ := empty
    refine ⟨by simp [withdrawals], by simp [consolidations], by simp [builderDeposits],
      by simp [exits], fun heze => ?_, fun pq => ?_⟩
    · simp only [heze, ↓reduceDIte] at registrations
      omega
    · simp only [pq, ↓reduceDIte] at others
      omega
  -- A full parent checks the root of its requests, then their counts.
  · simp only [bind_ok_iff, ensure_ok_iff, applyParentExecutionPayload, checkCount] at computed
    obtain ⟨_, -, _, -, _, withdrawals, _, consolidations, _, builderDeposits, _, exits, _,
      registrations, _, others, -⟩ := computed
    refine ⟨withdrawals, consolidations, builderDeposits, exits, fun heze => ?_, fun pq => ?_⟩
    · simp only [ExecutionRequests.checkPqCounts, heze, ↓reduceDIte, bind_ok_iff, checkCount,
        ensure_ok_iff] at registrations
      obtain ⟨_, validators, builders⟩ := registrations
      exact ⟨validators, builders⟩
    · simp only [ExecutionRequests.checkPqOnlyCounts, pq, ↓reduceDIte, bind_ok_iff, checkCount,
        ensure_ok_iff] at others
      obtain ⟨_, validators, _, builders, exits⟩ := others
      exact ⟨validators, builders, exits⟩

/-- At Heze, the requests for a full parent of a slot before the fork take the Gloas root.

They must hold no PQ registration, or the step fails with their number. -/
theorem parentRequestsRoot_of_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (heze : .hegota ≤ fork) (early : fork < .pq)
    (before : computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH) :
    parentRequestsRoot config parentBid requests =
      if requests.pqCount = 0 then
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot (requests.toFork .glamsterdam (by decide)))
      else .error (.preForkParentPqRegistrations requests.pqCount) := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  by_cases none : requests.pqCount = 0 <;>
    simp [parentRequestsRoot, heze, notPq, before, none, ensure, bind, Except.bind]

/-- From PQ, the requests for a full parent of a slot before the fork take the Heze root.

They must hold no preregistration and no voluntary exit, or the step fails with their number. -/
theorem parentRequestsRoot_of_before_pq {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (pq : .pq ≤ fork)
    (before : computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH) :
    parentRequestsRoot config parentBid requests =
      if requests.pqOnlyCount = 0 then
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot (requests.toFork .hegota (by decide)))
      else .error (.preForkParentPqRequests requests.pqOnlyCount) := by
  by_cases none : requests.pqOnlyCount = 0 <;>
    simp [parentRequestsRoot, pq, before, none, ensure, bind, Except.bind]

/-- The requests for any other full parent take their own root. -/
theorem parentRequestsRoot_of_not_before {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork}
    (late : if .pq ≤ fork then ¬computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH
      else ¬(.hegota ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH)) :
    parentRequestsRoot config parentBid requests =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  unfold parentRequestsRoot
  split
  · rename_i pq
    simp only [pq, ↓reduceIte] at late
    simp only [late, ↓reduceIte]
  · rename_i notPq
    simp only [notPq, ↓reduceIte] at late
    simp only [late, ↓reduceIte]

/-- The requests of Heze, in the form of PQ, give back the requests in the form of Heze. -/
theorem ExecutionRequests.toFork_pq_toFork_hegota (requests : ExecutionRequests preset .hegota) :
    (requests.toFork .pq (by decide)).toFork .hegota (by decide) = requests := by
  cases requests
  simp only [ExecutionRequests.toFork]
  congr <;> funext since <;> first | exact absurd since (by decide) | simp

/-- From PQ, the requests of a Heze parent in the form of PQ take the root of their Heze form.

So a proposer that converts the requests of a Heze parent meets the root of the parent bid. -/
theorem parentRequestsRoot_toFork_pq {parentBid : ExecutionPayloadBid preset .pq}
    (requests : ExecutionRequests preset .hegota)
    (before : computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH) :
    parentRequestsRoot config parentBid (requests.toFork .pq (by decide)) =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  rw [parentRequestsRoot_of_before_pq (by decide) before]
  have none : (requests.toFork .pq (by decide)).pqOnlyCount = 0 := by
    simp [ExecutionRequests.pqOnlyCount, ExecutionRequests.toFork,
      (by decide : ¬Fork.pq ≤ Fork.hegota)]
  simp only [none, ↓reduceIte, ExecutionRequests.toFork_pq_toFork_hegota]

/-- The preregistration requests of a payload change only the two lists of records. -/
theorem processParentPreregistrations_eq {requests : ExecutionRequests preset fork}
    (computed : processParentPreregistrations state requests = .ok after) :
    ∃ validatorRecords builderRecords, after = { state with
      validatorPreregistrations := validatorRecords
      builderPreregistrations := builderRecords } := by
  -- The writes of the records form a frame that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPreregistrations := v, builderPreregistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPreregistrations, s.builderPreregistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPreregistrations at computed
  split at computed
  · obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    have first : Writes state middle := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨v, rfl⟩ := processValidatorPreregistrationRequest_eq step
      exact ⟨v, s.builderPreregistrations, rfl⟩) validators
    have second : Writes middle after := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨b, rfl⟩ := processBuilderPreregistrationRequest_eq step
      exact ⟨s.validatorPreregistrations, b, rfl⟩) builders
    exact trans first second
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact refl _

/-- Before PQ no preregistration request runs. -/
theorem processParentPreregistrations_of_lt_pq (early : fork < .pq)
    (requests : ExecutionRequests preset fork) :
    processParentPreregistrations state requests = .ok state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [processParentPreregistrations, notPq, ↓reduceDIte, pure, Except.pure]

/-- Before PQ no voluntary exit request runs. -/
theorem processParentVoluntaryExits_of_lt_pq (early : fork < .pq)
    (requests : ExecutionRequests preset fork) :
    processParentVoluntaryExits config state requests = .ok state := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [processParentVoluntaryExits, notPq, ↓reduceDIte, pure, Except.pure]

/-- A relation holds across the voluntary exit requests when it holds across each of them. -/
theorem processParentVoluntaryExits_rel
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ state, R state state) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {state after} {pq : .pq ≤ fork} {request : VoluntaryExitRequest},
      processVoluntaryExitRequest config state pq request = .ok after → R state after)
    {requests : ExecutionRequests preset fork}
    (computed : processParentVoluntaryExits config state requests = .ok after) :
    R state after := by
  unfold processParentVoluntaryExits at computed
  split at computed
  · rw [← Array.foldlM_toList] at computed
    exact foldlM_ok_rel R refl trans (fun _ _ _ ok => step ok) computed
  · cases computed
    exact refl _

/-- A full parent settles the payment of its builder, then runs each list of its requests in order.

The checks of the counts of the requests come before, and are left out here. -/
theorem applyParentExecutionPayload_ok {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
      builderRegistrations validatorRecords builderRecords requested bits,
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
      -- The requests of builders follow.
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited ∧
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
      -- At Heze the PQ registrations of validators, then those of builders, run.
      processParentPqRegistrations exited requests = .ok { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } ∧
      -- From PQ the preregistrations follow, and change only their records.
      processParentPreregistrations { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } requests =
        .ok { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations
          validatorPreregistrations := validatorRecords
          builderPreregistrations := builderRecords } ∧
      -- From PQ the voluntary exits run last.
      processParentVoluntaryExits config { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations
          validatorPreregistrations := validatorRecords
          builderPreregistrations := builderRecords } requests = .ok requested ∧
      -- It then marks the slot of the parent as having a payload.
      writeCircular (requested.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The hash of the parent bid becomes the latest block hash.
      after = { requested with
        executionPayloadAvailability := fun _ => ⟨bits⟩
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList] at computed
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, settled, settledOk, _, ⟨deposited, depositsOk,
    withdrawn, withdrawalsOk, consolidated, consolidationsOk, builderDeposited, buildersOk, exited,
    exitsOk, registeredState, registered, preregisteredState, preregisteredOk, requestedOk⟩, bits,
    written, rfl⟩ := computed
  obtain ⟨validatorRegistrations, builderRegistrations, rfl⟩ :=
    processParentPqRegistrations_eq registered
  obtain ⟨validatorRecords, builderRecords, rfl⟩ :=
    processParentPreregistrations_eq preregisteredOk
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, validatorRecords, builderRecords, _, bits,
    settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registered,
    preregisteredOk, requestedOk, liftAccessor_ok.mp written, rfl⟩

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
        builderRegistrations validatorRecords builderRecords requested bits,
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
        -- The requests of builders follow.
        ((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.foldlM
          (processBuilderDepositRequest config checks · gloas ·) consolidated =
          .ok builderDeposited ∧
        ((body.parentExecutionRequests gloas).builderExits gloas).data.toList.foldlM
          (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited ∧
        -- At Heze the PQ registrations of validators, then those of builders, run.
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) = .ok { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } ∧
        -- From PQ the preregistrations follow, and change only their records.
        processParentPreregistrations { exited with
            validatorPqRegistrations := validatorRegistrations
            builderPqRegistrations := builderRegistrations } (body.parentExecutionRequests gloas) =
          .ok { exited with
            validatorPqRegistrations := validatorRegistrations
            builderPqRegistrations := builderRegistrations
            validatorPreregistrations := validatorRecords
            builderPreregistrations := builderRecords } ∧
        -- From PQ the voluntary exits run last.
        processParentVoluntaryExits config { exited with
            validatorPqRegistrations := validatorRegistrations
            builderPqRegistrations := builderRegistrations
            validatorPreregistrations := validatorRecords
            builderPreregistrations := builderRecords } (body.parentExecutionRequests gloas) =
          .ok requested ∧
        -- It then marks the slot of the parent as having a payload.
        writeCircular (requested.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The hash of the parent bid becomes the latest block hash.
        after = { requested with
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

/-- From PQ, a full parent of a slot before the fork gives the state of its payload.

Its requests hold no preregistration and no voluntary exit.

Their Heze root is the root in the parent bid, and the payload of the parent applies. -/
theorem processParentExecutionPayload_of_full_before_pq {body : BeaconBlockBody preset fork}
    (pq : .pq ≤ fork)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (early : computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot <
      config.PQ_FORK_EPOCH)
    (none : (body.parentExecutionRequests gloas).pqOnlyCount = 0)
    (rooted : Serialization.Ssz.SszType.hashTreeRoot
        ((body.parentExecutionRequests gloas).toFork .hegota (by decide)) =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot)
    (applied : applyParentExecutionPayload config checks state gloas
      (body.parentExecutionRequests gloas) = .ok after) :
    processParentExecutionPayload config checks state gloas body = .ok after := by
  have requestsRoot : parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
      (body.parentExecutionRequests gloas) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot := by
    rw [parentRequestsRoot_of_before_pq pq early, ite_eq_left none]
    exact liftSsz_ok.mpr rooted
  unfold processParentExecutionPayload
  have hfull : ¬ ((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash) := by
    intro h
    exact h full
  simp only [hfull, ↓reduceIte, requestsRoot, ensure, bind, Except.bind]
  exact applied

/-- A full parent makes the hash of its bid the latest block hash. -/
theorem applyParentExecutionPayload_latestBlockHash {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  rfl

/-- A full parent marks its slot as having a payload.

The bit of its slot, modulo the length of the record, is set. -/
theorem applyParentExecutionPayload_available {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    (after.executionPayloadAvailability gloas).bits[
      (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, written, rfl⟩ :=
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
