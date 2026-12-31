module

public import EthLib.Consensus.Containers.Forked
public import EthLib.Consensus.Proofs.Builders
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Transition.ParentPayload

/-!
# Proofs: the parent payload

These proofs state what the step on the payload of the parent checks and changes.

They cover an empty parent and a full parent.

At Heze and at PQ, they also cover a full parent from before the fork.

At Heze, they tie the check of an envelope to the check of the next block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-- From Gloas, a payload holds no request exactly when each of its lists is empty.

The lists of Heze and of PQ count as empty when their counts are zero. -/
theorem ExecutionRequests.isEmpty_iff {requests : ExecutionRequests preset fork} :
    requests.isEmpty gloas = true ↔
      requests.deposits.data = #[] ∧ requests.withdrawals.data = #[] ∧
        requests.consolidations.data = #[] ∧ (requests.builderDeposits gloas).data = #[] ∧
        (requests.builderExits gloas).data = #[] ∧ requests.pqCount = 0 ∧
        requests.voluntaryExitRequestCount = 0 := by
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

They must hold no voluntary exit, or the step fails with their number. -/
theorem parentRequestsRoot_of_before_pq {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (pq : .pq ≤ fork)
    (before : computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH) :
    parentRequestsRoot config parentBid requests =
      if requests.voluntaryExitRequestCount = 0 then
        liftSsz (Serialization.Ssz.SszType.hashTreeRoot (requests.toFork .hegota (by decide)))
      else .error (.preForkParentPqRequests requests.voluntaryExitRequestCount) := by
  by_cases none : requests.voluntaryExitRequestCount = 0 <;>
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
  congr
  funext since
  exact absurd since (by decide)

/-- From PQ, the requests of a Heze parent in the form of PQ take the root of their Heze form.

So a proposer that converts the requests of a Heze parent meets the root of the parent bid. -/
theorem parentRequestsRoot_toFork_pq {parentBid : ExecutionPayloadBid preset .pq}
    (requests : ExecutionRequests preset .hegota)
    (before : computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH) :
    parentRequestsRoot config parentBid (requests.toFork .pq (by decide)) =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  rw [parentRequestsRoot_of_before_pq (by decide) before]
  have none : (requests.toFork .pq (by decide)).voluntaryExitRequestCount = 0 := by
    simp [ExecutionRequests.voluntaryExitRequestCount, ExecutionRequests.toFork,
      (by decide : ¬Fork.pq ≤ Fork.hegota)]
  simp only [none, ↓reduceIte, ExecutionRequests.toFork_pq_toFork_hegota]

/-- The requests of Gloas, in the form of a later fork, give back the requests of Gloas. -/
theorem ExecutionRequests.toFork_toFork_glamsterdam
    (requests : ExecutionRequests preset .glamsterdam) (target : Base.Fork)
    (gloas : .glamsterdam ≤ target) :
    (requests.toFork target gloas).toFork .glamsterdam (by decide) = requests := by
  cases requests
  simp only [ExecutionRequests.toFork]
  congr <;> funext since <;> first | exact absurd since (by decide) | simp [gloas, since]

/-- Requests from before Heze, in the form of any fork from Gloas, hold no PQ registration. -/
theorem ExecutionRequests.pqCount_toFork_of_lt_hegota {source : Base.Fork}
    (requests : ExecutionRequests preset source) (early : source < .hegota) (target : Base.Fork)
    (gloas : .glamsterdam ≤ target) : (requests.toFork target gloas).pqCount = 0 := by
  have notHeze : ¬Fork.hegota ≤ source := Nat.not_le_of_lt early
  simp [ExecutionRequests.pqCount, ExecutionRequests.toFork, notHeze]

/-- At Heze, the requests of a Gloas parent in the form of the fork take their Gloas root.

So a proposer that converts the requests of a Gloas parent meets the root of the parent bid. -/
theorem parentRequestsRoot_toFork_hegota {parentBid : ExecutionPayloadBid preset fork}
    (heze : .hegota ≤ fork) (early : fork < .pq)
    (requests : ExecutionRequests preset .glamsterdam)
    (before : computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH) :
    parentRequestsRoot config parentBid (requests.toFork fork (Nat.le_trans (by decide) heze)) =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  rw [parentRequestsRoot_of_before heze early before,
    ExecutionRequests.pqCount_toFork_of_lt_hegota requests (by decide)]
  simp only [↓reduceIte, ExecutionRequests.toFork_toFork_glamsterdam]

/-- Before PQ, the requests for a full parent of a slot from the Heze fork on take their own root.

At Heze, that root is the root of all seven lists. -/
theorem parentRequestsRoot_of_heze_parent {parentBid : ExecutionPayloadBid preset fork}
    {requests : ExecutionRequests preset fork} (early : fork < .pq)
    (late : config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset parentBid.slot) :
    parentRequestsRoot config parentBid requests =
      liftSsz (Serialization.Ssz.SszType.hashTreeRoot requests) := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  refine parentRequestsRoot_of_not_before ?_
  simp only [notPq, ↓reduceIte, not_and]
  exact fun _ before => absurd late (UInt64.not_le.mpr before)

/-- The requests of Gloas, converted to a fork from Gloas on, keep their five lists.

Each list that a later fork adds is empty. -/
theorem ExecutionRequests.toFork_of_glamsterdam (requests : ExecutionRequests preset .glamsterdam)
    (target : Base.Fork) (gloas : .glamsterdam ≤ target) :
    let converted := requests.toFork target gloas
    converted.deposits.data = requests.deposits.data ∧
      converted.withdrawals.data = requests.withdrawals.data ∧
      converted.consolidations.data = requests.consolidations.data ∧
      converted.builderDeposits gloas = requests.builderDeposits (by decide) ∧
      converted.builderExits gloas = requests.builderExits (by decide) ∧
      -- From Heze the two lists of PQ registrations are empty.
      (∀ heze, (converted.validatorPqRegistrations heze).data = #[] ∧
        (converted.builderPqRegistrations heze).data = #[]) ∧
      -- From PQ the list of voluntary exits is empty too.
      ∀ pq, (converted.voluntaryExits pq).data = #[] := by
  simp [ExecutionRequests.toFork, (by decide : Fork.glamsterdam ≤ Fork.glamsterdam),
    (by decide : ¬Fork.hegota ≤ Fork.glamsterdam), (by decide : ¬Fork.pq ≤ Fork.glamsterdam)]

/-- The requests of a Gloas envelope, at a later fork, are its requests converted to that fork. -/
theorem ForkedExecutionPayloadEnvelope.executionRequestsAt_glamsterdam
    (envelope : ExecutionPayloadEnvelope preset .glamsterdam) (target : Base.Fork)
    (gloas : .glamsterdam ≤ target) :
    ForkedExecutionPayloadEnvelope.executionRequestsAt ⟨.glamsterdam, envelope⟩ target gloas =
      envelope.executionRequests.toFork target gloas := by
  simp [ForkedExecutionPayloadEnvelope.executionRequestsAt,
    (by decide : Fork.glamsterdam ≤ Fork.glamsterdam)]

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

/-- A full parent settles its builder payment, then runs each list of its requests in order. -/
theorem applyParentExecutionPayload_ok
    -- The requests have counts that their types bound, so no step checks them.
    {requests : ExecutionRequests preset fork}
    -- The payload of the parent, with the requests `requests`, takes `state` to `after`.
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    -- The states between the steps, and the new availability bits, exist.
    ∃ settled deposited withdrawn consolidated builderDeposited exited validatorRegistrations
      builderRegistrations requested bits,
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
      -- At Heze the PQ registrations of validators, then those of builders, run.
      processParentPqRegistrations exited requests = .ok { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } ∧
      -- From PQ the voluntary exits run last and give `requested`.
      processParentVoluntaryExits config { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } requests = .ok requested ∧
      -- It then marks the slot of the parent as having a payload.
      writeCircular (requested.executionPayloadAvailability gloas).bits
        state.latestBlockHeader.slot true = .ok bits ∧
      -- The state `after` is `requested` with two fields replaced.
      after = { requested with
        -- The availability bits are `bits`.
        executionPayloadAvailability := fun _ => ⟨bits⟩
        -- The latest block hash is the block hash of the parent bid.
        latestBlockHash := fun _ => (state.latestExecutionPayloadBid gloas).blockHash } := by
  simp only [bind_ok_iff, applyParentExecutionPayload, processParentRequests, pure, Except.pure,
    Except.ok.injEq, ← Array.foldlM_toList] at computed
  obtain ⟨settled, settledOk, _, ⟨deposited, depositsOk, withdrawn, withdrawalsOk, consolidated,
    consolidationsOk, builderDeposited, buildersOk, exited, exitsOk, registeredState, registered,
    requestedOk⟩, bits, written, rfl⟩ := computed
  obtain ⟨validatorRegistrations, builderRegistrations, rfl⟩ :=
    processParentPqRegistrations_eq registered
  exact ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
    validatorRegistrations, builderRegistrations, _, bits, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, registered, requestedOk, liftAccessor_ok.mp written,
    rfl⟩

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
        builderRegistrations requested bits,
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
        -- At Heze the PQ registrations of validators, then those of builders, run.
        processParentPqRegistrations exited (body.parentExecutionRequests gloas) = .ok { exited with
          validatorPqRegistrations := validatorRegistrations
          builderPqRegistrations := builderRegistrations } ∧
        -- From PQ the voluntary exits run last and give `requested`.
        processParentVoluntaryExits config { exited with
            validatorPqRegistrations := validatorRegistrations
            builderPqRegistrations := builderRegistrations } (body.parentExecutionRequests gloas) =
          .ok requested ∧
        -- The slot of the parent is then marked as having a payload, which gives the bits `bits`.
        writeCircular (requested.executionPayloadAvailability gloas).bits
          state.latestBlockHeader.slot true = .ok bits ∧
        -- The state `after` is `requested` with two fields replaced.
        after = { requested with
          -- The availability bits are `bits`.
          executionPayloadAvailability := fun _ => ⟨bits⟩
          -- The latest block hash is the block hash of the parent bid.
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

Its requests hold no voluntary exit.

Their Heze root is the root in the parent bid, and the payload of the parent applies. -/
theorem processParentExecutionPayload_of_full_before_pq {body : BeaconBlockBody preset fork}
    (pq : .pq ≤ fork)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (early : computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot <
      config.PQ_FORK_EPOCH)
    (none : (body.parentExecutionRequests gloas).voluntaryExitRequestCount = 0)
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

/-- A full parent gives the state of its payload when its requests take the root in its bid. -/
theorem processParentExecutionPayload_of_full {body : BeaconBlockBody preset fork}
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (rooted : parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
        (body.parentExecutionRequests gloas) =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot) :
    processParentExecutionPayload config checks state gloas body =
      applyParentExecutionPayload config checks state gloas
        (body.parentExecutionRequests gloas) := by
  have notEmpty : ¬((body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (state.latestExecutionPayloadBid gloas).blockHash) := fun empty => empty full
  simp only [processParentExecutionPayload, notEmpty, ↓reduceIte, rooted, ensure, bind,
    Except.bind]

/-- A full parent rejects requests whose root differs from the commitment in its bid. -/
theorem processParentExecutionPayload_of_wrong_root {body : BeaconBlockBody preset fork}
    -- The child builds on the parent payload.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    {root : Root}
    -- The requests have a root under the rules for the parent slot.
    (rooted : parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
      (body.parentExecutionRequests gloas) = .ok root)
    -- That root differs from the one in the parent bid.
    (wrong : root ≠ (state.latestExecutionPayloadBid gloas).executionRequestsRoot) :
    -- The step reports both roots before applying any request.
    processParentExecutionPayload config checks state gloas body =
      .error (.wrongParentRequestsRoot root
        (state.latestExecutionPayloadBid gloas).executionRequestsRoot) := by
  simp [processParentExecutionPayload, full, rooted, ensure, wrong, bind, Except.bind]

/-- A full parent step that succeeds has passed the root check and applied the parent payload. -/
theorem processParentExecutionPayload_ok_of_full {body : BeaconBlockBody preset fork}
    -- The bid of the block builds on the block hash of the parent bid.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    -- The parent payload step takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The requests take the root in the parent bid.
    parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
        (body.parentExecutionRequests gloas) =
        .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      -- Applying them gives `after`.
      applyParentExecutionPayload config checks state gloas
        (body.parentExecutionRequests gloas) = .ok after := by
  unfold processParentExecutionPayload at computed
  dsimp only at computed
  rw [ite_eq_right (fun empty => empty full)] at computed
  obtain ⟨root, rooted, tail⟩ := bind_ok_iff.mp computed
  obtain ⟨_, equal, applied⟩ := bind_ok_iff.mp tail
  exact ⟨(ensure_ok_iff.mp equal) ▸ rooted, applied⟩

/-- At Heze, a full parent of a slot before the fork gives the state of its payload.

Its requests hold no PQ registration.

When their Gloas root is the root in the parent bid, the payload of the parent applies. -/
theorem processParentExecutionPayload_of_full_before {body : BeaconBlockBody preset fork}
    (heze : .hegota ≤ fork) (early : fork < .pq)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (before : computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot <
      config.HEZE_FORK_EPOCH)
    (none : (body.parentExecutionRequests gloas).pqCount = 0)
    (rooted : Serialization.Ssz.SszType.hashTreeRoot
        ((body.parentExecutionRequests gloas).toFork .glamsterdam (by decide)) =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot) :
    processParentExecutionPayload config checks state gloas body =
      applyParentExecutionPayload config checks state gloas
        (body.parentExecutionRequests gloas) := by
  refine processParentExecutionPayload_of_full full ?_
  rw [parentRequestsRoot_of_before heze early before, ite_eq_left none]
  exact liftSsz_ok.mpr rooted

/-- Before PQ, a full parent of a slot from the Heze fork on gives the state of its payload.

The payload applies when the root of the requests, all seven lists at Heze, is the root in its bid.
-/
theorem processParentExecutionPayload_of_full_heze_parent {body : BeaconBlockBody preset fork}
    (early : fork < .pq)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (late : config.HEZE_FORK_EPOCH ≤
      computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot)
    (rooted : Serialization.Ssz.SszType.hashTreeRoot (body.parentExecutionRequests gloas) =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot) :
    processParentExecutionPayload config checks state gloas body =
      applyParentExecutionPayload config checks state gloas
        (body.parentExecutionRequests gloas) := by
  refine processParentExecutionPayload_of_full full ?_
  rw [parentRequestsRoot_of_heze_parent early late]
  exact liftSsz_ok.mpr rooted

/-- At Heze, a block on a full Gloas parent gives the state of its payload.

The block carries the requests of the envelope of the parent, converted to the fork.

The root of the requests of that envelope is the root in the parent bid. -/
theorem processParentExecutionPayload_of_gloas_envelope {body : BeaconBlockBody preset fork}
    (heze : .hegota ≤ fork) (early : fork < .pq)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (state.latestExecutionPayloadBid gloas).blockHash)
    (before : computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot <
      config.HEZE_FORK_EPOCH)
    (envelope : ExecutionPayloadEnvelope preset .glamsterdam)
    (carried : body.parentExecutionRequests gloas =
      ForkedExecutionPayloadEnvelope.executionRequestsAt ⟨.glamsterdam, envelope⟩ fork gloas)
    (rooted : Serialization.Ssz.SszType.hashTreeRoot envelope.executionRequests =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot) :
    processParentExecutionPayload config checks state gloas body =
      applyParentExecutionPayload config checks state gloas
        (body.parentExecutionRequests gloas) := by
  refine processParentExecutionPayload_of_full full ?_
  rw [carried, ForkedExecutionPayloadEnvelope.executionRequestsAt_glamsterdam,
    parentRequestsRoot_toFork_hegota heze early _ before]
  exact liftSsz_ok.mpr rooted

/-- At Heze, the requests are a container of seven lists, each of them active. -/
theorem ExecutionRequests.activeFields_of_heze (heze : .hegota ≤ fork) (early : fork < .pq) :
    ExecutionRequests.activeFields fork = List.replicate 7 true := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [ExecutionRequests.activeFields, notPq, heze, ↓reduceIte]

/-- At Heze, the requests hold the five lists of Gloas, then the two of PQ registrations. -/
theorem ExecutionRequests.names_of_heze (heze : .hegota ≤ fork) (early : fork < .pq) :
    ExecutionRequests.names fork = ["deposits", "withdrawals", "consolidations",
      "builder_deposits", "builder_exits", "validator_pq_registrations",
      "builder_pq_registrations"] := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [ExecutionRequests.names, Serialization.Ssz.sinceNames, gloas, heze, notPq,
    ↓reduceIte,
    List.cons_append, List.nil_append, List.append_nil]

/-- Before PQ, an envelope that matches a bid of a slot from the Heze fork commits to its requests.

Checked against that bid as those of a full parent, its requests take the root in the bid. -/
theorem parentRequestsRoot_of_checkEnvelopeMatchesBlock
    {envelope : ExecutionPayloadEnvelope preset fork} {blockRoot parentRoot : Root} {slot : Slot}
    {parentBlockHash : Hash32} {bid : ExecutionPayloadBid preset fork} (early : fork < .pq)
    (late : config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset bid.slot)
    (matched : checkEnvelopeMatchesBlock gloas envelope blockRoot slot parentRoot parentBlockHash
      bid = .ok ()) :
    parentRequestsRoot config bid envelope.executionRequests = .ok bid.executionRequestsRoot := by
  obtain ⟨-, -, -, -, -, -, -, -, rooted⟩ := checkEnvelopeMatchesBlock_ok_iff.mp matched
  rw [parentRequestsRoot_of_heze_parent early late]
  exact liftSsz_ok.mpr rooted

/-- Before PQ, an envelope that passes its checks on a bid from Heze on commits to its requests.

Checked against the latest bid as those of a full parent, its requests take the root in that bid.
-/
theorem parentRequestsRoot_of_verifyExecutionPayloadEnvelope {engine : ExecutionEngine preset fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} (early : fork < .pq)
    (late : config.HEZE_FORK_EPOCH ≤
      computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot)
    (verified : verifyExecutionPayloadEnvelope config checks engine state gloas signed = .ok ()) :
    parentRequestsRoot config (state.latestExecutionPayloadBid gloas)
        signed.message.executionRequests =
      .ok (state.latestExecutionPayloadBid gloas).executionRequestsRoot := by
  obtain ⟨-, -, -, -, -, -, -, rooted, -⟩ := verifyExecutionPayloadEnvelope_ok_iff.mp verified
  rw [parentRequestsRoot_of_heze_parent early late]
  exact liftSsz_ok.mpr rooted

/-- A full parent makes the hash of its bid the latest block hash. -/
theorem applyParentExecutionPayload_latestBlockHash {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    after.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    applyParentExecutionPayload_ok computed
  rfl

/-- A full parent marks its slot as having a payload.

The bit of its slot, modulo the length of the record, is set. -/
theorem applyParentExecutionPayload_available {requests : ExecutionRequests preset fork}
    (computed : applyParentExecutionPayload config checks state gloas requests = .ok after) :
    (after.executionPayloadAvailability gloas).bits[
      (state.latestBlockHeader.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, written, rfl⟩ :=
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
