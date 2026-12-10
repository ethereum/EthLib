module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Base.Proofs.MapM

/-!
# Proofs: a builder PQ registration batch of one PQ value is a fixed point on replay

Take a batch of builder registration requests that all name one PQ value.

At most one of its requests changes the state, and it registers that value for its builder.

Running the batch again from the state it reached changes nothing.

A batch of two values can change the state again on replay, so the condition is needed.

[EIP-8483][eip-8483] lets a builder register a PQ value that no builder holds yet.

[eip-8483]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork : Fork}

/-- A builder PQ registration request keeps the state, or registers its data for its builder.

It registers the data only when no builder holds it, and it keeps the builders. -/
theorem processBuilderPqRegistrationRequest_step
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after = state ∨
      (((state.builderPqRegistrations heze).data.any
        (·.pqData == request.pqData)) = false ∧
        after.builders = state.builders ∧
        (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration) ∈
          (after.builderPqRegistrations heze).data) := by
  let gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  unfold processBuilderPqRegistrationRequest at step
  dsimp only [bind, Except.bind, pure, Except.pure] at step
  cases hFound : findBuilderByPubkey state gloas request.builderPubkey with
  | none =>
    rw [hFound] at step
    exact Or.inl (Except.ok.inj step).symm
  | some position =>
    rw [hFound] at step
    dsimp only [bind, Except.bind] at step
    cases hIndex : liftAccessor (liftArith (Uint64.ofNatChecked position.val)) with
    | error err =>
      rw [hIndex] at step
      cases step
    | ok index =>
      rw [hIndex] at step
      dsimp only at step
      by_cases hExit :
          ((state.builders gloas).data[position].withdrawableEpoch == FAR_FUTURE_EPOCH) = true
      · rw [ite_eq_left hExit] at step
        by_cases hAddr :
            ((state.builders gloas).data[position].executionAddress ==
              request.sourceAddress) = true
        · rw [ite_eq_left hAddr] at step
          cases hPresent : ((state.builderPqRegistrations heze).data.any
            (·.pqData == request.pqData)) with
          | true =>
            rw [ite_eq_left hPresent] at step
            exact Or.inl (Except.ok.inj step).symm
          | false =>
            rw [ite_eq_right (by rw [hPresent]; decide)] at step
            cases hEntry : (state.builderPqRegistrations heze).data.findFinIdx?
                (·.builderPubkey == request.builderPubkey) with
            | none =>
              rw [hEntry] at step
              cases step
              exact Or.inr ⟨rfl, rfl, Array.mem_push.mpr (Or.inr rfl)⟩
            | some found =>
              rw [hEntry] at step
              cases step
              exact Or.inr ⟨rfl, rfl, Array.mem_set found.isLt⟩
        · rw [ite_eq_right hAddr] at step
          exact Or.inl (Except.ok.inj step).symm
      · rw [ite_eq_right hExit] at step
        exact Or.inl (Except.ok.inj step).symm

/-- A builder request for already registered PQ data leaves the state unchanged. -/
private theorem builderRegistration_noChange_of_present
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (present : ((state.builderPqRegistrations heze).data.any
      (·.pqData == request.pqData)) = true)
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after = state := by
  rcases processBuilderPqRegistrationRequest_step step with same | ⟨absent, _, _⟩
  · exact same
  · rw [present] at absent
    cases absent

/-- A builder request that changes the state registers its data for its builder. -/
private theorem builderRegistration_present_of_change
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (step : processBuilderPqRegistrationRequest state heze request = .ok after)
    (changed : after ≠ state) :
    (⟨request.builderPubkey, request.pqData⟩ : BuilderPQRegistration) ∈
      (after.builderPqRegistrations heze).data := by
  rcases processBuilderPqRegistrationRequest_step step with same | ⟨_, _, present⟩
  · exact (changed same).elim
  · exact present

/-- A successful batch for data already registered leaves the state unchanged.

Each request succeeds without changing the state. -/
theorem foldlM_processBuilderPqRegistrationRequest_of_data_mem
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {data : Bytes32} {requests : List BuilderPQRegistrationRequest}
    (same : ∀ request ∈ requests, request.pqData = data)
    (present : ((state.builderPqRegistrations heze).data.any (·.pqData == data)) = true)
    (folded : requests.foldlM (processBuilderPqRegistrationRequest · heze ·) state =
      .ok after) :
    after = state ∧
      ∀ request ∈ requests, processBuilderPqRegistrationRequest state heze request = .ok state := by
  induction requests with
  | nil =>
    cases folded
    exact ⟨rfl, by simp⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at folded
    obtain ⟨mid, step, tail⟩ := folded
    have sameData := same request (by simp)
    have hMid := builderRegistration_noChange_of_present (by rwa [sameData]) step
    subst mid
    obtain ⟨endState, repeated⟩ := ih (fun r hr => same r (List.mem_cons_of_mem _ hr)) tail
    refine ⟨endState, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact step
    · exact repeated r hr

/-- A builder batch of one PQ value that succeeds changes the state at one request at most.

The requests before it keep the state, and the requests after it keep the state it writes. -/
theorem foldlM_processBuilderPqRegistrationRequest_firstChange
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {data : Bytes32} {requests : List BuilderPQRegistrationRequest}
    (same : ∀ request ∈ requests, request.pqData = data)
    (folded : requests.foldlM (processBuilderPqRegistrationRequest · heze ·) state =
      .ok after) :
    (after = state ∧
      ∀ r ∈ requests, processBuilderPqRegistrationRequest state heze r = .ok state) ∨
    ∃ earlierRequests request laterRequests,
      requests = earlierRequests ++ request :: laterRequests ∧
      (∀ r ∈ earlierRequests, processBuilderPqRegistrationRequest state heze r = .ok state) ∧
      after ≠ state ∧
      processBuilderPqRegistrationRequest state heze request = .ok after ∧
      (⟨request.builderPubkey, data⟩ : BuilderPQRegistration) ∈
        (after.builderPqRegistrations heze).data ∧
      (∀ r ∈ laterRequests, processBuilderPqRegistrationRequest after heze r = .ok after) := by
  induction requests with
  | nil =>
    cases folded
    exact Or.inl ⟨rfl, by simp⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at folded
    obtain ⟨mid, step, tail⟩ := folded
    have restSame (r) (hr : r ∈ rest) := same r (List.mem_cons_of_mem _ hr)
    by_cases hm : mid = state
    · subst mid
      rcases ih restSame tail with ⟨unchanged, repeated⟩ |
          ⟨earlierRequests, winner, laterRequests, eqs, earlier, different, accepted, registered,
            repeated⟩
      · refine Or.inl ⟨unchanged, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact step
        · exact repeated r hr
      · refine Or.inr ⟨request :: earlierRequests, winner, laterRequests,
          by simp only [List.cons_append, eqs],
          ?_, different, accepted, registered, repeated⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact step
        · exact earlier r hr
    · have hp := builderRegistration_present_of_change step hm
      have sameData := same request (by simp)
      rw [sameData] at hp
      have present : ((mid.builderPqRegistrations heze).data.any (·.pqData == data)) = true :=
        Array.any_eq_true'.mpr ⟨_, hp, by simp⟩
      obtain ⟨hend, repeated⟩ :=
        foldlM_processBuilderPqRegistrationRequest_of_data_mem restSame present tail
      subst after
      exact Or.inr ⟨[], request, rest, rfl, by simp, hm, step, hp, repeated⟩

/-- A builder PQ registration request keeps the builders. -/
private theorem builderRegistration_keepsBuilders
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after.builders = state.builders := by
  obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
  rfl

/-- A request that succeeded keeps a state with the same builders where its data is registered. -/
private theorem builderRegistration_replay_of_present_of_same_builders
    {state after replay : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : BuilderPQRegistrationRequest}
    (builders : replay.builders = state.builders)
    (present : ((replay.builderPqRegistrations heze).data.any
      (·.pqData == request.pqData)) = true)
    (step : processBuilderPqRegistrationRequest state heze request = .ok after) :
    processBuilderPqRegistrationRequest replay heze request = .ok replay := by
  let stable := { replay with builders := state.builders }
  have hStable : stable = replay := by
    unfold stable
    rw [← builders]
  have hPresent : ((stable.builderPqRegistrations heze).data.any
      (·.pqData == request.pqData)) = true := present
  rw [← hStable]
  unfold processBuilderPqRegistrationRequest at step ⊢
  dsimp only [stable, findBuilderByPubkey, bind, Except.bind, pure, Except.pure] at step ⊢
  let gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  cases hFound : (state.builders gloas).data.findFinIdx? (·.pubkey == request.builderPubkey) with
  | none => rfl
  | some position =>
    rw [hFound] at step
    dsimp only at step ⊢
    cases hIndex : liftAccessor (liftArith (Uint64.ofNatChecked position.val)) with
    | error err =>
      rw [hIndex] at step
      cases step
    | ok index =>
      dsimp only
      by_cases hExit :
          ((state.builders gloas).data[position].withdrawableEpoch == FAR_FUTURE_EPOCH) = true
      · rw [ite_eq_left hExit]
        by_cases hAddr :
            ((state.builders gloas).data[position].executionAddress ==
              request.sourceAddress) = true
        · rw [ite_eq_left hAddr]
          rw [ite_eq_left (show ((stable.builderPqRegistrations heze).data.any
            (·.pqData == request.pqData)) = true from hPresent)]
        · rw [ite_eq_right hAddr]
      · rw [ite_eq_right hExit]

/-- Folding a list of no-op builder requests returns the same state. -/
private theorem builderRegistrationBatch_of_all_steps
    {state : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {requests : List BuilderPQRegistrationRequest}
    (each : ∀ request ∈ requests,
      processBuilderPqRegistrationRequest state heze request = .ok state) :
    requests.foldlM (processBuilderPqRegistrationRequest · heze ·) state = .ok state := by
  induction requests with
  | nil => rfl
  | cons request rest ih =>
    rw [List.foldlM_cons, each request (by simp)]
    exact ih fun r hr => each r (List.mem_cons_of_mem _ hr)

/-- A builder batch of one PQ value that succeeds changes nothing when run again.

It runs from the state that it reached. -/
theorem foldlM_processBuilderPqRegistrationRequest_replay
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {data : Bytes32} {requests : List BuilderPQRegistrationRequest}
    (same : ∀ request ∈ requests, request.pqData = data)
    (folded : requests.foldlM (processBuilderPqRegistrationRequest · heze ·) state = .ok after) :
    requests.foldlM (processBuilderPqRegistrationRequest · heze ·) after = .ok after := by
  rcases foldlM_processBuilderPqRegistrationRequest_firstChange same folded with ⟨stable, _⟩ |
    ⟨earlier, winner, later, eqs, earlierOk, _, winnerOk, held, laterOk⟩
  · subst after
    exact folded
  · have hb := builderRegistration_keepsBuilders winnerOk
    have replay {request : BuilderPQRegistrationRequest} {next : BeaconState preset fork}
        (hr : request ∈ requests)
        (step : processBuilderPqRegistrationRequest state heze request = .ok next) :
        processBuilderPqRegistrationRequest after heze request = .ok after := by
      apply builderRegistration_replay_of_present_of_same_builders hb _ step
      rw [same request hr]
      exact Array.any_eq_true'.mpr ⟨_, held, by simp⟩
    apply builderRegistrationBatch_of_all_steps
    intro request hr
    rw [eqs, List.mem_append] at hr
    rcases hr with hEarly | hAfter
    · exact replay (by rw [eqs, List.mem_append]; exact Or.inl hEarly) (earlierOk request hEarly)
    · rcases List.mem_cons.mp hAfter with rfl | hLater
      · exact replay (by simp [eqs]) winnerOk
      · exact laterOk request hLater

/-- A validator PQ registration batch leaves builder PQ registrations unchanged. -/
private theorem validatorRegistrationBatch_keepsBuilderRegistrations
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {requests : List ValidatorPQRegistrationRequest}
    (folded : requests.foldlM (processValidatorPqRegistrationRequest · heze ·) state =
      .ok after) : after.builderPqRegistrations = state.builderPqRegistrations := by
  refine foldlM_ok_rel
    (fun s t : BeaconState preset fork => t.builderPqRegistrations = s.builderPqRegistrations)
    (fun _ => rfl) (fun one two => two.trans one) (fun _ _ _ step => ?_) folded
  obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
  rfl

/-- At Heze, a payload's builder batch of one PQ value changes the state at one request at most.

The validator batch runs first and keeps the builder registrations.

Running the builder batch again from the final state changes nothing. -/
theorem processParentPqRegistrations_builder_replay
    {state after : BeaconState preset fork} (heze : .hegota ≤ fork ∧ fork < .pq)
    (requests : ExecutionRequests preset fork) (data : Bytes32)
    (common : ∀ request ∈ (requests.builderPqRegistrations heze.1).data.toList,
      request.pqData = data)
    (computed : processParentPqRegistrations state requests = .ok after) :
    ∃ middle : BeaconState preset fork,
      (requests.validatorPqRegistrations heze.1).data.foldlM
        (processValidatorPqRegistrationRequest · heze ·) state = .ok middle ∧
      middle.builderPqRegistrations = state.builderPqRegistrations ∧
      (requests.builderPqRegistrations heze.1).data.foldlM
        (processBuilderPqRegistrationRequest · heze ·) after = .ok after ∧
      (((state.builderPqRegistrations heze).data.any (·.pqData == data)) = true →
        after = middle) ∧
      (after = middle ∨
        ∃ (before : List BuilderPQRegistrationRequest) (winner : BuilderPQRegistrationRequest)
            (later : List BuilderPQRegistrationRequest),
          (requests.builderPqRegistrations heze.1).data.toList = before ++ winner :: later ∧
          (∀ request ∈ before,
            processBuilderPqRegistrationRequest middle heze request = .ok middle) ∧
          after ≠ middle ∧
          processBuilderPqRegistrationRequest middle heze winner = .ok after ∧
          (⟨winner.builderPubkey, data⟩ : BuilderPQRegistration) ∈
            (after.builderPqRegistrations heze).data ∧
          (∀ request ∈ later,
            processBuilderPqRegistrationRequest after heze request = .ok after)) := by
  unfold processParentPqRegistrations at computed
  rw [dite_eq_left heze] at computed
  obtain ⟨middle, validated, registered⟩ := bind_ok_iff.mp computed
  have hVal := validated
  rw [← Array.foldlM_toList] at hVal registered
  have hb := validatorRegistrationBatch_keepsBuilderRegistrations hVal
  refine ⟨middle, validated, hb, ?_, ?_, ?_⟩
  · rw [← Array.foldlM_toList]
    exact foldlM_processBuilderPqRegistrationRequest_replay common registered
  · intro occupied
    rw [← hb] at occupied
    exact (foldlM_processBuilderPqRegistrationRequest_of_data_mem common occupied registered).1
  · rcases foldlM_processBuilderPqRegistrationRequest_firstChange common registered with
      ⟨stable, _⟩ |
      ⟨earlier, winner, later, order, earlierOk, different, firstOk, keyHeld, laterOk⟩
    · exact Or.inl stable
    · exact Or.inr ⟨earlier, winner, later, order, earlierOk, different, firstOk, keyHeld, laterOk⟩

end EthLib.Consensus
