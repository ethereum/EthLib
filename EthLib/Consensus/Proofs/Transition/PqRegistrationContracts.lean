module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the contracts of the PQ registration requests

At Heze, a PQ registration request changes only the registrations of its kind.

It fails only when its BLS key is found at a position that no 64-bit index names.

It changes nothing unless its holder has not started to exit and sent it from its address.

The PQ key of a validator request must be new among the registrations of the other validators.

The data of a builder request must be new among all registrations of builders.

It then replaces the first registration of its holder, or joins the end.

The requests of a payload then apply in order, validators first.

[EIP-8483] defines the requests, and the overwrite of an earlier registration.

It leaves the other checks to the consensus rules, which the theorems below state.

The EIP accepts only credentials with prefix `0x02`; the consensus rule also takes `0x01`.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-8483.md#replacing-instead-of-dropping-existing-registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- A position that fits 64 bits converts to its 64-bit index, and only such a position does. -/
private theorem ofNatChecked_eq_ok_iff {n : Nat} {index : UInt64} :
    Uint64.ofNatChecked n = .ok index ↔ n < 2 ^ 64 ∧ index = n.toUInt64 := by
  rw [Uint64.ofNatChecked_ok_iff]
  constructor
  · rintro ⟨lt, rfl⟩
    exact ⟨lt, by simp⟩
  · rintro ⟨lt, rfl⟩
    exact ⟨lt, by simp [Nat.mod_eq_of_lt lt]⟩

/-- At Heze, a validator PQ registration request succeeds exactly when its key fits.

The key fits when it has no validator, or the position of its first validator fits a 64-bit index.

The request changes only the registrations of validators, and only when it counts.

It counts when that validator has not started to exit.

Its credentials must also name an execution address, and that address sent the request.

No registration of another validator may have the PQ key of the request.

The request then replaces the first registration of that validator, or joins the end. -/
theorem processValidatorPqRegistrationRequest_eq_ok_iff {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} {request : ValidatorPQRegistrationRequest} :
    processValidatorPqRegistrationRequest state heze request = .ok after ↔
      (findValidatorByPubkey state request.validatorPubkey = none → after = state) ∧
      ∀ position, findValidatorByPubkey state request.validatorPubkey = some position →
        position.val < 2 ^ 64 ∧
        let validator := state.validators.data[position]
        let index := position.val.toUInt64
        let registrations := (state.validatorPqRegistrations heze).data
        let entry : ValidatorPQRegistration :=
          ⟨index, request.pqData, index, request.sweepThreshold, state.slot⟩
        let counts := validator.exitEpoch = FAR_FUTURE_EPOCH ∧
          hasExecutionWithdrawalCredential validator = true ∧
          credentialAddress validator.withdrawalCredentials = request.sourceAddress ∧
          ∀ other ∈ registrations,
            other.validatorIndex = index ∨ pqKey other.pqData ≠ pqKey request.pqData
        (counts → after = { state with validatorPqRegistrations := fun _ =>
          ⟨match registrations.findFinIdx? (·.validatorIndex == index) with
            | some found => registrations.set found entry
            | none => registrations.push entry⟩ }) ∧
        (¬counts → after = state) := by
  unfold processValidatorPqRegistrationRequest
  cases hfind : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq, false_implies, implies_true,
      and_true, true_implies]
    exact eq_comm
  | some position =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    cases hidx : Uint64.ofNatChecked position.val with
    | error _ =>
      have big : ¬position.val < 2 ^ 64 := fun lt => by
        have := ofNatChecked_eq_ok_iff.mpr ⟨lt, rfl⟩
        rw [hidx] at this
        cases this
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, reduceCtorEq,
        big, false_and]
    | ok index =>
      obtain ⟨lt, rfl⟩ := ofNatChecked_eq_ok_iff.mp hidx
      -- The check of the key, as a statement on the registrations.
      have fresh : (∀ other ∈ (state.validatorPqRegistrations heze).data,
          other.validatorIndex = position.val.toUInt64 ∨
            pqKey other.pqData ≠ pqKey request.pqData) ↔
          ¬((state.validatorPqRegistrations heze).data.any fun registration =>
            registration.validatorIndex != position.val.toUInt64 &&
              pqKey registration.pqData == pqKey request.pqData) = true := by
        rw [Array.any_eq_true']
        simp only [not_exists, not_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
        exact forall₂_congr fun _ _ => Decidable.or_iff_not_imp_left
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
        lt, true_and, fresh]
      simp only [beq_iff_eq]
      by_cases exit : state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH <;>
        by_cases owned : hasExecutionWithdrawalCredential state.validators.data[position] = true <;>
        by_cases sent : credentialAddress state.validators.data[position].withdrawalCredentials =
          request.sourceAddress <;>
        by_cases clash : ((state.validatorPqRegistrations heze).data.any fun registration =>
          registration.validatorIndex != position.val.toUInt64 &&
            pqKey registration.pqData == pqKey request.pqData) = true <;>
        simp only [exit, owned, sent, clash, true_and, false_and, not_true_eq_false,
          not_false_eq_true, ↓reduceIte, true_implies, false_implies, and_true, Except.ok.injEq,
          Bool.false_eq_true] <;>
        exact eq_comm

/-- At Heze, a builder PQ registration request succeeds exactly when its key fits.

The key fits when it has no builder, or the position of its first builder fits a 64-bit index.

The request changes only the registrations of builders, and only when it counts.

It counts when that builder has not started to exit, and its execution address sent the request.

No registration may have the PQ data of the request.

The request then replaces the first registration of its key, or joins the end. -/
theorem processBuilderPqRegistrationRequest_eq_ok_iff {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} {request : BuilderPQRegistrationRequest} :
    processBuilderPqRegistrationRequest state heze request = .ok after ↔
      (findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) request.builderPubkey = none →
        after = state) ∧
      ∀ position, findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
          request.builderPubkey = some position →
        Fin.val position < 2 ^ 64 ∧
        let builder := (state.builders (Nat.le_trans (by decide) heze.1)).data[position]
        let registrations := (state.builderPqRegistrations heze).data
        let entry : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData, state.slot⟩
        let counts := builder.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
          builder.executionAddress = request.sourceAddress ∧
          ∀ other ∈ registrations, other.pqData ≠ request.pqData
        (counts → after = { state with builderPqRegistrations := fun _ =>
          ⟨match registrations.findFinIdx? fun (other : BuilderPQRegistration) =>
              other.builderPubkey == request.builderPubkey with
            | some found => registrations.set found entry
            | none => registrations.push entry⟩ }) ∧
        (¬counts → after = state) := by
  unfold processBuilderPqRegistrationRequest
  dsimp only
  cases hfind : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
    request.builderPubkey with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq, false_implies, implies_true,
      and_true, true_implies]
    exact eq_comm
  | some position =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    cases hidx : Uint64.ofNatChecked position.val with
    | error _ =>
      have big : ¬position.val < 2 ^ 64 := fun lt => by
        have := ofNatChecked_eq_ok_iff.mpr ⟨lt, rfl⟩
        rw [hidx] at this
        cases this
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, reduceCtorEq,
        big, false_and]
    | ok index =>
      obtain ⟨lt, rfl⟩ := ofNatChecked_eq_ok_iff.mp hidx
      -- The check of the data, as a statement on the registrations.
      have fresh : (∀ other ∈ (state.builderPqRegistrations heze).data,
          other.pqData ≠ request.pqData) ↔
          ¬((state.builderPqRegistrations heze).data.any (·.pqData == request.pqData)) = true := by
        simp only [Array.any_eq_true', beq_iff_eq, not_exists, not_and, ne_eq]
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
        lt, true_and, fresh]
      simp only [beq_iff_eq]
      generalize (state.builders (Nat.le_trans (by decide) heze.1)).data[position] = builder
      by_cases open' : builder.withdrawableEpoch = FAR_FUTURE_EPOCH <;>
        by_cases sent : builder.executionAddress = request.sourceAddress <;>
        by_cases clash : ((state.builderPqRegistrations heze).data.any
          (·.pqData == request.pqData)) = true <;>
        simp only [open', sent, clash, true_and, false_and, not_true_eq_false,
          not_false_eq_true, ↓reduceIte, true_implies, false_implies, and_true, Except.ok.injEq,
          Bool.false_eq_true] <;>
        exact eq_comm

/-- At Heze, a validator request on a state succeeds exactly when its key fits. -/
private theorem processValidatorPqRegistrationRequest_succeeds
    {heze : .hegota ≤ fork ∧ fork < .pq} {state : BeaconState preset fork}
    {request : ValidatorPQRegistrationRequest} :
    (∃ after, processValidatorPqRegistrationRequest state heze request = .ok after) ↔
      ∀ position, findValidatorByPubkey state request.validatorPubkey = some position →
        position.val < 2 ^ 64 := by
  refine ⟨fun ⟨_, step⟩ position found =>
    ((processValidatorPqRegistrationRequest_eq_ok_iff.mp step).2 position found).1, fun fits => ?_⟩
  unfold processValidatorPqRegistrationRequest
  cases hfind : findValidatorByPubkey state request.validatorPubkey with
  | none => exact ⟨_, rfl⟩
  | some position =>
    simp only [(ofNatChecked_eq_ok_iff.mpr ⟨fits position hfind, rfl⟩ :
        Uint64.ofNatChecked position.val = .ok position.val.toUInt64),
      liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- At Heze, a builder request on a state succeeds exactly when its key fits. -/
private theorem processBuilderPqRegistrationRequest_succeeds
    {heze : .hegota ≤ fork ∧ fork < .pq} {state : BeaconState preset fork}
    {request : BuilderPQRegistrationRequest} :
    (∃ after, processBuilderPqRegistrationRequest state heze request = .ok after) ↔
      ∀ position, findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
        request.builderPubkey = some position → Fin.val position < 2 ^ 64 := by
  refine ⟨fun ⟨_, step⟩ position found =>
    ((processBuilderPqRegistrationRequest_eq_ok_iff.mp step).2 position found).1, fun fits => ?_⟩
  unfold processBuilderPqRegistrationRequest
  dsimp only
  cases hfind : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
    request.builderPubkey with
  | none => exact ⟨_, rfl⟩
  | some position =>
    simp only [(ofNatChecked_eq_ok_iff.mpr ⟨fits position hfind, rfl⟩ :
        Uint64.ofNatChecked position.val = .ok position.val.toUInt64),
      liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- A fold of steps that succeed exactly on fitting inputs is the fold that skips failures. -/
private theorem foldlM_eq_ok_iff {σ α ε : Type} {holds : σ → Prop} {fits : α → Prop}
    {step : σ → α → Except ε σ}
    (succeeds : ∀ current input, holds current →
      ((∃ next, step current input = .ok next) ↔ fits input))
    (keeps : ∀ current input next, holds current → step current input = .ok next → holds next)
    (inputs : List α) {current : σ} (start : holds current) (after : σ) :
    inputs.foldlM step current = .ok after ↔ (∀ input ∈ inputs, fits input) ∧
      after = inputs.foldl (fun current input => (step current input).toOption.getD current)
        current := by
  induction inputs generalizing current with
  | nil =>
    simp only [List.foldlM_nil, List.foldl_nil, pure, Except.pure, Except.ok.injEq,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact eq_comm
  | cons input rest ih =>
    rw [List.foldlM_cons, bind_ok_iff, List.forall_mem_cons, List.foldl_cons]
    constructor
    · rintro ⟨next, first, folded⟩
      obtain ⟨later, rfl⟩ := (ih (keeps _ _ _ start first)).mp folded
      exact ⟨⟨(succeeds _ _ start).mp ⟨next, first⟩, later⟩, by simp only [first]; rfl⟩
    · rintro ⟨⟨fit, later⟩, rfl⟩
      obtain ⟨next, first⟩ := (succeeds _ _ start).mpr fit
      refine ⟨next, first, (ih (keeps _ _ _ start first)).mpr ⟨later, ?_⟩⟩
      simp only [first]
      rfl

/-- A fold of steps that keep a property, each kept back when it fails, keeps the property. -/
private theorem foldl_holds {σ α ε : Type} {holds : σ → Prop} {step : σ → α → Except ε σ}
    (keeps : ∀ current input next, holds current → step current input = .ok next → holds next)
    (inputs : List α) {current : σ} (start : holds current) :
    holds (inputs.foldl (fun current input => (step current input).toOption.getD current)
      current) := by
  induction inputs generalizing current with
  | nil => exact start
  | cons input rest ih =>
    apply ih
    show holds ((step current input).toOption.getD current)
    cases first : step current input with
    | error _ => exact start
    | ok next => exact keeps _ _ _ start first

/-- At Heze, the PQ registration requests of a payload, as a whole.

They succeed exactly when the key of each request fits, as for one request.

The validator requests then apply in order, each by its rule, and the builder requests after. -/
theorem processParentPqRegistrations_eq_ok_iff (heze : .hegota ≤ fork ∧ fork < .pq)
    {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork} :
    processParentPqRegistrations state requests = .ok after ↔
      (∀ request ∈ (requests.validatorPqRegistrations heze.1).data, ∀ position,
        findValidatorByPubkey state request.validatorPubkey = some position →
          position.val < 2 ^ 64) ∧
        (∀ request ∈ (requests.builderPqRegistrations heze.1).data, ∀ position,
          findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) request.builderPubkey =
            some position → Fin.val position < 2 ^ 64) ∧
        after = (requests.builderPqRegistrations heze.1).data.foldl
          (fun current request =>
            ((processBuilderPqRegistrationRequest current heze request).toOption).getD current)
          ((requests.validatorPqRegistrations heze.1).data.foldl
            (fun current request =>
              ((processValidatorPqRegistrationRequest current heze request).toOption).getD
                current)
            state) := by
  unfold processParentPqRegistrations
  rw [dite_eq_left_of_eq_true (eq_true heze), bind_ok_iff]
  simp only [← Array.foldlM_toList, ← Array.foldl_toList, Array.mem_def]
  -- The requests write only the registrations, so they read the registry of the state.
  let holds := fun current : BeaconState preset fork =>
    ∃ (validators : During .hegota .pq fork ValidatorPQRegistrations)
      (builders : During .hegota .pq fork BuilderPQRegistrations),
      current = { state with
        validatorPqRegistrations := validators
        builderPqRegistrations := builders }
  have start : holds state := ⟨_, _, rfl⟩
  have validatorsKeep : ∀ current request next, holds current →
      processValidatorPqRegistrationRequest current heze request = .ok next → holds next := by
    rintro _ request next ⟨validators, builders, rfl⟩ step
    have spec := processValidatorPqRegistrationRequest_eq_ok_iff.mp step
    cases found : findValidatorByPubkey state request.validatorPubkey with
    | none => exact ⟨validators, builders, spec.1 found⟩
    | some position =>
      obtain ⟨written, unchanged⟩ := (spec.2 position found).2
      exact (Classical.em _).elim (fun counts => ⟨_, builders, written counts⟩)
        fun counts => ⟨validators, builders, unchanged counts⟩
  have buildersKeep : ∀ current request next, holds current →
      processBuilderPqRegistrationRequest current heze request = .ok next → holds next := by
    rintro _ request next ⟨validators, builders, rfl⟩ step
    have spec := processBuilderPqRegistrationRequest_eq_ok_iff.mp step
    cases found : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
      request.builderPubkey with
    | none => exact ⟨validators, builders, spec.1 found⟩
    | some position =>
      obtain ⟨written, unchanged⟩ := (spec.2 position found).2
      exact (Classical.em _).elim (fun counts => ⟨validators, _, written counts⟩)
        fun counts => ⟨validators, builders, unchanged counts⟩
  have validators := foldlM_eq_ok_iff (step := (processValidatorPqRegistrationRequest · heze ·))
    (fits := fun request => ∀ position,
      findValidatorByPubkey state request.validatorPubkey = some position → position.val < 2 ^ 64)
    (fun _ _ ⟨_, _, same⟩ => by subst same; exact processValidatorPqRegistrationRequest_succeeds)
    validatorsKeep (requests.validatorPqRegistrations heze.1).data.toList start
  have middle := foldl_holds validatorsKeep (requests.validatorPqRegistrations heze.1).data.toList
    start
  have builders := foldlM_eq_ok_iff (step := (processBuilderPqRegistrationRequest · heze ·))
    (fits := fun request => ∀ position, findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
      request.builderPubkey = some position → Fin.val position < 2 ^ 64)
    (fun _ _ ⟨_, _, same⟩ => by subst same; exact processBuilderPqRegistrationRequest_succeeds)
    buildersKeep (requests.builderPqRegistrations heze.1).data.toList middle
  constructor
  · rintro ⟨_, first, second⟩
    obtain ⟨validatorsFit, rfl⟩ := (validators _).mp first
    obtain ⟨buildersFit, rfl⟩ := (builders _).mp second
    exact ⟨validatorsFit, buildersFit, rfl⟩
  · rintro ⟨validatorsFit, buildersFit, rfl⟩
    exact ⟨_, (validators _).mpr ⟨validatorsFit, rfl⟩, (builders _).mpr ⟨buildersFit, rfl⟩⟩

/-- Before Heze, the PQ registration requests of a payload change nothing. -/
theorem processParentPqRegistrations_of_lt_hegota (early : fork < .hegota)
    (state : BeaconState preset fork) (requests : ExecutionRequests preset fork) :
    processParentPqRegistrations state requests = .ok state := by
  have notHeze : ¬(Fork.hegota ≤ fork ∧ fork < .pq) :=
    fun heze => absurd heze.1 (Nat.not_le_of_lt early)
  simp only [processParentPqRegistrations, notHeze, ↓reduceDIte]
  rfl

end EthLib.Consensus
