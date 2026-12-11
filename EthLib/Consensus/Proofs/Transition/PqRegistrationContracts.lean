module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the contracts of the PQ registration requests

At Heze, a PQ registration request changes only the registrations of its kind.

Each one is a pure rule on that list, which reads the registry and the request.

The requests of a payload are then two left folds of these rules.

They fail only when a key is found at a position that no 64-bit index names.

[EIP-8483] adds these requests.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-8483.md#replacing-instead-of-dropping-existing-registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- At Heze, the registrations of validators after one request, when the key has a 64-bit index.

The request names the first validator with its key, if any.

It counts only if that validator has not started to exit.

Its credentials must name an execution address, and that address sent the request.

No registration of another validator may have the key of the request.

The request then replaces the registration of that validator, or joins the end. -/
def validatorPqRegistrationsAfter (state : BeaconState preset fork)
    (registrations : Array ValidatorPQRegistration) (request : ValidatorPQRegistrationRequest) :
    Array ValidatorPQRegistration :=
  match findValidatorByPubkey state request.validatorPubkey with
  | none => registrations
  | some position =>
    let validator := state.validators.data[position]
    let index := position.val.toUInt64
    let registration : ValidatorPQRegistration := ⟨index, request.pqData⟩
    if validator.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential validator ∧
        credentialAddress validator.withdrawalCredentials = request.sourceAddress ∧
        !registrations.any (fun other => other.validatorIndex != index &&
          pqKey other.pqData == pqKey request.pqData) then
      match registrations.findFinIdx? (·.validatorIndex == index) with
      | some found => registrations.set found registration
      | none => registrations.push registration
    else registrations

/-- At Heze, the registrations of builders after one request.

The request names the first builder with its key, if any.

It counts only if that builder has not started to exit, and its execution address sent it.

No registration may have the PQ data of the request.

The request then replaces the registration of its key, or joins the end. -/
def builderPqRegistrationsAfter (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (registrations : Array BuilderPQRegistration) (request : BuilderPQRegistrationRequest) :
    Array BuilderPQRegistration :=
  match findBuilderByPubkey state gloas request.builderPubkey with
  | none => registrations
  | some position =>
    let builder := (state.builders gloas).data[position]
    let registration : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData⟩
    if builder.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
        builder.executionAddress = request.sourceAddress ∧
        !registrations.any (·.pqData == request.pqData) then
      match registrations.findFinIdx? (·.builderPubkey == request.builderPubkey) with
      | some found => registrations.set found registration
      | none => registrations.push registration
    else registrations

/-- A position that fits 64 bits converts to its 64-bit index, and only such a position does. -/
private theorem ofNatChecked_eq_ok_iff {n : Nat} {index : UInt64} :
    Uint64.ofNatChecked n = .ok index ↔ n < 2 ^ 64 ∧ index = n.toUInt64 := by
  rw [Uint64.ofNatChecked_ok_iff]
  constructor
  · rintro ⟨lt, rfl⟩
    exact ⟨lt, by simp⟩
  · rintro ⟨lt, rfl⟩
    exact ⟨lt, by simp [Nat.mod_eq_of_lt lt]⟩

/-- Writing the registrations of validators under a condition writes one of the two branches. -/
private theorem validatorPqRegistrations_ite {state : BeaconState preset fork} {c : Prop}
    [Decidable c] {a b : Array ValidatorPQRegistration} :
    ({ state with validatorPqRegistrations := fun _ => ⟨if c then a else b⟩ } :
      BeaconState preset fork) =
      if c then { state with validatorPqRegistrations := fun _ => ⟨a⟩ }
      else { state with validatorPqRegistrations := fun _ => ⟨b⟩ } := by
  split <;> rfl

/-- At Heze, a validator PQ registration request succeeds exactly when its key fits.

The key fits when it has no validator, or the position of its validator fits a 64-bit index.

Only the registrations of validators change, by the rule of one request. -/
theorem processValidatorPqRegistrationRequest_eq_ok_iff {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} {request : ValidatorPQRegistrationRequest} :
    processValidatorPqRegistrationRequest state heze request = .ok after ↔
      (∀ position, findValidatorByPubkey state request.validatorPubkey = some position →
        position.val < 2 ^ 64) ∧
        after = { state with validatorPqRegistrations := fun _ =>
          ⟨validatorPqRegistrationsAfter state (state.validatorPqRegistrations heze).data
            request⟩ } := by
  unfold processValidatorPqRegistrationRequest validatorPqRegistrationsAfter
  cases hfind : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq, false_implies, implies_true,
      true_and]
    exact ⟨fun h => h ▸ rfl, fun h => h ▸ rfl⟩
  | some position =>
    simp only [Option.some.injEq, forall_eq']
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
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
        lt, true_and]
      rw [validatorPqRegistrations_ite]
      simp only [beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      by_cases exit : state.validators.data[position].exitEpoch = FAR_FUTURE_EPOCH <;>
        by_cases owned : hasExecutionWithdrawalCredential state.validators.data[position] = true <;>
        by_cases sent : credentialAddress state.validators.data[position].withdrawalCredentials =
          request.sourceAddress <;>
        by_cases clash : ((state.validatorPqRegistrations heze).data.any fun registration =>
          registration.validatorIndex != position.val.toUInt64 &&
            pqKey registration.pqData == pqKey request.pqData) = true <;>
        simp only [exit, owned, sent, clash, true_and, false_and, not_true_eq_false, ↓reduceIte] <;>
        exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩

/-- Writing the registrations of builders under a condition writes one of the two branches. -/
private theorem builderPqRegistrations_ite {state : BeaconState preset fork} {c : Prop}
    [Decidable c] {a b : Array BuilderPQRegistration} :
    ({ state with builderPqRegistrations := fun _ => ⟨if c then a else b⟩ } :
      BeaconState preset fork) =
      if c then { state with builderPqRegistrations := fun _ => ⟨a⟩ }
      else { state with builderPqRegistrations := fun _ => ⟨b⟩ } := by
  split <;> rfl

/-- At Heze, a builder PQ registration request succeeds exactly when its key fits.

The key fits when it has no builder, or the position of its builder fits a 64-bit index.

Only the registrations of builders change, by the rule of one request. -/
theorem processBuilderPqRegistrationRequest_eq_ok_iff {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} {request : BuilderPQRegistrationRequest} :
    processBuilderPqRegistrationRequest state heze request = .ok after ↔
      (∀ position, findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
          request.builderPubkey = some position → Fin.val position < 2 ^ 64) ∧
        after = { state with builderPqRegistrations := fun _ =>
          ⟨builderPqRegistrationsAfter state (Nat.le_trans (by decide) heze.1)
            (state.builderPqRegistrations heze).data request⟩ } := by
  unfold processBuilderPqRegistrationRequest builderPqRegistrationsAfter
  dsimp only
  cases hfind : findBuilderByPubkey state (Nat.le_trans (by decide) heze.1)
    request.builderPubkey with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq, false_implies, implies_true,
      true_and]
    exact ⟨fun h => h ▸ rfl, fun h => h ▸ rfl⟩
  | some position =>
    simp only [Option.some.injEq, forall_eq']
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
      simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure, Except.pure,
        lt, true_and]
      rw [builderPqRegistrations_ite]
      simp only [beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      generalize (state.builders (Nat.le_trans (by decide) heze.1)).data[position] = builder
      by_cases open' : builder.withdrawableEpoch = FAR_FUTURE_EPOCH <;>
        by_cases sent : builder.executionAddress = request.sourceAddress <;>
        by_cases clash : ((state.builderPqRegistrations heze).data.any
          (·.pqData == request.pqData)) = true <;>
        simp only [open', sent, clash, true_and, false_and, not_true_eq_false, ↓reduceIte] <;>
        exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩

/-- Writing the registrations of validators keeps the rule of a validator request. -/
private theorem validatorPqRegistrationsAfter_with {state : BeaconState preset fork}
    {written : During .hegota .pq fork ValidatorPQRegistrations}
    {registrations : Array ValidatorPQRegistration} {request : ValidatorPQRegistrationRequest} :
    validatorPqRegistrationsAfter { state with validatorPqRegistrations := written }
        registrations request =
      validatorPqRegistrationsAfter state registrations request := by
  unfold validatorPqRegistrationsAfter
  -- The two searches agree, so both sides take the same branch.
  split
  next first =>
    split
    next => rfl
    next _ second => cases first.symm.trans second
  next _ first =>
    split
    next second => cases first.symm.trans second
    next _ second =>
      cases Option.some.inj (first.symm.trans second)
      rfl

/-- Writing the registrations of builders keeps the rule of a builder request. -/
private theorem builderPqRegistrationsAfter_with {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {written : During .hegota .pq fork BuilderPQRegistrations}
    {registrations : Array BuilderPQRegistration} {request : BuilderPQRegistrationRequest} :
    builderPqRegistrationsAfter { state with builderPqRegistrations := written } gloas
        registrations request =
      builderPqRegistrationsAfter state gloas registrations request := by
  unfold builderPqRegistrationsAfter
  -- The two searches agree, so both sides take the same branch.
  split
  next first =>
    rw [show findBuilderByPubkey state gloas request.builderPubkey = none from first]
  next position first =>
    rw [show findBuilderByPubkey state gloas request.builderPubkey = some position from first]

/-- Writing the registrations of validators keeps the rule of a builder request. -/
private theorem builderPqRegistrationsAfter_with_validators {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {written : During .hegota .pq fork ValidatorPQRegistrations}
    {registrations : Array BuilderPQRegistration} {request : BuilderPQRegistrationRequest} :
    builderPqRegistrationsAfter { state with validatorPqRegistrations := written } gloas
        registrations request =
      builderPqRegistrationsAfter state gloas registrations request := by
  unfold builderPqRegistrationsAfter
  -- The two searches agree, so both sides take the same branch.
  split
  next first =>
    rw [show findBuilderByPubkey state gloas request.builderPubkey = none from first]
  next position first =>
    rw [show findBuilderByPubkey state gloas request.builderPubkey = some position from first]

/-- The validator requests, folded from registrations written into a state, follow the rule. -/
private theorem foldlM_validatorPqRegistrations {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} (registrations : Array ValidatorPQRegistration)
    (requests : List ValidatorPQRegistrationRequest) :
    requests.foldlM (processValidatorPqRegistrationRequest · heze ·)
        { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ } = .ok after ↔
      (∀ request ∈ requests, ∀ position,
        findValidatorByPubkey state request.validatorPubkey = some position →
          position.val < 2 ^ 64) ∧
        after = { state with validatorPqRegistrations := fun _ =>
          ⟨requests.foldl (validatorPqRegistrationsAfter state) registrations⟩ } := by
  induction requests generalizing registrations with
  | nil =>
    simp only [List.foldlM_nil, List.foldl_nil, pure, Except.pure, Except.ok.injEq,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact eq_comm
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff, List.forall_mem_cons]
    -- The first request reads the registry of the state, which the writes keep.
    have same := congrArg (fun registrations => { state with validatorPqRegistrations := fun _ =>
        ⟨rest.foldl (validatorPqRegistrationsAfter state) registrations⟩ })
      (validatorPqRegistrationsAfter_with (state := state) (written := fun _ => ⟨registrations⟩)
        (registrations := registrations) (request := request))
    constructor
    · rintro ⟨_, step, folded⟩
      obtain ⟨fits, rfl⟩ := processValidatorPqRegistrationRequest_eq_ok_iff.mp step
      obtain ⟨later, rfl⟩ := (ih _).mp folded
      exact ⟨⟨fits, later⟩, same⟩
    · rintro ⟨⟨fits, later⟩, rfl⟩
      exact ⟨_, processValidatorPqRegistrationRequest_eq_ok_iff.mpr ⟨fits, rfl⟩,
        (ih _).mpr ⟨later, same.symm⟩⟩

/-- The builder requests, folded from registrations written into a state, follow the rule. -/
private theorem foldlM_builderPqRegistrations {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} (registrations : Array BuilderPQRegistration)
    (requests : List BuilderPQRegistrationRequest) :
    requests.foldlM (processBuilderPqRegistrationRequest · heze ·)
        { state with builderPqRegistrations := fun _ => ⟨registrations⟩ } = .ok after ↔
      (∀ request ∈ requests, ∀ position,
        findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) request.builderPubkey =
          some position → Fin.val position < 2 ^ 64) ∧
        after = { state with builderPqRegistrations := fun _ =>
          ⟨requests.foldl (builderPqRegistrationsAfter state (Nat.le_trans (by decide) heze.1))
            registrations⟩ } := by
  induction requests generalizing registrations with
  | nil =>
    simp only [List.foldlM_nil, List.foldl_nil, pure, Except.pure, Except.ok.injEq,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact eq_comm
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff, List.forall_mem_cons]
    -- The first request reads the builders of the state, which the writes keep.
    have same := congrArg (fun registrations => { state with builderPqRegistrations := fun _ =>
        ⟨rest.foldl (builderPqRegistrationsAfter state (Nat.le_trans (by decide) heze.1))
          registrations⟩ })
      (builderPqRegistrationsAfter_with (state := state) (gloas := Nat.le_trans (by decide) heze.1)
        (written := fun _ => ⟨registrations⟩)
        (registrations := registrations) (request := request))
    constructor
    · rintro ⟨_, step, folded⟩
      obtain ⟨fits, rfl⟩ := processBuilderPqRegistrationRequest_eq_ok_iff.mp step
      obtain ⟨later, rfl⟩ := (ih _).mp folded
      exact ⟨⟨fits, later⟩, same⟩
    · rintro ⟨⟨fits, later⟩, rfl⟩
      exact ⟨_, processBuilderPqRegistrationRequest_eq_ok_iff.mpr ⟨fits, rfl⟩,
        (ih _).mpr ⟨later, same.symm⟩⟩

/-- At Heze, the PQ registration requests of a payload, as a whole.

They succeed exactly when the key of each request fits, as for one request.

The registrations of validators then fold the validator requests in order, from those before.

The registrations of builders are the fold of the builder requests, in the same way.

Every other field of the state stays. -/
theorem processParentPqRegistrations_eq_ok_iff (heze : .hegota ≤ fork ∧ fork < .pq)
    {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork} :
    processParentPqRegistrations state requests = .ok after ↔
      (∀ request ∈ (requests.validatorPqRegistrations heze.1).data, ∀ position,
        findValidatorByPubkey state request.validatorPubkey = some position →
          position.val < 2 ^ 64) ∧
        (∀ request ∈ (requests.builderPqRegistrations heze.1).data, ∀ position,
          findBuilderByPubkey state (Nat.le_trans (by decide) heze.1) request.builderPubkey =
            some position → Fin.val position < 2 ^ 64) ∧
        after = { state with
          validatorPqRegistrations := fun _ =>
            ⟨(requests.validatorPqRegistrations heze.1).data.foldl
              (validatorPqRegistrationsAfter state) (state.validatorPqRegistrations heze).data⟩
          builderPqRegistrations := fun _ =>
            ⟨(requests.builderPqRegistrations heze.1).data.foldl
              (builderPqRegistrationsAfter state (Nat.le_trans (by decide) heze.1))
              (state.builderPqRegistrations heze).data⟩ } := by
  unfold processParentPqRegistrations
  rw [dite_eq_left_of_eq_true (eq_true heze), bind_ok_iff]
  simp only [← Array.foldlM_toList, ← Array.foldl_toList, Array.mem_def]
  -- The builder requests read the builders of the state, which the validator requests keep.
  have reads (written : During .hegota .pq fork ValidatorPQRegistrations) :
      builderPqRegistrationsAfter { state with validatorPqRegistrations := written }
          (Nat.le_trans (by decide) heze.1) =
        builderPqRegistrationsAfter state (Nat.le_trans (by decide) heze.1) :=
    funext fun _ => funext fun _ => builderPqRegistrationsAfter_with_validators
  -- The state after the validator requests and the state after both, by the two folds.
  let validators := (requests.validatorPqRegistrations heze.1).data.toList.foldl
    (validatorPqRegistrationsAfter state) (state.validatorPqRegistrations heze).data
  let middle := { state with validatorPqRegistrations := fun _ => ⟨validators⟩ }
  have folded := congrArg (fun rule => { middle with builderPqRegistrations := fun _ =>
    ⟨(requests.builderPqRegistrations heze.1).data.toList.foldl rule
      (state.builderPqRegistrations heze).data⟩ }) (reads fun _ => ⟨validators⟩)
  constructor
  · rintro ⟨_, first, second⟩
    obtain ⟨validatorsFit, rfl⟩ := (foldlM_validatorPqRegistrations (state := state)
      (state.validatorPqRegistrations heze).data _).mp first
    obtain ⟨buildersFit, rfl⟩ := (foldlM_builderPqRegistrations (state := middle)
      (state.builderPqRegistrations heze).data _).mp second
    exact ⟨validatorsFit, buildersFit, folded⟩
  · rintro ⟨validatorsFit, buildersFit, rfl⟩
    exact ⟨_, (foldlM_validatorPqRegistrations (state := state)
      (state.validatorPqRegistrations heze).data _).mpr ⟨validatorsFit, rfl⟩,
      (foldlM_builderPqRegistrations (state := middle)
        (state.builderPqRegistrations heze).data _).mpr ⟨buildersFit, folded.symm⟩⟩

/-- Before Heze, the PQ registration requests of a payload change nothing. -/
theorem processParentPqRegistrations_of_lt_hegota (early : fork < .hegota)
    (state : BeaconState preset fork) (requests : ExecutionRequests preset fork) :
    processParentPqRegistrations state requests = .ok state := by
  have notHeze : ¬(Fork.hegota ≤ fork ∧ fork < .pq) :=
    fun heze => absurd heze.1 (Nat.not_le_of_lt early)
  simp only [processParentPqRegistrations, notHeze, ↓reduceDIte]
  rfl

end EthLib.Consensus
