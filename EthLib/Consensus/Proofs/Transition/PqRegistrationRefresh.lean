module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.MapM

/-!
# Proofs: validator PQ key refreshes are order independent

A batch of authorized refreshes of existing registrations, with fresh keys, succeeds in any order.

Every order gives one state, which holds the data of each request at its registration.

A validator can take a key once its holder refreshes to another key.

In the other order, its request is skipped, since another validator holds the key.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- A validator PQ registration request that refreshes the first registration of its validator.

The validator at `index` holds the key of the request and has not started to exit.

Its execution credentials name the source address.

The first registration of `index` is at `position`.

No registration holds the new key, the one of the validator included.

The request names no target. -/
def ValidatorPqRefreshReady (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) (position : Nat) (index : ValidatorIndex)
    (request : ValidatorPQRegistrationRequest) : Prop :=
  (∃ p : Fin state.validators.data.size,
    findValidatorByPubkey state request.validatorPubkey = some p ∧
      ofNatChecked p.val = .ok index ∧
      state.validators.data[p].exitEpoch = FAR_FUTURE_EPOCH ∧
      hasExecutionWithdrawalCredential state.validators.data[p] = true ∧
      credentialAddress state.validators.data[p].withdrawalCredentials =
        request.sourceAddress) ∧
    (state.validatorPqRegistrations heze).data.findIdx? (·.validatorIndex == index) =
      some position ∧
    (∀ entry ∈ (state.validatorPqRegistrations heze).data,
      pqKey entry.pqData ≠ pqKey request.pqData) ∧
    consolidationTarget request.pqData = none

/-- A refresh: the position it writes, its validator and its request. -/
private abbrev Refresh := Nat × ValidatorIndex × ValidatorPQRegistrationRequest

/-- A refresh, read as its position, its validator and its request, is ready. -/
private abbrev refreshReady (s : BeaconState preset fork) (forkRange : .hegota ≤ fork ∧ fork < .pq)
    (item : Refresh) : Prop :=
  ValidatorPqRefreshReady s forkRange item.1 item.2.1 item.2.2

/-- The state after a refresh: the registration at its position takes the new data. -/
private def refreshReplace (s : BeaconState preset fork)
    (forkRange : .hegota ≤ fork ∧ fork < .pq) (item : Refresh) : BeaconState preset fork :=
  { s with validatorPqRegistrations := fun _ =>
    ⟨(s.validatorPqRegistrations forkRange).data.setIfInBounds item.1
      ⟨item.2.1, item.2.2.pqData, item.2.1, item.2.2.sweepThreshold, s.slot⟩⟩ }

/-- A ready refresh writes its registration and nothing else. -/
private theorem refreshReplace_of_ready {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh}
    (h : refreshReady s forkRange item) :
    processValidatorPqRegistrationRequest s forkRange item.2.2 =
      .ok (refreshReplace s forkRange item) := by
  obtain ⟨⟨p, found, cast, live, execCred, owner⟩, selected, fresh, target⟩ := h
  simp only [Fin.getElem_fin] at live execCred owner
  rw [Array.findIdx?_eq_map_findFinIdx?_val, Option.map_eq_some_iff] at selected
  obtain ⟨position, hit, index⟩ := selected
  have unused : ((s.validatorPqRegistrations forkRange).data.any fun registration =>
      registration.validatorIndex != item.2.1 &&
        pqKey registration.pqData == pqKey item.2.2.pqData) = false := by
    rw [Bool.eq_false_iff, ← Array.any_toList]
    intro anyMatch
    obtain ⟨entry, member, same⟩ := List.any_eq_true.mp anyMatch
    exact fresh entry (by simpa using member) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2)
  have bound : item.1 < (s.validatorPqRegistrations forkRange).data.size :=
    index ▸ position.isLt
  unfold processValidatorPqRegistrationRequest validatorPqRegistration?
  simp [found, cast, liftAccessor, liftArith, Except.mapError, live, execCred, owner, target,
    unused, hit, refreshReplace, index, Array.setIfInBounds, bound, bind, Except.bind, pure]
  rfl

/-- A refresh keeps the validator of every registration. -/
private theorem indices_after_refreshReplace {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh}
    (h : refreshReady s forkRange item) :
    ((refreshReplace s forkRange item).validatorPqRegistrations forkRange).data.map
      ValidatorPQRegistration.validatorIndex =
    (s.validatorPqRegistrations forkRange).data.map ValidatorPQRegistration.validatorIndex := by
  have selected := h.2.1
  rw [Array.findIdx?_eq_some_iff_getElem] at selected
  obtain ⟨bound, selected, _⟩ := selected
  simp only [refreshReplace, Array.map_setIfInBounds]
  apply Array.ext_getElem?
  intro k
  by_cases hk : k = item.1
  · subst k
    have atIndex := beq_iff_eq.mp selected
    simp [bound, atIndex]
  · simp [Ne.symm hk]

/-- Two refreshes write different positions and carry different keys. -/
private def refreshIndependent (a b : Refresh) : Prop :=
  a.1 ≠ b.1 ∧ pqKey a.2.2.pqData ≠ pqKey b.2.2.pqData

/-- Independence is symmetric. -/
private theorem refreshIndependent_symm {a b : Refresh} (h : refreshIndependent a b) :
    refreshIndependent b a :=
  ⟨Ne.symm h.1, Ne.symm h.2⟩

/-- A refresh keeps another, independent one ready. -/
private theorem refreshReady_after_replace {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {a b : Refresh}
    (ha : refreshReady s forkRange a) (hb : refreshReady s forkRange b)
    (apart : refreshIndependent a b) :
    refreshReady (refreshReplace s forkRange a) forkRange b := by
  refine ⟨hb.1, ?_, ?_, hb.2.2.2⟩
  · have same := congrArg
      (fun indices : Array ValidatorIndex => indices.findIdx? (· == b.2.1))
      (indices_after_refreshReplace ha)
    simpa only [Array.findIdx?_map, Function.comp_def, hb.2.1] using same
  · intro entry member
    change entry ∈ (s.validatorPqRegistrations forkRange).data.setIfInBounds a.1
      ⟨a.2.1, a.2.2.pqData, a.2.1, a.2.2.sweepThreshold, s.slot⟩ at member
    rcases Array.mem_or_eq_of_mem_setIfInBounds member with old | new
    · exact hb.2.2.1 entry old
    · cases new
      exact apart.2

/-- Two independent refreshes commute. -/
private theorem refreshReplace_comm {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {a b : Refresh} (apart : refreshIndependent a b) :
    refreshReplace (refreshReplace s forkRange a) forkRange b =
      refreshReplace (refreshReplace s forkRange b) forkRange a := by
  unfold refreshReplace
  have arrays := Array.setIfInBounds_comm
    (xs := (s.validatorPqRegistrations forkRange).data)
    (a := (⟨a.2.1, a.2.2.pqData, a.2.1, a.2.2.sweepThreshold, s.slot⟩ : ValidatorPQRegistration))
    (b := (⟨b.2.1, b.2.2.pqData, b.2.1, b.2.2.sweepThreshold, s.slot⟩ : ValidatorPQRegistration))
    apart.1
  simp only [arrays]

/-- Two different refreshes of an independent batch are independent. -/
private theorem refreshIndependent_of_mem {l : List Refresh} (apart : l.Pairwise refreshIndependent)
    {x y : Refresh} (hx : x ∈ l) (hy : y ∈ l) (different : x ≠ y) : refreshIndependent x y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hx with hxa | hxl
    · rcases List.mem_cons.mp hy with hya | hyl
      · exact absurd (hxa.trans hya.symm) different
      · rw [hxa]
        exact head y hyl
    · rcases List.mem_cons.mp hy with hya | hyl
      · rw [hya]
        exact refreshIndependent_symm (head x hxl)
      · exact ih tail hxl hyl

/-- The first refresh of a ready, independent batch keeps the others ready. -/
private theorem refreshReady_tail {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh} {rest : List Refresh}
    (valid : ∀ a ∈ item :: rest, refreshReady s forkRange a)
    (apart : (item :: rest).Pairwise refreshIndependent) :
    ∀ a ∈ rest, refreshReady (refreshReplace s forkRange item) forkRange a := by
  intro a mem
  exact refreshReady_after_replace
    (valid item List.mem_cons_self) (valid a (List.mem_cons_of_mem _ mem))
    ((List.pairwise_cons.mp apart).1 a mem)

/-- The registration requests of a batch, in order. -/
private def refreshRun (forkRange : .hegota ≤ fork ∧ fork < .pq)
    (schedule : List Refresh) (s : BeaconState preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  (schedule.map fun a => a.2.2).foldlM
    (fun t request => processValidatorPqRegistrationRequest t forkRange request) s

/-- A ready first refresh succeeds with its write. -/
private theorem refreshRun_cons {s : BeaconState preset fork}
    {forkRange : .hegota ≤ fork ∧ fork < .pq} {item : Refresh} {rest : List Refresh}
    (valid : refreshReady s forkRange item) :
    refreshRun forkRange (item :: rest) s =
      refreshRun forkRange rest (refreshReplace s forkRange item) := by
  simp only [refreshRun, List.map_cons, List.foldlM, bind, Except.bind,
    refreshReplace_of_ready valid]

/-- A ready, independent batch succeeds with the writes of its refreshes, in order. -/
private theorem refreshRun_eq_foldl {forkRange : .hegota ≤ fork ∧ fork < .pq}
    (schedule : List Refresh) (s : BeaconState preset fork)
    (valid : ∀ a ∈ schedule, refreshReady s forkRange a)
    (apart : schedule.Pairwise refreshIndependent) :
    refreshRun forkRange schedule s = .ok (schedule.foldl (refreshReplace · forkRange) s) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons item rest ih =>
    rw [refreshRun_cons (valid item List.mem_cons_self), List.foldl_cons]
    exact ih _ (refreshReady_tail valid apart) (List.pairwise_cons.mp apart).2

/-- A batch of ready, independent refreshes succeeds in every order, with one state.

That state holds the data of each request at the position of its refresh. -/
theorem foldlM_processValidatorPqRegistrationRequest_perm
    (s : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    {schedule reordered : List (Nat × ValidatorIndex × ValidatorPQRegistrationRequest)}
    (perm : schedule.Perm reordered)
    (ready : ∀ a ∈ schedule, ValidatorPqRefreshReady s heze a.1 a.2.1 a.2.2)
    -- The positions are distinct, and so are the new keys.
    (distinct : schedule.Pairwise fun a b =>
      a.1 ≠ b.1 ∧ pqKey a.2.2.pqData ≠ pqKey b.2.2.pqData) :
    ∃ after : BeaconState preset fork,
      (schedule.map (·.2.2)).foldlM
          (fun t r => processValidatorPqRegistrationRequest t heze r) s = .ok after ∧
        (reordered.map (·.2.2)).foldlM
          (fun t r => processValidatorPqRegistrationRequest t heze r) s = .ok after ∧
        ∀ a ∈ schedule,
          (after.validatorPqRegistrations heze).data[a.1]? =
            some ⟨a.2.1, a.2.2.pqData, a.2.1, a.2.2.sweepThreshold, s.slot⟩ := by
  have readyRe : ∀ a ∈ reordered, refreshReady s heze a :=
    fun a mem => ready a (perm.mem_iff.mpr mem)
  have apartRe := (perm.pairwise_iff refreshIndependent_symm).mp distinct
  refine ⟨schedule.foldl (refreshReplace · heze) s, refreshRun_eq_foldl schedule s ready distinct,
    ?_, fun a mem => ?_⟩
  · -- Independent refreshes commute, so every order writes the same state.
    rw [show (reordered.map (·.2.2)).foldlM _ s = refreshRun heze reordered s from rfl,
      refreshRun_eq_foldl reordered s readyRe apartRe]
    refine congrArg Except.ok (perm.foldl_eq' (fun x hx y hy z => ?_) s).symm
    by_cases same : x = y
    · rw [same]
    · exact refreshReplace_comm (refreshIndependent_of_mem distinct hx hy same)
  · -- Each refresh writes its own position, and the others keep it.
    have inside := (Array.findIdx?_eq_some_iff_getElem.mp (ready a mem).2.1).1
    refine (foldl_pointwise (refreshReplace · heze)
      (fun t => (t.validatorPqRegistrations heze).data.size =
        (s.validatorPqRegistrations heze).data.size ∧ t.slot = s.slot)
      (fun t => (t.validatorPqRegistrations heze).data[a.1]?) Prod.fst a.1
      (fun x _ => some ⟨x.2.1, x.2.2.pqData, x.2.1, x.2.2.sweepThreshold, s.slot⟩)
      (List.pairwise_map.mpr (distinct.imp fun h => h.1))
      (fun _ _ _ kept => by simpa [refreshReplace] using kept)
      (fun _ _ _ _ other => by simp [refreshReplace, other])
      (fun x hx t kept here => ?_) ⟨rfl, rfl⟩).2.2 a mem rfl
    have bound := (Array.findIdx?_eq_some_iff_getElem.mp (ready x hx).2.1).1
    simp only [refreshReplace, here]
    -- Each refresh keeps the slot, so it writes the slot of the first state.
    rw [← kept.2]
    exact Array.getElem?_setIfInBounds_self_of_lt (by rw [kept.1, ← here]; exact bound)

/-! ## A key handed from one validator to another -/

/-- An authorized request, naming no target, whose key another validator holds keeps the state. -/
private theorem processValidatorPqRegistrationRequest_of_held {s : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest}
    {index : ValidatorIndex}
    -- The key of the request finds a validator with `index`, which passes the checks.
    (authorized : ∃ p : Fin s.validators.data.size,
      findValidatorByPubkey s request.validatorPubkey = some p ∧
        ofNatChecked p.val = .ok index ∧
        s.validators.data[p].exitEpoch = FAR_FUTURE_EPOCH ∧
        hasExecutionWithdrawalCredential s.validators.data[p] = true ∧
        credentialAddress s.validators.data[p].withdrawalCredentials = request.sourceAddress)
    -- The request names no target.
    (target : consolidationTarget request.pqData = none)
    -- A registration of the state, `entry`.
    {entry : ValidatorPQRegistration} (member : entry ∈ (s.validatorPqRegistrations heze).data)
    -- It names another validator.
    (other : entry.validatorIndex ≠ index)
    -- It has the key of the request.
    (same : pqKey entry.pqData = pqKey request.pqData) :
    -- The request keeps the state.
    processValidatorPqRegistrationRequest s heze request = .ok s := by
  obtain ⟨p, found, cast, live, execCred, owner⟩ := authorized
  simp only [Fin.getElem_fin] at live execCred owner
  have used : ((s.validatorPqRegistrations heze).data.any fun registration =>
      registration.validatorIndex != index &&
        pqKey registration.pqData == pqKey request.pqData) = true := by
    rw [← Array.any_toList]
    exact List.any_eq_true.mpr ⟨entry, by simpa using member, by simp [other, same]⟩
  unfold processValidatorPqRegistrationRequest validatorPqRegistration?
  simp [found, cast, liftAccessor, liftArith, Except.mapError, live, execCred, owner, target, used,
    bind, Except.bind, pure, Except.pure]

/-- A validator `b` takes the key that a validator `a` gives up by refreshing its registration.

Both validators have a registration, and only the one of `a` holds the key that `b` asks for.

In the other order, the request of `b` is skipped, since another validator holds its key.

Only the refresh of `a` then applies. -/
theorem processValidatorPqRegistrationRequest_handoff {s : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {release acquire : ValidatorPQRegistrationRequest}
    {a b : ValidatorIndex} {slotA slotB : Nat} (apart : a ≠ b)
    -- The request of `a` refreshes its registration with a key that no registration holds.
    (ready : ValidatorPqRefreshReady s heze slotA a release)
    -- The request of `b` passes the checks on its validator, whose registration is at `slotB`.
    (authorized : ∃ p : Fin s.validators.data.size,
      findValidatorByPubkey s acquire.validatorPubkey = some p ∧
        ofNatChecked p.val = .ok b ∧
        s.validators.data[p].exitEpoch = FAR_FUTURE_EPOCH ∧
        hasExecutionWithdrawalCredential s.validators.data[p] = true ∧
        credentialAddress s.validators.data[p].withdrawalCredentials = acquire.sourceAddress)
    -- The request of `b` names no target.
    (target : consolidationTarget acquire.pqData = none)
    (slotted : (s.validatorPqRegistrations heze).data.findIdx? (·.validatorIndex == b) =
      some slotB)
    -- The registration of `a` holds the key that `b` asks for, and no other one does.
    (held : ∀ j (inside : j < (s.validatorPqRegistrations heze).data.size),
      pqKey (s.validatorPqRegistrations heze).data[j].pqData = pqKey acquire.pqData ↔ j = slotA) :
    let refreshed : BeaconState preset fork := { s with validatorPqRegistrations := fun _ =>
      ⟨(s.validatorPqRegistrations heze).data.setIfInBounds slotA
        ⟨a, release.pqData, a, release.sweepThreshold, s.slot⟩⟩ }
    (do
      let next ← processValidatorPqRegistrationRequest s heze release
      processValidatorPqRegistrationRequest next heze acquire) =
        .ok { refreshed with validatorPqRegistrations := fun _ =>
          ⟨(refreshed.validatorPqRegistrations heze).data.setIfInBounds slotB
            ⟨b, acquire.pqData, b, acquire.sweepThreshold, s.slot⟩⟩ } ∧
    (do
      let next ← processValidatorPqRegistrationRequest s heze acquire
      processValidatorPqRegistrationRequest next heze release) = .ok refreshed := by
  intro refreshed
  have first : processValidatorPqRegistrationRequest s heze release =
      .ok (refreshReplace s heze (slotA, a, release)) :=
    refreshReplace_of_ready (item := (slotA, a, release)) ready
  -- The registration of `a` is at `slotA`, and it holds the key that `b` asks for.
  obtain ⟨bound, owner, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp ready.2.1
  have oldKey := (held slotA bound).mpr rfl
  -- Before the refresh, `a` holds that key, so the request of `b` is skipped.
  have skipped := processValidatorPqRegistrationRequest_of_held authorized target
    (Array.getElem_mem bound) (beq_iff_eq.mp owner ▸ apart) oldKey
  -- After it, no registration holds that key, and `b` keeps its registration at `slotB`.
  have readyB : ValidatorPqRefreshReady (refreshReplace s heze (slotA, a, release)) heze slotB b
      acquire := by
    refine ⟨authorized, ?_, fun entry member => ?_, target⟩
    · have same := congrArg (fun indices : Array ValidatorIndex => indices.findIdx? (· == b))
        (indices_after_refreshReplace (item := (slotA, a, release)) ready)
      simpa only [Array.findIdx?_map, Function.comp_def, slotted] using same
    · change entry ∈ (s.validatorPqRegistrations heze).data.setIfInBounds slotA
        ⟨a, release.pqData, a, release.sweepThreshold, s.slot⟩ at member
      obtain ⟨j, inside, rfl⟩ := Array.mem_iff_getElem.mp member
      have within : j < (s.validatorPqRegistrations heze).data.size := by simpa using inside
      rw [Array.getElem_setIfInBounds within]
      split
      · -- The new key of `a` is not the key of `b`, since the old one of `a` is that key.
        rename_i here
        subst here
        exact fun same => ready.2.2.1 _ (Array.getElem_mem bound) (oldKey.trans same.symm)
      · rename_i here
        exact fun same => here ((held j within).mp same).symm
  have second : processValidatorPqRegistrationRequest (refreshReplace s heze (slotA, a, release))
      heze acquire =
        .ok (refreshReplace (refreshReplace s heze (slotA, a, release)) heze (slotB, b, acquire)) :=
    refreshReplace_of_ready (item := (slotB, b, acquire)) readyB
  change (_ = Except.ok (refreshReplace (refreshReplace s heze (slotA, a, release)) heze
      (slotB, b, acquire))) ∧ (_ = Except.ok (refreshReplace s heze (slotA, a, release)))
  constructor
  · simp only [first, bind, Except.bind]
    exact second
  · simp only [skipped, bind, Except.bind]
    exact first

/-- The parent payload step gives one result whichever order fills its validator requests.

The batch must meet the conditions of the order independence above, and fit in one payload. -/
theorem processParentPqRegistrations_perm
    (s : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    {schedule reordered : List (Nat × ValidatorIndex × ValidatorPQRegistrationRequest)}
    (perm : schedule.Perm reordered)
    (ready : ∀ a ∈ schedule, ValidatorPqRefreshReady s heze a.1 a.2.1 a.2.2)
    (distinct : schedule.Pairwise fun a b =>
      a.1 ≠ b.1 ∧ pqKey a.2.2.pqData ≠ pqKey b.2.2.pqData)
    (fits : schedule.length ≤ preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat)
    (payload : ExecutionRequests preset fork) :
    processParentPqRegistrations s
        { payload with
          validatorPqRegistrations := fun _ =>
            ⟨(schedule.map (·.2.2)).toArray, by simpa using fits⟩ } =
      processParentPqRegistrations s
        { payload with
          validatorPqRegistrations := fun _ =>
            ⟨(reordered.map (·.2.2)).toArray, by simpa [perm.length_eq] using fits⟩ } := by
  obtain ⟨after, first, second, -⟩ :=
    foldlM_processValidatorPqRegistrationRequest_perm s heze perm ready distinct
  unfold processParentPqRegistrations
  simp only [dite_eq_left heze, ← Array.foldlM_toList]
  exact congrArg (fun r => r >>= fun t =>
    (payload.builderPqRegistrations heze.1).data.toList.foldlM
      (fun t r => processBuilderPqRegistrationRequest t heze r) t) (first.trans second.symm)

end EthLib.Consensus
