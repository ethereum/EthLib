module

public import EthLib.Consensus.Transition.ParentPayload
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: consolidations remove and suppress PQ registrations

From Heze, queueing a consolidation removes the PQ registration of its source validator.

It also leaves the source validator with an exit epoch below `FAR_FUTURE_EPOCH`.

No subsequent PQ registration payload can register that source validator again.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Queueing a consolidation removes the PQ registration of its source validator. -/
theorem queueConsolidation_validatorPqRegistrations {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    after.validatorPqRegistrations =
      (fun heze => ⟨(state.validatorPqRegistrations heze).data.filter
        (·.validatorIndex != sourceIndex)⟩) := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨_, hwritten⟩ := setValidator_ok run.writtenOk
  rw [ConsolidationRun.result, removeValidatorPqRegistration, hwritten]
  rfl

/-- Queueing a consolidation leaves a validator at the source index with a finite exit epoch.

Its withdrawable epoch fits below `2^64`, so its exit epoch stays below `FAR_FUTURE_EPOCH`. -/
theorem queueConsolidation_source_exitEpoch {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ v, after.validators.data[sourceIndex.toNat]? = some v ∧
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have found := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
  have bound := (addChecked_ok_iff.mp run.withdrawalOk).1
  refine ⟨{ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal },
    ?_, bound⟩
  simpa [ConsolidationRun.result, validators_removeValidatorPqRegistration] using found

/-- Replacing an entry in a list preserves a predicate held by old entries and the new entry. -/
private theorem mem_list_set_of {α : Type} {P : α → Prop} {l : List α} {i : Nat} {b : α}
    (hp : ∀ x ∈ l, P x) (hb : P b) : ∀ x ∈ l.set i b, P x := by
  intro x hx
  rw [List.mem_iff_getElem?] at hx
  obtain ⟨j, hj⟩ := hx
  rw [List.getElem?_set] at hj
  by_cases hij : i = j
  · rw [hij, ite_eq_left rfl] at hj
    split at hj
    · cases hj; exact hb
    · cases hj
  · rw [ite_eq_right hij] at hj
    exact hp x (List.mem_iff_getElem?.mpr ⟨j, hj⟩)

/-- A validator registration request never registers a validator that has started to exit. -/
theorem processValidatorPqRegistrationRequest_keeps_index_absent
    {state next : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {request : ValidatorPQRegistrationRequest} {i : ValidatorIndex} {v : Validator}
    (hv : state.validators.data[i.toNat]? = some v)
    (hexit : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (hno : ∀ r ∈ (state.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i)
    (h : processValidatorPqRegistrationRequest state heze request = .ok next) :
    (∀ r ∈ (next.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i) ∧
      next.validators = state.validators := by
  dsimp only [processValidatorPqRegistrationRequest] at h
  cases hfind : findValidatorByPubkey state request.validatorPubkey with
  | none =>
    rw [hfind] at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases h
    exact ⟨hno, rfl⟩
  | some pos =>
    rw [hfind] at h
    dsimp only at h
    cases hidx : ofNatChecked pos.val with
    | error err =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind] at h
      cases h
    | ok index =>
      rw [hidx] at h
      dsimp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure,
        Except.pure] at h
      by_cases hexitpos :
          (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = true
      · rw [hexitpos] at h
        simp only [↓reduceIte] at h
        have hidxNat : index.toNat = pos.val := (ofNatChecked_ok_iff.mp hidx).2
        have hne : index ≠ i := by
          intro same
          have hpos : pos.val = i.toNat := by rw [← hidxNat, same]
          have hv' : state.validators.data[pos.val]? = some v := by rw [hpos]; exact hv
          obtain ⟨_, hval⟩ := Array.getElem?_eq_some_iff.mp hv'
          have hval' : state.validators.data[pos] = v := hval
          have hfalse : (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = false := by
            rw [hval']
            exact Bool.eq_false_iff.mpr fun htrue => hexit (beq_iff_eq.mp htrue)
          rw [hfalse] at hexitpos
          cases hexitpos
        by_cases hcomp :
            hasExecutionWithdrawalCredential (state.validators.data[pos]) = true
        · rw [hcomp] at h
          simp only [↓reduceIte] at h
          by_cases haddr :
              (credentialAddress state.validators.data[pos].withdrawalCredentials ==
                request.sourceAddress) = true
          · rw [haddr] at h
            simp only [↓reduceIte] at h
            by_cases hany :
                ((state.validatorPqRegistrations heze).data.any fun registration =>
                  registration.validatorIndex != index &&
                    pqKey registration.pqData == pqKey request.pqData) = true
            · rw [hany] at h
              simp only [↓reduceIte] at h
              cases h
              exact ⟨hno, rfl⟩
            · have hanyF :
                  ((state.validatorPqRegistrations heze).data.any fun registration =>
                    registration.validatorIndex != index &&
                      pqKey registration.pqData == pqKey request.pqData) = false :=
                Bool.eq_false_iff.mpr hany
              rw [hanyF] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hslot :
                  (state.validatorPqRegistrations heze).data.findFinIdx?
                    (fun x => x.validatorIndex == index) with
              | none =>
                rw [hslot] at h
                dsimp only at h
                cases h
                refine ⟨fun r hr => ?_, rfl⟩
                have hr' : r ∈ (state.validatorPqRegistrations heze).data.toList ∨
                    r = (⟨index, request.pqData⟩ : ValidatorPQRegistration) := by
                  simpa only [Array.toList_push, List.mem_append, List.mem_singleton] using hr
                rcases hr' with hmem | rfl
                · exact hno r hmem
                · exact hne
              | some found =>
                rw [hslot] at h
                dsimp only at h
                cases h
                refine ⟨fun r hr => ?_, rfl⟩
                have hr' : r ∈ (state.validatorPqRegistrations heze).data.toList.set
                    found.val (⟨index, request.pqData⟩ : ValidatorPQRegistration) := by
                  simpa only [Array.toList_set] using hr
                exact mem_list_set_of (P := fun x : ValidatorPQRegistration => x.validatorIndex ≠ i)
                  hno hne r hr'
          · have haddrF :
                (credentialAddress state.validators.data[pos].withdrawalCredentials ==
                  request.sourceAddress) = false :=
              Bool.eq_false_iff.mpr haddr
            rw [haddrF] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases h
            exact ⟨hno, rfl⟩
        · have hcompF :
              hasExecutionWithdrawalCredential (state.validators.data[pos]) = false :=
            Bool.eq_false_iff.mpr hcomp
          rw [hcompF] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h
          exact ⟨hno, rfl⟩
      · have hexitF :
            (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = false :=
          Bool.eq_false_iff.mpr hexitpos
        rw [hexitF] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact ⟨hno, rfl⟩

/-- A validator registration fold never registers a validator that has started to exit. -/
private theorem fold_validators_keeps_absent {reqs : List ValidatorPQRegistrationRequest}
    {s t : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
    {i : ValidatorIndex} {v : Validator}
    (hv : s.validators.data[i.toNat]? = some v)
    (hexit : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (hno : ∀ r ∈ (s.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i)
    (h : reqs.foldlM (processValidatorPqRegistrationRequest · heze ·) s = .ok t) :
    ∀ r ∈ (t.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i := by
  induction reqs generalizing s with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact hno
  | cons head rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨mid, hstep, hrest⟩ := h
    obtain ⟨hno1, hval1⟩ :=
      processValidatorPqRegistrationRequest_keeps_index_absent hv hexit hno hstep
    exact ih (s := mid) (by rw [hval1]; exact hv) hno1 hrest

/-- A builder registration fold leaves validator registrations unchanged. -/
private theorem fold_builders_keeps_absent {heze : .hegota ≤ fork ∧ fork < .pq}
    {i : ValidatorIndex} :
    ∀ (reqs : List BuilderPQRegistrationRequest) {a b : BeaconState preset fork},
      (∀ r ∈ (a.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i) →
      reqs.foldlM (processBuilderPqRegistrationRequest · heze ·) a = .ok b →
      ∀ r ∈ (b.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i
  | [], _, _, ha, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ha
  | head :: rest, a, b, ha, h => by
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨m, hstep, hrest⟩ := h
    obtain ⟨_, hreg⟩ := processBuilderPqRegistrationRequest_eq hstep
    exact fold_builders_keeps_absent rest (by rw [hreg]; exact ha) hrest

/-- A PQ registration payload never registers a validator that has started to exit. -/
theorem processParentPqRegistrations_keeps_index_absent {state final : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {requests : ExecutionRequests preset fork}
    {i : ValidatorIndex} {v : Validator}
    (hv : state.validators.data[i.toNat]? = some v)
    (hexit : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (hno : ∀ r ∈ (state.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i)
    (h : processParentPqRegistrations state requests = .ok final) :
    ∀ r ∈ (final.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ i := by
  unfold processParentPqRegistrations at h
  rw [dite_eq_left heze] at h
  obtain ⟨mid, hval, hbld⟩ := bind_ok_iff.mp h
  rw [← Array.foldlM_toList] at hval hbld
  exact fold_builders_keeps_absent _ (fold_validators_keeps_absent hv hexit hno hval) hbld

/-- A queued consolidation removes the PQ registration of its source and suppresses re-registration.

The exit epoch stays finite when `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is nonzero.

So no later PQ registration payload can register the source validator again. -/
theorem queueConsolidation_suppresses_pq_registration
    (config : Config) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (heze : .hegota ≤ fork ∧ fork < .pq)
    (sourceIndex : ValidatorIndex) (source : Validator) (targetIndex : ValidatorIndex)
    (hdelay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0)
    {after : BeaconState preset fork}
    (hqueue : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    (∀ r ∈ (after.validatorPqRegistrations heze).data.toList, r.validatorIndex ≠ sourceIndex) ∧
    (∀ v, after.validators.data[sourceIndex.toNat]? = some v →
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) ∧
    (∀ (requests : ExecutionRequests preset fork) (final : BeaconState preset fork),
      processParentPqRegistrations after requests = .ok final →
      ∀ r ∈ (final.validatorPqRegistrations heze).data.toList,
        r.validatorIndex ≠ sourceIndex) := by
  have hreg := queueConsolidation_validatorPqRegistrations hqueue
  obtain ⟨v, hv, hbound⟩ := queueConsolidation_source_exitEpoch hqueue
  have hno : ∀ r ∈ (after.validatorPqRegistrations heze).data.toList,
      r.validatorIndex ≠ sourceIndex := by
    intro r hr
    rw [hreg] at hr
    have hr' : r ∈ (state.validatorPqRegistrations heze).data.toList.filter
        (fun x => x.validatorIndex != sourceIndex) := by
      simpa only [Array.toList_filter] using hr
    exact bne_iff_ne.mp (List.mem_filter.mp hr').2
  refine ⟨hno, fun v' hv' => ?_, fun requests final hfinal => ?_⟩
  · rw [hv] at hv'
    cases hv'
    exact hbound
  · have hd : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≠ 0 := by
      intro hz
      exact hdelay (UInt64.toNat_inj.mp (by simpa using hz))
    have hexit : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro hff
      have hffNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by
        unfold FAR_FUTURE_EPOCH
        rw [UInt64.toNat_ofNat']
      rw [hff, hffNat] at hbound
      omega
    exact processParentPqRegistrations_keeps_index_absent hv hexit hno hfinal

end EthLib.Consensus
