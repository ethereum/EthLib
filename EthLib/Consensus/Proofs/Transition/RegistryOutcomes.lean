module

public import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the outcome of each validator in the Electra registry updates

From Electra, the registry updates are one pass over the validators, as [EIP-7251] specifies.

Each validator joins the activation queue, starts to exit, is activated, or stays the same.

It stays the same when no check passes, or when its exit had started before its ejection.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

namespace ElectraRegistry

variable {s t : BeaconState preset fork}

/-- The five outcomes of the Electra registry updates for one validator, in the order of the checks.

The tests read the record, the epoch and the finalized checkpoint before the updates.

The epoch given is the activation epoch of the pass.

Two outcomes leave the record unchanged.

The checks are those of Electra, so the outcomes describe no earlier fork. -/
def Outcome (config : Config) (s : BeaconState preset fork) (A : Epoch) (v w : Validator) : Prop :=
  -- It joins the activation queue at the next epoch.
  (isEligibleForActivationQueue preset fork v = true ∧
    ∃ e1, addChecked (getCurrentEpoch s) 1 = .ok e1 ∧
      w = { v with activationEligibilityEpoch := e1 }) ∨
  -- It is active at or below the ejection balance, but its exit has started, so it stays.
  (isEligibleForActivationQueue preset fork v = false ∧
    isActiveValidator v (getCurrentEpoch s) = true ∧
    v.effectiveBalance ≤ config.EJECTION_BALANCE ∧
    v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w = v) ∨
  -- It is active at or below the ejection balance and starts to exit.
  --
  -- Its exit epoch is no earlier than the given activation epoch, and it withdraws a delay later.
  --
  -- The exit queue may already reach past it, from exits before or during the pass.
  (isEligibleForActivationQueue preset fork v = false ∧
    isActiveValidator v (getCurrentEpoch s) = true ∧
    v.effectiveBalance ≤ config.EJECTION_BALANCE ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧
    ∃ x y, w = { v with exitEpoch := x, withdrawableEpoch := y } ∧
      addChecked x config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok y ∧ A ≤ x) ∨
  -- It is eligible for activation and is activated at the given epoch.
  --
  -- The ejection test fails, as in the order of the checks, though eligibility implies it.
  (isEligibleForActivationQueue preset fork v = false ∧
    ¬(isActiveValidator v (getCurrentEpoch s) = true ∧
      v.effectiveBalance ≤ config.EJECTION_BALANCE) ∧
    isEligibleForActivation s v = true ∧
    w = { v with activationEpoch := A }) ∨
  -- No check passes, and it stays.
  (isEligibleForActivationQueue preset fork v = false ∧
    ¬(isActiveValidator v (getCurrentEpoch s) = true ∧
      v.effectiveBalance ≤ config.EJECTION_BALANCE) ∧
    isEligibleForActivation s v = false ∧ w = v)

/-- A write at one position puts its record there and keeps every other record. -/
private theorem setAt_transport {i : Nat} {w : Validator}
    (set : s.setValidatorAt i w = .ok t) :
    t.validators.data[i]? = some w ∧
      ∀ j, j ≠ i → ∀ u, s.validators.data[j]? = some u →
        t.validators.data[j]? = some u := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨?_, ?_⟩
  · simp [BeaconState.putValidator, RootedForkList.data_set]
  · intro j distinct u read
    simpa [BeaconState.putValidator, RootedForkList.data_set,
      Array.getElem?_set_ne _ (Ne.symm distinct)] using read

/-- An exit keeps a record whose exit has started, and otherwise gives it a late exit epoch. -/
private theorem exit_transport {idx : ValidatorIndex}
    -- Starting the exit of the validator index takes `s` to `t`.
    (ok : initiateValidatorExit config s idx = .ok t) :
    -- The index reads a validator `v` in `s`.
    ∃ v, s.validators.data[idx.toNat]? = some v ∧
      -- Either its exit epoch is set and the state stays.
      ((v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ t = s) ∨
        -- Or its exit epoch is unset and it gets an exit epoch `x` and a withdrawable epoch `y`.
        (v.exitEpoch = FAR_FUTURE_EPOCH ∧ ∃ x y,
          t.validators.data[idx.toNat]? =
            some { v with exitEpoch := x, withdrawableEpoch := y } ∧
          -- The epoch `y` is `x` plus the withdrawal delay, with no overflow.
          addChecked x config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok y ∧
          -- The epoch `x` is after the current epoch plus the seed lookahead.
          (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < x.toNat)) ∧
      -- Every other record stays.
      ∀ j, j ≠ idx.toNat → ∀ u, s.validators.data[j]? = some u →
        t.validators.data[j]? = some u := by
  obtain ⟨v, found, exits⟩ := initiateValidatorExit_ok ok
  have read : s.validators.data[idx.toNat]? = some v :=
    getValidatorAt_eq_ok_iff.mp (by rwa [← getValidator_eq_getValidatorAt])
  rcases exits with ⟨started, rfl⟩ | ⟨far, queued, x, y, queue, summed, written⟩
  · exact ⟨v, read, .inl ⟨started, rfl⟩, fun _ _ _ h => h⟩
  · have validators := (exitEpochAndUpdateChurnAtFork_validators queue).1
    rw [setValidator_eq_setValidatorAt] at written
    obtain ⟨atIdx, others⟩ := setAt_transport written
    refine ⟨v, read, .inr ⟨far, x, y, atIdx, summed, exitEpochAndUpdateChurnAtFork_lt queue⟩, ?_⟩
    intro j distinct u readU
    apply others j distinct
    rw [validators]
    exact readU

/-- One step of the Electra pass keeps every other record and gives one outcome at its own. -/
private theorem step_cases {A : Epoch} {i : Nat}
    (first : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok A)
    (ok : updateRegistryEntryElectra config A s i = .ok t) :
    (∀ j, j ≠ i → ∀ u, s.validators.data[j]? = some u →
        t.validators.data[j]? = some u) ∧
      ∀ v, s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ Outcome config s A v w := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  have read : s.validators.data[i]? = some v := getValidatorAt_eq_ok_iff.mp found
  have unique : ∀ u, s.validators.data[i]? = some u → u = v :=
    fun u h => Option.some.inj (h.symm.trans read)
  split at ok
  · rename_i queued
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨e1, summed, set⟩ := ok
    obtain ⟨atIdx, others⟩ := setAt_transport set
    refine ⟨others, fun u hu => ?_⟩
    rw [unique u hu]
    exact ⟨{ v with activationEligibilityEpoch := e1 }, atIdx,
      .inl ⟨queued, e1, mapError_ok_iff.mp summed, rfl⟩⟩
  split at ok
  · rename_i notQueued eject
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨idx, converted, exited⟩ := ok
    have idxEq : idx.toNat = i :=
      (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    obtain ⟨v', read', exits, others⟩ := exit_transport exited
    have vEq : v' = v := by
      have h : s.validators.data[i]? = some v' := idxEq ▸ read'
      exact Option.some.inj (h.symm.trans read)
    rw [vEq] at exits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eject
    have notQ : isEligibleForActivationQueue preset fork v = false :=
      Bool.eq_false_iff.mpr notQueued
    refine ⟨fun j hj u hu => others j (by rw [idxEq]; exact hj) u hu, fun u hu => ?_⟩
    rw [unique u hu]
    rcases exits with ⟨started, rfl⟩ | ⟨far, x, y, atIdx, summed, late⟩
    · exact ⟨v, read, .inr (.inl ⟨notQ, eject.1, eject.2, started, rfl⟩)⟩
    · -- The activation epoch is the current epoch plus one plus the seed lookahead.
      have exact := (computeActivationExitEpoch_ok_iff.mp first).2
      exact ⟨{ v with exitEpoch := x, withdrawableEpoch := y }, idxEq ▸ atIdx,
        .inr (.inr (.inl ⟨notQ, eject.1, eject.2, far, x, y, rfl, summed,
          UInt64.le_iff_toNat_le.mpr (by omega)⟩))⟩
  split at ok
  · rename_i notQueued notEject eligible
    obtain ⟨atIdx, others⟩ := setAt_transport (liftAccessor_ok.mp ok)
    refine ⟨others, fun u hu => ?_⟩
    rw [unique u hu]
    exact ⟨{ v with activationEpoch := A }, atIdx, .inr (.inr (.inr (.inl
      ⟨Bool.eq_false_iff.mpr notQueued, fun h => notEject (by simp [h.1, h.2]),
        eligible, rfl⟩)))⟩
  · rename_i notQueued notEject notEligible
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    refine ⟨fun _ _ _ h => h, fun u hu => ?_⟩
    rw [unique u hu]
    exact ⟨v, read, .inr (.inr (.inr (.inr
      ⟨Bool.eq_false_iff.mpr notQueued, fun h => notEject (by simp [h.1, h.2]),
        Bool.eq_false_iff.mpr notEligible, rfl⟩)))⟩

/-- An outcome read after steps of the pass holds as read before them. -/
private theorem outcome_transport {m : BeaconState preset fork} (frame : MutatorFrame s m)
    {A : Epoch} {v w : Validator} (h : Outcome config m A v w) :
    Outcome config s A v w := by
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by
    simp only [getCurrentEpoch, frame.slot]
  have elig : isEligibleForActivation m v = isEligibleForActivation s v := by
    simp only [isEligibleForActivation, frame.finalized]
  rcases h with ⟨hq, e1, summed, rfl⟩ | ⟨hq, ha, hl, hx, rfl⟩ |
    ⟨hq, ha, hl, hx, x, y, rfl, summed, late⟩ | ⟨hq, hne, ha, rfl⟩ | ⟨hq, hne, ha, rfl⟩
  · exact .inl ⟨hq, e1, epoch ▸ summed, rfl⟩
  · exact .inr (.inl ⟨hq, epoch ▸ ha, hl, hx, rfl⟩)
  · exact .inr (.inr (.inl ⟨hq, epoch ▸ ha, hl, hx, x, y, rfl, summed, late⟩))
  · exact .inr (.inr (.inr (.inl
      ⟨hq, fun h => hne ⟨epoch ▸ h.1, h.2⟩, elig ▸ ha, rfl⟩)))
  · exact .inr (.inr (.inr (.inr
      ⟨hq, fun h => hne ⟨epoch ▸ h.1, h.2⟩, elig ▸ ha, rfl⟩)))

/-- The first `k` steps of the pass give an outcome at each of the first `k` positions. -/
private theorem fold_cases {A : Epoch}
    -- The activation epoch of the pass is `A`.
    (first : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok A) :
    -- For a count `k` and a state `u`, the first `k` steps take `s` to `u`.
    ∀ (k : Nat) {u : BeaconState preset fork},
    (List.range k).foldlM (updateRegistryEntryElectra config A) s = .ok u →
    -- The steps form a mutator frame.
    MutatorFrame s u ∧
      -- Each record below `k` has one of the outcomes of the pass.
      (∀ j, j < k → ∀ v, s.validators.data[j]? = some v →
        ∃ w, u.validators.data[j]? = some w ∧ Outcome config s A v w) ∧
      -- Every record from `k` on stays.
      (∀ j, k ≤ j → ∀ v, s.validators.data[j]? = some v → u.validators.data[j]? = some v)
  | 0, _, folded => by
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
    subst folded
    exact ⟨MutatorFrame.refl s, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ _ h => h⟩
  | k + 1, _, folded => by
    rw [List.range_succ, List.foldlM_append, bind_ok_iff] at folded
    obtain ⟨m, fm, step⟩ := folded
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at step
    obtain ⟨a, stepOk, rfl⟩ := step
    obtain ⟨frameM, processed, unprocessed⟩ := fold_cases first k fm
    have epoch : getCurrentEpoch m = getCurrentEpoch s := by
      simp only [getCurrentEpoch, frameM.slot]
    obtain ⟨others, atK⟩ := step_cases (epoch ▸ first) stepOk
    refine ⟨frameM.trans (frame_updateRegistryEntryElectra stepOk), ?_, ?_⟩
    · intro j hj v hv
      by_cases hjk : j = k
      · subst hjk
        have hm : m.validators.data[j]? = some v := unprocessed j (Nat.le_refl j) v hv
        obtain ⟨w, hw, outcome⟩ := atK v hm
        exact ⟨w, hw, outcome_transport frameM outcome⟩
      · obtain ⟨w, hw, outcome⟩ := processed j (by omega) v hv
        exact ⟨w, others j hjk w hw, outcome⟩
    · intro j hj v hv
      exact others j (by omega) v (unprocessed j (by omega) v hv)

end ElectraRegistry

/-- From Electra, each validator of a successful registry update has one of five outcomes.

The tests read the record, the epoch and the finalized checkpoint before the updates.

Every activation of the pass takes the current epoch plus one plus the seed lookahead. -/
theorem processRegistryUpdates_cases_of_electra (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (ok : processRegistryUpdates config s = .ok t) :
    ∃ A, computeActivationExitEpoch preset (getCurrentEpoch s) = .ok A ∧
      ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
        ∃ w, t.validators.data[i]? = some w ∧ ElectraRegistry.Outcome config s A v w := by
  obtain ⟨A, Aok, folded⟩ := processRegistryUpdates_ok_of_electra electra ok
  obtain ⟨-, processed, -⟩ := ElectraRegistry.fold_cases Aok s.validators.data.size folded
  refine ⟨A, Aok, fun i v hv => ?_⟩
  exact processed i (Array.getElem?_eq_some_iff.mp hv).1 v hv

end EthLib.Consensus
