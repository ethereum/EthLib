module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import Batteries.Data.UInt
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Departure cohorts before Electra

Before Electra, each exit epoch holds at most the churn limit of exits, counted in validators.

The bound also covers the last step before the fork.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A transition charges each registry index at most once. -/
private theorem departureCharges_step_indices {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : (step.departureCharges.map (·.index)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  unfold Step.departureCharges
  apply List.Pairwise.filterMap
    (R := fun a b : Validator × Nat => a.2 ≠ b.2)
  · intro a b different c one d two
    dsimp only at one two
    split at one
    · cases one
    · split at one
      · cases Option.some.inj one
        split at two
        · cases two
        · split at two
          · cases Option.some.inj two
            exact different
          · cases two
      · cases one
  · have unique : (x.state.validators.data.toList.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    exact List.pairwise_map.mp unique

/-- A run charges each registry index at most once, at every fork.

A charged exit stays set, so no later step charges it again. -/
theorem departureCharges_run_indices {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) :
    (tail.departureCharges.map (·.index)).Nodup := by
  induction tail with
  | nil => simp [Run.departureCharges]
  | snoc pre step ih =>
    rw [Run.departureCharges, List.map_append, List.nodup_append]
    refine ⟨ih, departureCharges_step_indices step, ?_⟩
    intro i earlier j latest
    obtain ⟨one, oneMember, rfl⟩ := List.mem_map.mp earlier
    obtain ⟨two, twoMember, rfl⟩ := List.mem_map.mp latest
    obtain ⟨v, found, assigned⟩ := pre.departure_charge_assigned one oneMember
    have single := (Run.nil.snoc step).departure_charge_ne_of_assigned
      one.index v found assigned two (by simpa [Run.departureCharges] using twoMember)
    exact Ne.symm single

/-- The number of validators active at the current epoch of a state. -/
def activeCount {fork : Fork} (s : BeaconState preset fork) : Nat :=
  (getActiveValidatorIndices s (getCurrentEpoch s)).length

/-- At most every validator of the registry is active. -/
theorem activeCount_le_size {fork : Fork} (s : BeaconState preset fork) :
    activeCount s ≤ s.validators.data.size :=
  (List.length_filterMap_le _ _).trans (by simp)

/-- The validator-count churn is bounded by the churn of any bound on the active count. -/
theorem validatorChurnLimit_le_of_active {fork : Fork} (s : BeaconState preset fork)
    {limit : UInt64} (limitOk : getValidatorChurnLimit config s = .ok limit)
    (bound : Nat) (counted : activeCount s ≤ bound) :
    limit.toNat ≤ cohortCap config bound := by
  have converted : (getActiveValidatorIndices s (getCurrentEpoch s)).length.toUInt64.toNat ≤
      bound := (Nat.mod_le _ _).trans counted
  obtain ⟨-, rfl⟩ := getValidatorChurnLimit_ok_iff.mp limitOk
  simp only [UInt64.toNat_max, UInt64.toNat_div, cohortCap]
  exact max_le_max_left _ (Nat.div_le_div_right converted)

/-- The validator-count churn is bounded by the registry size, not just active entries. -/
theorem validatorChurnLimit_le_cohortCap {fork : Fork} (s : BeaconState preset fork)
    {limit : UInt64} (limitOk : getValidatorChurnLimit config s = .ok limit)
    (bound : Nat) (bounded : s.validators.data.size ≤ bound) :
    limit.toNat ≤ cohortCap config bound :=
  validatorChurnLimit_le_of_active s limitOk bound ((activeCount_le_size s).trans bounded)

/-- A finite pre-Electra exit is assigned only while its count cohort has room. -/
private theorem exitEpochAndUpdateChurnAtFork_count_room {fork : Fork}
    {s queued : BeaconState preset fork}
    -- The fork is before Electra.
    (early : fork < .pectra) {amount : Gwei} {epoch : Epoch}
    -- The exit queue, for a balance `amount`, takes `s` to `queued` and gives the exit `epoch`.
    (ok : exitEpochAndUpdateChurnAtFork config s amount = .ok (queued, epoch))
    -- The exit epoch is finite.
    (finite : epoch ≠ FAR_FUTURE_EPOCH)
    -- At most `bound` validators are active at the current epoch of `s`.
    (bound : Nat) (counted : activeCount s ≤ bound) :
    -- The state stays.
    queued = s ∧
      -- Fewer validators of `s` than the larger of one and the churn of `bound` exit at `epoch`.
      (s.validators.data.toList.filter (·.exitEpoch == epoch)).length <
        max 1 (cohortCap config bound) := by
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt early
  simp only [exitEpochAndUpdateChurnAtFork, notElectra, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨placed, scheduled, rfl, rfl⟩ := ok
  obtain ⟨limit, limitOk⟩ := getValidatorChurnLimit_of_exitQueueEpoch scheduled
  exact ⟨rfl, (exitQueueEpoch_churn scheduled limitOk finite).trans_le
    (max_le_max_left _ (validatorChurnLimit_le_of_active s limitOk bound counted))⟩

/-- Every finite exit cohort holds at most the larger of its base count and a cap.

A tail reads the base from its reference state, whose cohorts a tail cannot bound. -/
private def ExitCohortsBounded {fork : Fork} (base : Epoch → Nat) (cap : Nat)
    (s : BeaconState preset fork) : Prop :=
  ∀ epoch : Epoch, epoch ≠ FAR_FUTURE_EPOCH →
    s.validators.data.toList.countP (·.exitEpoch == epoch) ≤ max (base epoch) cap

private structure CountCohortStep {f h : Fork} (config : Config) (bound : Nat)
    (s : BeaconState preset f) (t : BeaconState preset h) : Prop where
  grows : s.validators.data.size ≤ t.validators.data.size
  bounded : ∀ base, ExitCohortsBounded base (max 1 (cohortCap config bound)) s →
    ExitCohortsBounded base (max 1 (cohortCap config bound)) t
  epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat
  future : ∀ (i : Nat) (old next : Validator), s.validators.data[i]? = some old →
    t.validators.data[i]? = some next → next.exitEpoch = old.exitEpoch ∨
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ next.exitEpoch.toNat

private theorem CountCohortStep.refl {f : Fork} (s : BeaconState preset f) (bound : Nat) :
    CountCohortStep config bound s s :=
  ⟨Nat.le_refl _, fun _ => id, Nat.le_refl _, fun _ _ _ before after =>
    .inl (congrArg Validator.exitEpoch (Option.some.inj (after.symm.trans before)))⟩

private theorem CountCohortStep.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k} {bound : Nat}
    (one : CountCohortStep config bound s t) (two : CountCohortStep config bound t u) :
    CountCohortStep config bound s u := by
  refine ⟨one.grows.trans two.grows,
    fun base capped => two.bounded base (one.bounded base capped),
    one.epochs.trans two.epochs, ?_⟩
  intro i old next before after
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  have middleInside := Nat.lt_of_lt_of_le inside one.grows
  have middleFound : t.validators.data[i]? = some t.validators.data[i] := by
    simp [middleInside]
  rcases two.future i _ next middleFound after with same | later
  · rcases one.future i old _ before middleFound with earlier | later
    · exact .inl (same.trans earlier)
    · exact .inr (by rw [same]; exact later)
  · exact .inr (by have := one.epochs; omega)

private theorem CountCohortStep.data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (bound : Nat)
    (same : t.validators.data = s.validators.data := by rfl)
    (epochs : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat := by exact Nat.le_refl _) :
    CountCohortStep config bound s t := by
  constructor
  · exact Nat.le_of_eq (congrArg Array.size same.symm)
  · intro _ capped epoch finite
    simpa only [same] using capped epoch finite
  · exact epochs
  · intro i old next before after
    rw [same] at after
    exact .inl (congrArg Validator.exitEpoch (Option.some.inj (after.symm.trans before)))

private theorem CountCohortStep.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {action : BeaconState preset f → α → Except ε (BeaconState preset f)} {items : List α}
    {bound : Nat} (kept : ∀ a item b, action a item = .ok b → CountCohortStep config bound a b)
    (ok : items.foldlM action s = .ok t) : CountCohortStep config bound s t :=
  foldlM_ok_invariant (CountCohortStep config bound s)
    (fun _ _ _ previous computed => previous.trans (kept _ _ _ computed)) (.refl s bound) ok

/-- A step that keeps the slot and activity keeps the number of active validators. -/
private theorem activeCount_eq_of_activeStep {f : Fork} {s t : BeaconState preset f}
    (step : ActiveStep s t) : activeCount t = activeCount s := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, step.1]
  unfold activeCount
  rw [epoch, step.2.getActiveValidatorIndices_eq (getCurrentEpoch_le_activityFixedEpoch s)]

/-- A step that keeps activity, and keeps the cohorts bounded when its input count is bounded.

The count then stays bounded at every later input, so the exits of a fold can read it. -/
private def CountedStep {f : Fork} (config : Config) (bound : Nat)
    (s t : BeaconState preset f) : Prop :=
  ActiveStep s t ∧ (activeCount s ≤ bound → CountCohortStep config bound s t)

private theorem CountedStep.refl {f : Fork} (s : BeaconState preset f) (bound : Nat) :
    CountedStep config bound s s :=
  ⟨ActiveStep.refl s, fun _ => .refl s bound⟩

private theorem CountedStep.trans {f : Fork} {s t u : BeaconState preset f} {bound : Nat}
    (one : CountedStep config bound s t) (two : CountedStep config bound t u) :
    CountedStep config bound s u :=
  ⟨one.1.trans two.1, fun counted => (one.2 counted).trans
    (two.2 (by rw [activeCount_eq_of_activeStep one.1]; exact counted))⟩

private theorem CountedStep.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {action : BeaconState preset f → α → Except ε (BeaconState preset f)} {items : List α}
    {bound : Nat} (kept : ∀ a item b, action a item = .ok b → CountedStep config bound a b)
    (ok : items.foldlM action s = .ok t) : CountedStep config bound s t :=
  foldlM_ok_invariant (CountedStep config bound s)
    (fun _ _ _ previous computed => previous.trans (kept _ _ _ computed)) (.refl s bound) ok

private theorem CountedStep.of_validators {f : Fork} {s t : BeaconState preset f} (bound : Nat)
    (same : t.validators = s.validators) (slot : t.slot = s.slot) :
    CountedStep config bound s t :=
  ⟨ActiveStep.of_validators (congrArg (·.data) same) slot, fun _ =>
    .data bound (congrArg (·.data) same)
      (by simp only [getCurrentEpoch, slot]; exact Nat.le_refl _)⟩

private theorem CountCohortStep.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    -- The validator at position `i` of `s` is `v`.
    {i : Nat} {v w : Validator} (bound : Nat) (found : getValidatorAt s i = .ok v)
    -- A finite new exit epoch of `w` has room in its cohort of `s`.
    (room : w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch ≠ w.exitEpoch →
      s.validators.data.toList.countP (·.exitEpoch == w.exitEpoch) <
        max 1 (cohortCap config bound))
    -- Writing `w` at position `i` takes `s` to `t`.
    (ok : s.setValidatorAt i w = .ok t)
    -- The exit epoch of `w` is that of `v`, or past the seed lookahead of the current epoch.
    (placed : w.exitEpoch = v.exitEpoch ∨
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ w.exitEpoch.toNat) :
    -- Size and epoch never fall, cohorts stay bounded, and exits stay or are past the lookahead.
    CountCohortStep config bound s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok ok
  have read := getValidatorAt_eq_ok_iff.mp found
  have atIndex : s.validators.data[i] = v := by
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  constructor
  · simp [BeaconState.putValidator]
  · intro base capped epoch finite
    have oldBound := capped epoch finite
    change (s.validators.data.set i w).toList.countP (·.exitEpoch == epoch) ≤ _
    rw [Array.toList_set, List.countP_set (by simpa using inside)]
    simp only [Array.getElem_toList, atIndex]
    by_cases same : w.exitEpoch = epoch
    · subst epoch
      by_cases previous : v.exitEpoch = w.exitEpoch
      · have positive := List.boole_getElem_le_countP
          (p := fun validator : Validator => validator.exitEpoch == w.exitEpoch)
          (l := s.validators.data.toList) (i := i) (by simpa using inside)
        simp only [Array.getElem_toList, atIndex, previous, beq_self_eq_true,
          ↓reduceIte] at positive ⊢
        omega
      · have room := room finite previous
        have wide := Nat.le_max_right (base w.exitEpoch) (max 1 (cohortCap config bound))
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
    · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ↓reduceIte]
      omega
  · exact Nat.le_refl _
  · intro j old next before after
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at after
    split at after
    · rename_i same
      subst j
      have oldSame := Option.some.inj (read.symm.trans before)
      have nextSame := Option.some.inj after
      subst old next
      exact placed
    · exact .inl (congrArg Validator.exitEpoch (Option.some.inj (after.symm.trans before)))

private theorem CountCohortStep.setExitUnchanged {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v w : Validator} (bound : Nat) (found : getValidatorAt s i = .ok v)
    (ok : s.setValidatorAt i w = .ok t) (same : w.exitEpoch = v.exitEpoch) :
    CountCohortStep config bound s t :=
  .setValidatorAt bound found (fun _ different => False.elim (different same.symm)) ok
    (.inl same)

private theorem CountCohortStep.exit {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) (counted : activeCount s ≤ bound) :
    CountCohortStep config bound s t := by
  obtain ⟨v, found, unchanged | ⟨_, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact .refl _ bound
  · have queuedSame : queued = removeValidatorPqRegistration s index := by
      have notElectra : ¬ .pectra ≤ f := Nat.not_le_of_lt early
      simp only
        [exitEpochAndUpdateChurnAtFork, notElectra, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at queue
      obtain ⟨_, _, same, _⟩ := queue
      exact same.symm
    subst queued
    rw [getValidator_eq_getValidatorAt] at found
    rw [setValidator_eq_setValidatorAt] at set
    have removed : CountCohortStep config bound s (removeValidatorPqRegistration s index) :=
      ⟨Nat.le_refl _, fun _ => id, Nat.le_refl _, fun _ _ _ before after =>
        .inl (congrArg Validator.exitEpoch (Option.some.inj (after.symm.trans before)))⟩
    have found' : getValidatorAt (removeValidatorPqRegistration s index) index.toNat = .ok v :=
      found
    refine removed.trans ?_
    apply CountCohortStep.setValidatorAt (s := removeValidatorPqRegistration s index) bound
      found' _ set
    · exact .inr (by
        have later := exitQueue_lt_removed queue
        simp only [getCurrentEpoch_removeValidatorPqRegistration]
        omega)
    · intro finite _
      simpa only [List.countP_eq_length_filter] using
        (exitEpochAndUpdateChurnAtFork_count_room early queue finite bound counted).2

private theorem CountCohortStep.increase {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) {index amount : UInt64} (ok : increaseBalance s index amount = .ok t) :
    CountCohortStep config bound s t :=
  .data bound (congrArg (·.data) (increaseBalance_validators ok))
    (by simp only [getCurrentEpoch, (frame_increaseBalance ok).slot]; exact Nat.le_refl _)

private theorem CountCohortStep.decrease {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) {index amount : UInt64} (ok : decreaseBalance s index amount = .ok t) :
    CountCohortStep config bound s t :=
  .data bound (congrArg (·.data) (decreaseBalance_validators ok))
    (by simp only [getCurrentEpoch, (frame_decreaseBalance ok).slot]; exact Nat.le_refl _)

private theorem CountCohortStep.slash {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) (counted : activeCount s ≤ bound) :
    CountCohortStep config bound s t := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have found := run.validatorOk
  have set := run.markedOk
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set
  have first := (CountCohortStep.exit early bound run.exitedOk counted).trans
    (CountCohortStep.setExitUnchanged bound found set rfl)
  have second := (CountCohortStep.decrease (config := config) bound run.loweredOk).trans
    ((CountCohortStep.increase bound run.raisedOk).trans
      (CountCohortStep.increase bound run.whistleblowerPaidOk))
  have total := first.trans ((CountCohortStep.data bound (s := run.marked)
    (t := { run.marked with slashings := run.slashings })).trans second)
  rw [run.result_writes]
  exact total.trans (.data bound rfl)

private theorem CountCohortStep.add {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount = .ok t) :
    CountCohortStep config bound s t := by
  have data := addValidatorToRegistry_validators_eq_push ok
  constructor
  · simp [data]
  · intro _ capped epoch finite
    simpa [data, validatorOfDeposit, validatorOfRounded, DepositExtras.none, Ne.symm finite] using
      capped epoch finite
  · simp only [getCurrentEpoch, addValidatorToRegistry_slot ok]
    exact Nat.le_refl _
  · intro i old next before after
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    have kept : t.validators.data[i]? = some old := by
      simpa [data, Array.getElem?_push, Nat.ne_of_lt inside] using before
    exact .inl (congrArg Validator.exitEpoch (Option.some.inj (after.symm.trans kept)))

private theorem CountCohortStep.deposit {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) {deposit : PendingDeposit} (early : f < .pq)
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    CountCohortStep config bound s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _ bound
  · exact .increase bound raised
  · rw [depositExtras_of_lt_pq early] at added
    exact .add bound added

private theorem CountCohortStep.processDeposit {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    CountCohortStep config bound s t := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  have notElectra : ¬ .pectra ≤ f := Nat.not_le_of_lt early
  simp only [applyDeposit, notElectra, ↓reduceDIte] at credited
  exact (CountCohortStep.data bound (s := s)
    (t := { s with eth1DepositIndex := fun _ => next })).trans
    (.deposit bound (Nat.lt_trans early (by decide)) credited)

private theorem CountedStep.registryEntry {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {index : Nat}
    (ok : updateRegistryEntry config s index = .ok t) : CountedStep config bound s t := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queue, marked, set, ok⟩ := ok
  have same : queued.exitEpoch = v.exitEpoch ∧ queued.activationEpoch = v.activationEpoch := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queue
    exact ⟨rfl, rfl⟩
  -- The queue for activation keeps the activation and exit epochs, so activity is kept.
  have first : CountedStep config bound s marked :=
    ⟨activeStep_setValidatorAt found
      (fun _ _ => by simp only [isActiveValidator, same.1, same.2]) set,
      fun _ => CountCohortStep.setExitUnchanged bound found set same.1⟩
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact first.trans ⟨activeStep_initiateValidatorExit exited, .exit early bound exited⟩
  · cases ok; exact first

private theorem CountCohortStep.activate {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) {index : ValidatorIndex} (ok : activateValidator s index = .ok t) :
    CountCohortStep config bound s t := by
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, set⟩ := ok
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set
  exact .setExitUnchanged bound found set rfl

private theorem CountedStep.registry {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) (ok : processRegistryUpdates config s = .ok t) :
    CountedStep config bound s t := by
  refine ⟨activeStep_processRegistryUpdates early ok, fun counted => ?_⟩
  obtain ⟨_, _, updated, _, activated⟩ := processRegistryUpdates_ok_of_lt_electra early ok
  exact ((CountedStep.fold (fun _ _ _ => CountedStep.registryEntry early bound) updated).2
    counted).trans (.fold (fun _ _ _ => CountCohortStep.activate bound) activated)

private theorem CountCohortStep.proposerSlashing {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t)
    (counted : activeCount s ≤ bound) : CountCohortStep config bound s t := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact .slash early bound slashed counted

private theorem CountCohortStep.attesterSlashing {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t)
    (counted : activeCount s ≤ bound) : CountCohortStep config bound s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  refine (foldlM_slashIfSlashable_rel (CountedStep config bound) (.refl · bound) .trans
    (fun _ _ slashed => ⟨activeStep_slashValidator slashed, .slash early bound slashed⟩)
    folded).2 counted

private theorem CountCohortStep.effective {f : Fork} {s t : BeaconState preset f}
    (bound : Nat) (ok : processEffectiveBalanceUpdates s = .ok t) :
    CountCohortStep config bound s t := by
  refine processEffectiveBalanceUpdates_induction (CountCohortStep config bound s)
    (fun _ _ _ previous computed => previous.trans ?_) (.refl s bound) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, found, _, _, _, _, set⟩ := computed
  exact .setExitUnchanged bound found set rfl

private theorem CountedStep.epoch {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) (ok : processEpoch config checks s = .ok t) :
    CountedStep config bound s t := by
  apply (processEpoch_trace ok).transport (CountedStep config bound)
    (fun a => .refl a bound) (fun one two => one.trans two)
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  cases k
  case registry => exact .registry early bound edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact absurd ‹_› (Nat.not_le_of_lt early)
    · subst edge
      exact .refl _ bound
  case effectiveBalances =>
    exact ⟨activeStep_processEffectiveBalanceUpdates edge, fun _ => .effective bound edge⟩
  all_goals
    exact .of_validators bound (edge.validators_eq ⟨nofun, nofun, nofun⟩) (edge.slot_eq)

private theorem CountedStep.block {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f} (ok : processBlock config checks engine s block = .ok t) :
    CountedStep config bound s t := by
  let laws : BlockOperationLaws config checks (CountedStep (preset := preset) (f := f)
      config bound) := {
    refl := fun state => .refl state bound
    trans := CountedStep.trans
    proposerSlashing := fun slashed => ⟨activeStep_processProposerSlashing slashed,
      CountCohortStep.proposerSlashing early bound slashed⟩
    attesterSlashing := fun slashed => ⟨activeStep_processAttesterSlashing slashed,
      CountCohortStep.attesterSlashing early bound slashed⟩
    attestation := fun attested => .of_validators bound (processAttestation_registry attested).1
      (frame_processAttestation attested).slot
    deposit := fun deposited => ⟨activeStep_processDeposit deposited,
      fun _ => CountCohortStep.processDeposit early bound deposited⟩
    initiateValidatorExit := fun exited => ⟨activeStep_initiateValidatorExit exited,
      CountCohortStep.exit early bound exited⟩
    setValidatorAt := by
      intro a b position old new address found written _ credentials
      change ActiveStep a b ∧ (activeCount a ≤ bound → CountCohortStep config bound a b)
      have active : ∀ epoch ≤ activityFixedEpoch a,
          isActiveValidator new epoch = isActiveValidator old epoch := by
        intro epoch _
        simp only [isActiveValidator, credentials]
      have sameExit : new.exitEpoch = old.exitEpoch := by rw [credentials]
      exact ⟨activeStep_setValidatorAt found active written,
        fun _ => CountCohortStep.setExitUnchanged bound found written sameExit⟩
    executionRequests := fun {_ _ _ electra} _ => absurd electra.1 (Nat.not_le_of_lt early)
  }
  apply laws.processBlock (fun started => .of_validators bound
    (started.validators_eq (Nat.lt_trans early (by decide))) (frame_operationsInput started).slot)
    ?_ ok
  intro a b altair aggregate synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  exact .of_validators bound rfl rfl

private theorem CountCohortStep.slot {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (bound : Nat) (ok : advanceSlot config checks s = .ok t)
    (counted : activeCount s ≤ bound) : CountCohortStep config bound s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cachedSame : run.cached.validators = s.validators := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    exact cachedEq ▸ rfl
  have cachedSlot := processSlot_slot run.cachedOk
  have head : CountCohortStep config bound s run.cached :=
    .data bound (congrArg (·.data) cachedSame)
      (by simp only [getCurrentEpoch, cachedSlot]; exact Nat.le_refl _)
  have middle :
      CountCohortStep config bound run.cached run.epoched ∧ run.epoched.slot = run.cached.slot := by
    obtain ⟨_, advanced⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame advanced
      -- The epoch pass runs at the cached state, which has the registry and slot of `s`.
      have cachedCount : activeCount run.cached = activeCount s := activeCount_eq_of_activeStep
        (ActiveStep.of_validators (congrArg (·.data) cachedSame) cachedSlot)
      exact ⟨(CountedStep.epoch early bound advanced).2 (cachedCount ▸ counted),
        frame.slot.trans (activeStep_processJustificationAndFinalization justifiedOk).1⟩
    · rw [same]
      exact ⟨.refl _ bound, rfl⟩
  apply (head.trans middle.1).trans
  refine CountCohortStep.data bound (s := run.epoched) (t := run.result) rfl ?_
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  change run.epoched.slot.toNat / _ ≤ run.next.toNat / _
  rw [middle.2, cachedSlot, run.next_toNat]
  exact Nat.div_le_div_right (Nat.le_succ _)

private theorem CountCohortStep.preActivation {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} (bound : Nat)
    (ok : queuePreActivation s electra index = .ok t) : CountCohortStep config bound s t := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, balanced, balance, marked, set, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok balance
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set
  have changed := CountCohortStep.setExitUnchanged (config := config) bound
    (s := s.putBalance index.toNat _ 0) (v := v) (by exact found) set rfl
  exact (CountCohortStep.data bound (s := s)
    (t := s.putBalance index.toNat _ 0)).trans
      (changed.trans (.data bound rfl))

private theorem CountCohortStep.excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : Nat} (bound : Nat)
    (ok : queueCompoundingExcess s electra index = .ok t) : CountCohortStep config bound s t := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
  · exact .refl _ bound
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
    exact .data bound rfl

private theorem CountCohortStep.upgrade {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}} (bound : Nat)
    (ok : upgradeNext config checks s = .ok t) (beforePq : t.val.fork < .pq) :
    CountCohortStep config bound s.state t.val.state := by
  have epochs : (getCurrentEpoch s.state).toNat ≤ (getCurrentEpoch t.val.state).toNat := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeNext ok).slot]
    exact Nat.le_refl _
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact .data bound (upgradeToAltair_spec upgraded).1 epochs
  · subst ok; exact .data bound rfl epochs
  · subst ok; exact .data bound rfl epochs
  · subst ok; exact .data bound rfl epochs
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    have one := CountCohortStep.fold (config := config)
      (fun _ _ _ computed => CountCohortStep.preActivation bound computed) queued
    have two := CountCohortStep.fold (config := config)
      (fun _ _ _ computed => CountCohortStep.excess bound computed) compounded
    exact (CountCohortStep.data bound (h := .pectra) (s := state) (t := _) rfl).trans
      (one.trans two)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact .data bound (upgradeToFulu_spec upgraded).1 epochs
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact .data bound (upgradeToGloas_spec upgraded).1 epochs
  · obtain ⟨_, upgraded, rfl⟩ := ok
    cases upgradeToHeze_ok_iff.mp upgraded
    exact .data bound rfl epochs
  · obtain ⟨_, _, rfl⟩ := ok
    exact False.elim (Nat.lt_irrefl _ beforePq)

private theorem CountCohortStep.upgrades {s t : ForkedBeaconState preset} (bound : Nat)
    (ok : processUpgrades config checks s = .ok t) (beforePq : t.fork < .pq) :
    CountCohortStep config bound s.state t.state := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    exact (CountCohortStep.upgrade bound nextOk
      (Nat.lt_of_le_of_lt (processUpgrades_fork_le rest) beforePq)).trans
      (ih next rest beforePq)
  | case2 s notDue => cases ok; exact .refl _ bound

private theorem CountCohortStep.crossing {s t : ForkedBeaconState preset} (bound : Nat)
    (step : Step config checks s t) (early : s.fork < .pectra) (beforePq : t.fork < .pq)
    (counted : activeCount s.state ≤ bound) :
    CountCohortStep config bound s.state t.state := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact (CountedStep.block early bound run.processedOk).2 counted
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact (CountCohortStep.slot early bound slotOk counted).trans
      (CountCohortStep.upgrades bound upgrades beforePq)

private theorem CountCohortStep.step {s t : ForkedBeaconState preset} (bound : Nat)
    (step : Step config checks s t) (early : t.fork < .pectra)
    (counted : activeCount s.state ≤ bound) :
    CountCohortStep config bound s.state t.state :=
  .crossing bound step (Nat.lt_of_le_of_lt step.chainStep.fork_le early)
    (Nat.lt_trans early (by decide)) counted

/-- A run before Electra keeps the cohorts bounded when each of its steps starts counted. -/
private theorem CountCohortStep.run {s t : ForkedBeaconState preset} (bound : Nat)
    (run : Run config checks s t) (early : t.fork < .pectra)
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → u.fork < .pectra → activeCount u.state ≤ bound) :
    CountCohortStep config bound s.state t.state := by
  induction run with
  | nil => exact .refl _ bound
  | snoc pre step ih =>
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    exact (ih middleEarly fun later member => counted later (.earlier member _)).trans
      (CountCohortStep.step bound step early (counted step (.last _ _) middleEarly))

private theorem departureCharges_epoch_ge_beforeElectra {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : x.fork < .pectra) (beforePq : y.fork < .pq)
    (charge : DepartureCharge) (member : charge ∈ step.departureCharges) :
    (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ charge.epoch := by
  obtain ⟨⟨old, i⟩, present, added⟩ := List.mem_filterMap.mp member
  have found : x.state.validators.data[i]? = some old := by
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using present
  dsimp only at added
  split at added
  · cases added
  · rename_i next after
    split at added
    · rename_i assigned
      cases Option.some.inj added
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at assigned
      rcases (CountCohortStep.crossing (activeCount x.state) step early beforePq
        (Nat.le_refl _)).future i old next found after with same | lower
      · exact False.elim (assigned.2 (same.trans assigned.1))
      · exact lower
    · cases added

private theorem pre_electra_charge_step_bounds {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (step : Step config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (early : x.fork < .pectra) (beforePq : y.fork < .pq)
    (charge : DepartureCharge) (member : charge ∈ step.departureCharges) :
    (getCurrentEpoch x.state).toNat ≤ charge.epoch ∧
      charge.amount ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨⟨old, i⟩, present, added⟩ := List.mem_filterMap.mp member
  have found : x.state.validators.data[i]? = some old := by
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using present
  dsimp only at added
  split at added
  · cases added
  · rename_i next after
    split at added
    · rename_i assigned
      cases Option.some.inj added
      have lower := departureCharges_epoch_ge_beforeElectra step early beforePq _ member
      have capped := shared.effectiveBalance_capped genesis caps
        old (Array.mem_of_getElem? found)
      have notElectra : ¬ .pectra ≤ x.fork := Nat.not_le_of_lt early
      simp only [maxEffectiveBalanceAtFork, notElectra, ↓reduceIte] at capped
      exact ⟨by omega, UInt64.le_iff_toNat_le.mp capped⟩
    · cases added

private theorem pre_electra_charge_bounds {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (early : y.fork < .pectra) (charge : DepartureCharge)
    (member : charge ∈ tail.departureCharges) :
    (getCurrentEpoch x.state).toNat ≤ charge.epoch ∧
      charge.amount ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
  induction tail with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    have middleEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    rcases List.mem_append.mp member with earlier | latest
    · exact ih middleEarly earlier
    · have bounds := pre_electra_charge_step_bounds (shared.append pre) step genesis caps
        middleEarly (Nat.lt_trans early (by decide)) charge latest
      exact ⟨(UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)).trans
        bounds.1, bounds.2⟩

/-- The charges of a tail at a finite epoch, with the cohort of `x` there, fit in its cohort at `y`.

A charge names a validator whose exit was unassigned, so it is not in the cohort of `x`.

The run must not cross into PQ.

Its upgrade lowers to the fork epoch the exit of an unregistered validator that exits later.

A charge made before then keeps the exit epoch it assigned.
-/
private theorem charge_count_le_cohort {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (epoch : Nat) (finite : epoch ≠ FAR_FUTURE_EPOCH.toNat)
    (within : PqUncrossed x.fork y.fork) :
    tail.departureCharges.countP (fun charge => charge.epoch == epoch) +
      x.state.validators.data.toList.countP (fun v => v.exitEpoch.toNat == epoch) ≤
      y.state.validators.data.toList.countP (fun v => v.exitEpoch.toNat == epoch) := by
  let selected := tail.departureCharges.filter (fun charge => charge.epoch == epoch)
  let cohort {f : Fork} (s : BeaconState preset f) := s.validators.data.toList.zipIdx.filter
    (fun entry => entry.1.exitEpoch.toNat == epoch)
  have count {f : Fork} (s : BeaconState preset f) : (cohort s).length =
      s.validators.data.toList.countP (fun v => v.exitEpoch.toNat == epoch) := by
    dsimp only [cohort]
    rw [← List.countP_eq_length_filter]
    have mapped := List.countP_map (l := s.validators.data.toList.zipIdx)
      (f := Prod.fst) (p := fun v => v.exitEpoch.toNat == epoch)
    simpa only [List.zipIdx_map_fst, Function.comp_def] using mapped.symm
  have positions {f : Fork} (s : BeaconState preset f) : ((cohort s).map Prod.snd).Nodup := by
    have all : (s.validators.data.toList.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    exact (List.filter_sublist.map Prod.snd).nodup all
  have member {f : Fork} {s : BeaconState preset f} {i : Nat}
      (inside : i ∈ (cohort s).map Prod.snd) :
      ∃ v, s.validators.data[i]? = some v ∧ v.exitEpoch.toNat = epoch := by
    obtain ⟨⟨v, j⟩, present, rfl⟩ := List.mem_map.mp inside
    obtain ⟨present, same⟩ := List.mem_filter.mp present
    exact ⟨v, by simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using present,
      by simpa using same⟩
  have unique : (selected.map (·.index) ++ (cohort x.state).map Prod.snd).Nodup := by
    refine List.nodup_append.mpr ⟨((List.filter_sublist).map DepartureCharge.index).nodup
      (departureCharges_run_indices tail), positions x.state, ?_⟩
    intro i chosen j old
    obtain ⟨charge, picked, rfl⟩ := List.mem_map.mp chosen
    obtain ⟨v, found, exit⟩ := member old
    have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => finite (by rw [← exit, far])
    exact tail.departure_charge_ne_of_assigned j v found assigned charge
      (List.mem_filter.mp picked).1
  have subset : selected.map (·.index) ++ (cohort x.state).map Prod.snd ⊆
      (cohort y.state).map Prod.snd := by
    intro i inside
    have located : ∃ v, y.state.validators.data[i]? = some v ∧ v.exitEpoch.toNat = epoch := by
      rcases List.mem_append.mp inside with chosen | old
      · obtain ⟨charge, picked, rfl⟩ := List.mem_map.mp chosen
        obtain ⟨chargeMember, same⟩ := List.mem_filter.mp picked
        obtain ⟨v, found, _, exit⟩ := tail.departure_charge_exit charge chargeMember within
        exact ⟨v, found, by simpa [exit] using same⟩
      · obtain ⟨v, found, exit⟩ := member old
        have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => finite (by rw [← exit, far])
        obtain ⟨later, laterFound, kept⟩ := (tail.registryLifecycle within).validators i v found
        exact ⟨later, laterFound, by rw [kept.exitEpoch assigned]; exact exit⟩
    obtain ⟨v, found, exit⟩ := located
    apply List.mem_map.mpr
    refine ⟨(v, i), List.mem_filter.mpr ⟨?_, by simpa using exit⟩, rfl⟩
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
  have bound := unique.length_le_of_subset subset
  simp only [List.length_append, List.length_map] at bound
  rw [count x.state, count y.state] at bound
  simpa only [selected, ← List.countP_eq_length_filter] using bound

private theorem charge_window_length_le (charges : List DepartureCharge) (start high cap : Nat)
    (firsts : ∀ charge ∈ charges, start ≤ charge.epoch)
    (counts : ∀ epoch, charges.countP (fun charge => charge.epoch == epoch) ≤ cap) :
    (charges.filter (fun charge => charge.epoch ≤ high)).length ≤ (high + 1 - start) * cap := by
  have outside (n : Nat) (before : n < start) :
      charges.countP (fun charge => charge.epoch ≤ n) = 0 := by
    apply List.countP_eq_zero.mpr
    intro charge member
    have lower := firsts charge member
    simp only [decide_eq_true_eq]
    omega
  rw [← List.countP_eq_length_filter]
  induction high with
  | zero =>
    by_cases inside : start ≤ 0
    · have zero : start = 0 := by omega
      subst start
      have same : (fun charge : DepartureCharge => decide (charge.epoch ≤ 0)) =
          (fun charge => charge.epoch == 0) := by
        funext charge
        apply Bool.eq_iff_iff.mpr
        simp
      rw [same]
      simpa only [Nat.reduceAdd, Nat.sub_zero, Nat.one_mul, Nat.le_zero_eq,
        decide_eq_true_eq, beq_iff_eq] using counts 0
    · rw [outside 0 (by omega)]
      exact Nat.zero_le _
  | succ high ih =>
    by_cases inside : start ≤ high + 1
    · have splitCount : charges.countP (fun charge => charge.epoch ≤ high + 1) =
          charges.countP (fun charge => charge.epoch ≤ high) +
          charges.countP (fun charge => charge.epoch == high + 1) := by
        clear firsts counts outside ih
        induction charges with
        | nil => simp
        | cons charge rest ih =>
          simp only [List.countP_cons, ih]
          split_ifs <;> simp_all only [decide_eq_true_eq, beq_iff_eq] <;> omega
      rw [splitCount]
      have distance : high + 1 + 1 - start = (high + 1 - start) + 1 := by omega
      have latest := counts (high + 1)
      simpa only [Nat.succ_eq_add_one, distance, Nat.add_mul, Nat.one_mul] using
        Nat.add_le_add ih latest
    · rw [outside (high + 1) (by omega)]
      exact Nat.zero_le _

private theorem charges_count_le_window_of_cohorts {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (start high cap : Nat)
    (cohorts : ExitCohortsBounded
      (fun epoch => x.state.validators.data.toList.countP (·.exitEpoch == epoch)) cap y.state)
    (firsts : ∀ charge ∈ tail.departureCharges, start ≤ charge.epoch)
    (within : PqUncrossed x.fork y.fork) :
    (tail.departureCharges.filter fun c => c.epoch ≤ high).length ≤ (high + 1 - start) * cap := by
  have counts (epoch : Nat) :
      tail.departureCharges.countP (fun charge => charge.epoch == epoch) ≤ cap := by
    by_cases empty : tail.departureCharges.countP (fun charge => charge.epoch == epoch) = 0
    · rw [empty]; exact Nat.zero_le _
    obtain ⟨charge, member, same⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨v, found, finite, exit⟩ := tail.departure_charge_exit charge member within
    have exit : v.exitEpoch.toNat = epoch := exit.trans (beq_iff_eq.mp same)
    have predicates : (fun w : Validator => w.exitEpoch.toNat == epoch) =
        (fun w => w.exitEpoch == v.exitEpoch) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← exit, UInt64.toNat_inj]
    have joint := charge_count_le_cohort tail epoch
      (fun far => finite (UInt64.toNat_inj.mp (exit.trans far))) within
    rw [predicates] at joint
    have capped := cohorts v.exitEpoch finite
    -- The cohort of `x` is part of the cohort of `y`, so the charges fit in the cap.
    rcases Nat.le_total (x.state.validators.data.toList.countP (·.exitEpoch == v.exitEpoch))
      cap with le | le
    · rw [Nat.max_eq_right le] at capped
      omega
    · rw [Nat.max_eq_left le] at capped
      omega
  exact charge_window_length_le tail.departureCharges start high cap firsts counts

private theorem charges_le_window_of_cohorts {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, a window from `start` to `high`, a cap and a largest amount.
    (tail : Run config checks x y) (start high cap maxAmount : Nat)
    -- Each finite exit cohort of `y` holds at most the larger of its count in `x` and `cap`.
    (cohorts : ExitCohortsBounded
      (fun epoch => x.state.validators.data.toList.countP (·.exitEpoch == epoch)) cap y.state)
    -- Each departure charge of the run is at `start` or later.
    (bounds : ∀ charge ∈ tail.departureCharges,
      -- Each charge has at most the amount `maxAmount`.
      start ≤ charge.epoch ∧ charge.amount ≤ maxAmount)
    (within : PqUncrossed x.fork y.fork) :
    -- The charges at `high` or earlier total at most (high + 1 - start) * cap * maxAmount.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      -- The factor `high + 1 - start` is the number of epochs of the window.
      (high + 1 - start) * (cap * maxAmount) := by
  have length := charges_count_le_window_of_cohorts tail start high cap cohorts
    (fun charge member => (bounds charge member).1) within
  have amount := List.sum_le_length_nsmul
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount))
    maxAmount (by
      intro amount member
      obtain ⟨charge, present, equal⟩ := List.mem_map.mp member
      rw [← equal]
      exact (bounds charge (List.mem_filter.mp present).1).2)
  simp only [List.length_map, Nat.nsmul_eq_mul] at amount
  apply amount.trans
  simpa only [Nat.mul_assoc] using
    Nat.mul_le_mul_right maxAmount length

/-- Before Electra, the departure charges of a run fit the count churn of a window. -/
theorem pre_electra_charges_le_window {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then the run `tail` from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `y` is before Electra.
    (early : y.fork < .pectra) (high bound : Nat)
    -- Before Electra, at most `bound` validators are active where each step of `tail` starts.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ bound) :
    -- The charges of `tail` with exit epoch at most `high` total at most epochs * cap * balance.
    ((tail.departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      -- The epochs are those from the current epoch of `x` to `high`.
      (high + 1 - (getCurrentEpoch x.state).toNat) *
        -- The cap is max(1, churn of `bound`), and the balance is the maximum effective balance.
        (max 1 (cohortCap config bound) * preset.MAX_EFFECTIVE_BALANCE.toNat) :=
  charges_le_window_of_cohorts tail _ high _ _
    ((CountCohortStep.run bound tail early counted).bounded _
      (fun _ _ => Nat.le_max_left _ _))
    (pre_electra_charge_bounds shared tail genesis caps early)
    (.inl (Nat.lt_trans early (by decide)))

/-- Before Electra, the departure charges of a run number at most the count churn of a window. -/
theorem pre_electra_charges_count_le_window {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, then the run `tail` from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `y` is before Electra.
    (early : y.fork < .pectra) (high bound : Nat)
    -- Before Electra, at most `bound` validators are active where each step of `tail` starts.
    (counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ bound) :
    -- The number of charges of `tail` with exit epoch at most `high` is bounded.
    (tail.departureCharges.filter fun c => c.epoch ≤ high).length ≤
      -- The bound is max(1, churn of `bound`) * the epochs from the current epoch of `x` to `high`.
      (high + 1 - (getCurrentEpoch x.state).toNat) * max 1 (cohortCap config bound) :=
  charges_count_le_window_of_cohorts tail _ high _
    ((CountCohortStep.run bound tail early counted).bounded _
      (fun _ _ => Nat.le_max_left _ _))
    (fun charge member =>
      (pre_electra_charge_bounds shared tail genesis caps early charge member).1)
    (.inl (Nat.lt_trans early (by decide)))

private theorem crossing_charges_le_window {g x middle y : ForkedBeaconState preset}
    -- A run leads from `g` to `x`, and a run `pre` leads from `x` to `middle`.
    (shared : Run config checks g x) (pre : Run config checks x middle)
    -- A step leads from `middle` to `y`.
    (step : Step config checks middle y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The fork of `middle` is before Electra.
    (early : middle.fork < .pectra) (beforePq : y.fork < .pq) (high bound : Nat)
    -- Before Electra, at most `bound` validators are active where each step after `x` starts.
    (counted : ∀ {u w : ForkedBeaconState preset} (later : Step config checks u w),
      (pre.snoc step).Contains later → u.fork < .pectra → activeCount u.state ≤ bound) :
    -- The charges after `x` with exit epoch at most `high` total at most epochs * cap * balance.
    (((pre.snoc step).departureCharges.filter fun c => c.epoch ≤ high).map (·.amount)).sum ≤
      -- The epochs are those from the current epoch of `x` to `high`.
      (high + 1 - (getCurrentEpoch x.state).toNat) *
        -- The cap is max(1, churn of `bound`), and the balance is the maximum effective balance.
        (max 1 (cohortCap config bound) * preset.MAX_EFFECTIVE_BALANCE.toNat) := by
  have kept := CountCohortStep.crossing bound step early beforePq
    (counted step (.last _ _) early)
  have before := CountCohortStep.run bound pre early
    fun later member => counted later (.earlier member _)
  refine charges_le_window_of_cohorts (pre.snoc step) _ high _ _
    (kept.bounded _ (before.bounded _ (fun _ _ => Nat.le_max_left _ _))) ?_
    (.inl beforePq)
  intro charge member
  rcases List.mem_append.mp member with earlier | latest
  · exact pre_electra_charge_bounds shared pre genesis caps early charge earlier
  · have bounds := pre_electra_charge_step_bounds (shared.append pre) step genesis caps
      early beforePq charge latest
    exact ⟨(UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)).trans
      bounds.1, bounds.2⟩

end EthLib.Consensus.DirectSafety
