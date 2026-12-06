module

import Batteries.Data.UInt
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Exits, withdrawals and slashings along a run, at every fork

A cap step keeps the exit epoch of a validator once it is set.

The upgrade to PQ does not: a validator without a PQ registration exits by the fork epoch.

It only lowers an exit epoch, and keeps a set one set.

It keeps the slashed flag, the credentials and the withdrawable epoch of a slashed validator.

It keeps both epochs of a validator that has exited and become withdrawable.

These facts hold along every run, across the upgrade to PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace Internal

/-- The facts about exits, withdrawals and slashings that every step keeps, at every fork.

They are the exit, withdrawal and slashing facts of a cap step.

The exception is that a set exit epoch may fall. -/
structure ExitStep (config : Config) {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  forward : getCurrentEpoch s ≤ getCurrentEpoch t
  size : s.validators.data.size ≤ t.validators.data.size
  retired : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≤ getCurrentEpoch s →
    v.slashed = false → v.withdrawableEpoch ≤ getCurrentEpoch s →
    w.slashed = false ∧ w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch
  withdrawal : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w →
    (v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.withdrawableEpoch = v.withdrawableEpoch) ∧
    (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      v.slashed = false → w.slashed = true →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
          w.withdrawableEpoch.toNat)
  appended : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    ∀ j w, s.validators.data.size ≤ j → t.validators.data[j]? = some w →
      w.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH
  exits : ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch ≤ v.exitEpoch ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true)

/-- A cap step keeps the facts about exits, withdrawals and slashings. -/
theorem CapStep.toExitStep {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    (step : CapStep config s t) : ExitStep config s t where
  forward := step.forward
  size := by
    -- Each position of the first registry has a validator in the second.
    by_contra shrunk
    have inside : t.validators.data.size < s.validators.data.size := by omega
    obtain ⟨w, found, -⟩ := step.monotone t.validators.data.size _
      (Array.getElem?_eq_getElem inside)
    exact absurd (Array.getElem?_eq_some_iff.mp found).1 (Nat.lt_irrefl _)
  retired := step.retired
  withdrawal := step.withdrawal
  appended := step.appended
  exits i v w before after assigned := by
    obtain ⟨same, compounding⟩ := step.frozen i v w before after assigned
    exact ⟨same ▸ assigned, same ▸ UInt64.le_refl _, compounding⟩

/-- A state keeps the facts about exits, withdrawals and slashings, with no step. -/
theorem ExitStep.refl {f : Fork} (s : BeaconState preset f) : ExitStep config s s :=
  (CapStep.refl s).toExitStep

/-- Two steps that keep the facts about exits, withdrawals and slashings keep them in turn. -/
theorem ExitStep.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : ExitStep config s t) (two : ExitStep config t u) : ExitStep config s u where
  forward := UInt64.le_trans one.forward two.forward
  size := Nat.le_trans one.size two.size
  retired i v w before after exited unslashed withdrawn := by
    -- The validator has a value in the middle registry, which is still retired there.
    obtain ⟨m, middle⟩ : ∃ m, t.validators.data[i]? = some m := by
      have inside := (Array.getElem?_eq_some_iff.mp before).1
      exact ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside one.size)⟩
    obtain ⟨flag, exit, withdrawable⟩ :=
      one.retired i v m before middle exited unslashed withdrawn
    obtain ⟨flag', exit', withdrawable'⟩ := two.retired i m w middle after
      (exit ▸ UInt64.le_trans exited one.forward) flag
      (withdrawable ▸ UInt64.le_trans withdrawn one.forward)
    exact ⟨flag', exit'.trans exit, withdrawable'.trans withdrawable⟩
  withdrawal i v w before after := by
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    obtain ⟨m, middle⟩ : ∃ m, t.validators.data[i]? = some m :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside one.size)⟩
    refine ⟨fun slashed assigned => ?_, fun delay unslashed slashed => ?_⟩
    · obtain ⟨flag, exit, same⟩ := (one.withdrawal i v m before middle).1 slashed assigned
      obtain ⟨flag', exit', same'⟩ := (two.withdrawal i m w middle after).1 flag exit
      exact ⟨flag', exit', same'.trans same⟩
    · cases flag : m.slashed with
      | false =>
        -- The middle step slashes it, after the start epoch.
        obtain ⟨exit, late⟩ := (two.withdrawal i m w middle after).2 delay flag slashed
        exact ⟨exit, Nat.le_trans (Nat.add_le_add_right
          (UInt64.le_iff_toNat_le.mp one.forward) _) late⟩
      | true =>
        -- The first step slashes it, and the second keeps its epochs.
        obtain ⟨exit, late⟩ := (one.withdrawal i v m before middle).2 delay unslashed flag
        obtain ⟨-, exit', same⟩ := (two.withdrawal i m w middle after).1 flag exit
        exact ⟨exit', same ▸ late⟩
  appended delay j w outside after slashed := by
    by_cases inside : j < t.validators.data.size
    · -- The first step added the validator; the second slashes it, or keeps its set exit.
      have middle := Array.getElem?_eq_getElem inside
      cases flag : t.validators.data[j].slashed with
      | false => exact ((two.withdrawal j _ w middle after).2 delay flag slashed).1
      | true =>
        exact ((two.withdrawal j _ w middle after).1 flag
          (one.appended delay j _ outside middle flag)).2.1
    · exact two.appended delay j w (by omega) after slashed
  exits i v w before after assigned := by
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    obtain ⟨m, middle⟩ : ∃ m, t.validators.data[i]? = some m :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside one.size)⟩
    obtain ⟨set, lower, compounding⟩ := one.exits i v m before middle assigned
    obtain ⟨set', lower', compounding'⟩ := two.exits i m w middle after set
    exact ⟨set', UInt64.le_trans lower' lower, compounding ∘ compounding'⟩

end Internal

open Internal

/-- The upgrade to PQ moves the exit epoch of a validator only down.

It keeps each epoch that the validator has reached.

A slashed validator keeps its withdrawable epoch. -/
private theorem PqMigrated.epochs {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {v w : Validator} (holds : PqMigrated config pre index v w) :
    w.exitEpoch ≤ v.exitEpoch ∧
      (v.exitEpoch ≤ getCurrentEpoch pre → w.exitEpoch = v.exitEpoch) ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.withdrawableEpoch ≤ getCurrentEpoch pre → w.withdrawableEpoch = v.withdrawableEpoch) := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨UInt64.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨fits, rfl⟩ := holds
    refine ⟨?_, fun reached => ?_, fun slashed => by simp [slashed], fun reached => ?_⟩
    · simp only [UInt64.le_iff_toNat_le, UInt64.toNat_min]
      omega
    · apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_min]
      rw [UInt64.le_iff_toNat_le] at reached
      omega
    · cases slashed : v.slashed
      · apply UInt64.toNat_inj.mp
        simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min,
          toNat_add_of_lt (fits (by simp [slashed]))]
        rw [UInt64.le_iff_toNat_le] at reached
        omega
      · simp

/-- The upgrade to PQ keeps the facts about exits, withdrawals and slashings. -/
theorem upgradeToPq_exitStep {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (computed : upgradeToPq config pre = .ok after) : ExitStep config pre after := by
  -- The upgrade keeps the slot, and so the epoch.
  have epoch : getCurrentEpoch after = getCurrentEpoch pre := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
    rfl
  have size := upgradeToPq_validators_size computed
  -- Each validator after it is the migrated one at its position.
  have migrated : ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
      after.validators.data[i]? = some w → PqMigrated config pre i.toUInt64 v w := by
    intro i v w before found
    obtain ⟨m, found', holds⟩ := upgradeToPq_validator computed before
    obtain rfl := Option.some.inj (found.symm.trans found')
    exact holds
  refine ⟨epoch ▸ UInt64.le_refl _, Nat.le_of_eq size.symm, ?_, ?_, ?_, ?_⟩
  · intro i v w before found exited unslashed withdrawn
    have holds := migrated i v w before found
    obtain ⟨flag, -, -⟩ := holds.kept
    obtain ⟨-, exit, -, withdrawable⟩ := holds.epochs
    exact ⟨flag.trans unslashed, exit exited, withdrawable withdrawn⟩
  · intro i v w before found
    have holds := migrated i v w before found
    obtain ⟨flag, -, -⟩ := holds.kept
    obtain ⟨lower, -, kept, -⟩ := holds.epochs
    refine ⟨fun slashed assigned => ⟨flag.trans slashed, ?_, kept slashed⟩,
      fun _ unslashed slashed => absurd (flag.symm.trans slashed) (by simp [unslashed])⟩
    -- An exit at or below a set exit is set.
    intro far
    rw [far] at lower
    exact assigned (UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
      have := v.exitEpoch.toNat_lt
      change v.exitEpoch.toNat ≤ 2 ^ 64 - 1
      omega)) lower)
  · intro _ j w outside found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    omega
  · intro i v w before found assigned
    have holds := migrated i v w before found
    obtain ⟨-, -, credentials⟩ := holds.kept
    obtain ⟨lower, -, -, -⟩ := holds.epochs
    refine ⟨fun far => ?_, lower, fun compounding => ?_⟩
    · rw [far] at lower
      exact assigned (UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
        have := v.exitEpoch.toNat_lt
        change v.exitEpoch.toNat ≤ 2 ^ 64 - 1
        omega)) lower)
    · simpa only [hasCompoundingWithdrawalCredential, credentials] using compounding

/-- An upgrade keeps the facts about exits, withdrawals and slashings, at every fork. -/
theorem upgradeNext_exitStep {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}} (caps : CapOrder preset)
    (computed : upgradeNext config checks pre = .ok post) :
    ExitStep config pre.state post.val.state := by
  by_cases early : post.val.fork < .pq
  · exact (CapStep.upgrade caps computed early).1.toExitStep
  -- Only the upgrade from Heze reaches PQ.
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToPq_exitStep upgraded
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd (by dsimp only; decide) early
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd (by dsimp only; decide) early
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- The upgrades due at a slot keep the facts about exits, withdrawals and slashings. -/
theorem processUpgrades_exitStep {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (computed : processUpgrades config checks s = .ok t) : ExitStep config s.state t.state :=
  processUpgrades_induction (property := fun u => ExitStep config s.state u.state)
    (fun held stepOk => held.trans (upgradeNext_exitStep caps stepOk)) (ExitStep.refl _) computed

/-- A step of a run keeps the facts about exits, withdrawals and slashings, at every fork. -/
theorem Step.exitStep {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (caps : CapOrder preset) : ExitStep config x.state y.state := by
  cases step with
  | slot ok =>
    -- The slot runs in the fork of the state, then the upgrades due run.
    obtain ⟨state, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    exact (CapStep.advanceSlot slotOk).toExitStep.trans (processUpgrades_exitStep caps upgraded)
  | block engine signed due ok =>
    exact (CapStep.run (Run.nil.snoc (.block engine signed due ok)) caps
      (PqUncrossed.refl _)).1.toExitStep

/-- The lifecycle of the validators, except that a set exit epoch may fall.

The registry only grows, a set activation epoch stays, and a set exit epoch stays set. -/
structure LoweredLifecycle {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop where
  size : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch ≤ v.exitEpoch)

/-- The lifecycle of the validators keeps their exits, so it lowers none. -/
theorem RegistryLifecycle.toLowered {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : RegistryLifecycle s t) : LoweredLifecycle s t where
  size := life.size_le
  validators i v found := by
    obtain ⟨w, read, kept⟩ := life.validators i v found
    refine ⟨w, read, kept.activationEpoch, fun set => ?_⟩
    rw [kept.exitEpoch set]
    exact ⟨set, UInt64.le_refl _⟩

/-- Lowered lifecycles compose. -/
theorem LoweredLifecycle.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : LoweredLifecycle s t)
    (two : LoweredLifecycle t u) : LoweredLifecycle s u where
  size := Nat.le_trans one.size two.size
  validators i v found := by
    obtain ⟨w, read, activation, exit⟩ := one.validators i v found
    obtain ⟨z, read', activation', exit'⟩ := two.validators i w read
    refine ⟨z, read', fun set => ?_, fun set => ?_⟩
    · rw [activation' (by rw [activation set]; exact set), activation set]
    · obtain ⟨still, lower⟩ := exit set
      obtain ⟨still', lower'⟩ := exit' still
      exact ⟨still', UInt64.le_trans lower' lower⟩

/-- The upgrade to PQ keeps activations and lowers exits without unsetting them. -/
theorem upgradeToPq_loweredLifecycle {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    LoweredLifecycle pre after where
  size := (upgradeToPq_exitStep computed).size
  validators i v found := by
    obtain ⟨w, read, holds⟩ := upgradeToPq_validator computed found
    have exits := (upgradeToPq_exitStep computed).exits i v w found read
    exact ⟨w, read, fun _ => holds.activationEpoch, fun set => ⟨(exits set).1, (exits set).2.1⟩⟩

/-- An upgrade keeps the lowered lifecycle of the validators, at every fork. -/
theorem upgradeNext_loweredLifecycle {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    LoweredLifecycle pre.state post.val.state := by
  by_cases early : post.val.fork < .pq
  · exact (registryLifecycle_upgradeNext computed early).toLowered
  -- Only the upgrade from Heze reaches PQ.
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToPq_loweredLifecycle upgraded
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd (by dsimp only; decide) early
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd (by dsimp only; decide) early
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- A step of a run keeps the lowered lifecycle of the validators, at every fork. -/
theorem Step.loweredLifecycle {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    LoweredLifecycle x.state y.state := by
  cases step with
  | slot ok =>
    -- The slot runs in the fork of the state, then the upgrades due run.
    obtain ⟨state, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    exact (registryLifecycle_advanceSlot slotOk).toLowered.trans
      (processUpgrades_induction (property := fun u => LoweredLifecycle state u.state)
        (fun held stepOk => held.trans (upgradeNext_loweredLifecycle stepOk))
        (RegistryLifecycle.refl _).toLowered upgraded)
  | block engine signed due ok =>
    exact (registryLifecycle_processBlock (applySignedBlock_ok ok).2.1).toLowered

/-- A run keeps the lowered lifecycle of the validators, at every fork. -/
theorem Run.loweredLifecycle {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    LoweredLifecycle x.state y.state := by
  induction run with
  | nil => exact (RegistryLifecycle.refl _).toLowered
  | snoc _ step ih => exact ih.trans step.loweredLifecycle

/-- A run keeps the facts about exits, withdrawals and slashings, at every fork. -/
theorem Run.exitStep {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (caps : CapOrder preset) : ExitStep config x.state y.state := by
  induction run with
  | nil => exact ExitStep.refl _
  | snoc _ step ih => exact ih.trans (step.exitStep caps)

end EthLib.Consensus
