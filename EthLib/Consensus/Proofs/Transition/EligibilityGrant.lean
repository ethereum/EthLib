module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: a slot grants eligibility for activation only on `MIN_ACTIVATION_BALANCE`

From Electra the registry updates make a key eligible only with `MIN_ACTIVATION_BALANCE`.

They read the effective balance that the key holds before the slot.

No other step of a slot changes the eligibility of an existing key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Each key of the first registry is in the second, with the same activation eligibility. -/
def EligibilityKept (a b : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), a.validators.data[i]? = some v →
    ∃ w, b.validators.data[i]? = some w ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch

theorem EligibilityKept.refl (a : BeaconState preset fork) : EligibilityKept a a :=
  fun _ v found => ⟨v, found, rfl⟩

theorem EligibilityKept.trans {a b c : BeaconState preset fork} (one : EligibilityKept a b)
    (two : EligibilityKept b c) : EligibilityKept a c := fun i v found => by
  obtain ⟨u, foundB, sameB⟩ := one i v found
  obtain ⟨w, foundC, sameC⟩ := two i u foundB
  exact ⟨w, foundC, sameC.trans sameB⟩

/-- Two registries with the same entries keep the eligibility. -/
theorem EligibilityKept.of_validators {a b : BeaconState preset fork}
    (same : b.validators.data = a.validators.data) : EligibilityKept a b :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl⟩

/-- A write of one key that keeps its eligibility keeps the eligibility of the registry. -/
theorem EligibilityKept.setValidatorAt {a b : BeaconState preset fork} {index : Nat}
    {old new : Validator} (found : getValidatorAt a index = .ok old)
    (set : a.setValidatorAt index new = .ok b)
    (same : new.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    EligibilityKept a b := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read := getValidatorAt_eq_ok_iff.mp found
  intro i v entry
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i equal
    subst equal
    obtain rfl := Option.some.inj (read.symm.trans entry)
    exact ⟨new, rfl, same⟩
  · exact ⟨v, entry, rfl⟩

/-- An epoch stage other than the registry updates keeps the eligibility. -/
theorem eligibilityKept_epochStage {stage : EpochStage} {a b : BeaconState preset fork}
    (run : EpochStage.action config checks stage a = .ok b) (other : stage ≠ .registry) :
    EligibilityKept a b := by
  have edge := EpochStage.action_cases.mp run
  cases stage
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact fun i v found => ⟨v, processPendingDeposits_getElem? edge i v found, rfl⟩
    · subst edge
      exact .refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (EligibilityKept a)
      (fun _ _ _ before ok => before.trans ?_) (.refl a) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, _, _, set⟩ := ok
    exact .setValidatorAt found set rfl
  all_goals exact .of_validators (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩))

/-- The registry updates from a state `ready` keep each effective balance of `ready`.

They make a key eligible only when `ready` holds `MIN_ACTIVATION_BALANCE` for it. -/
def EligibilityGranted (ready s : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v w : Validator), ready.validators.data[i]? = some v →
    s.validators.data[i]? = some w → w.effectiveBalance = v.effectiveBalance ∧
      (v.activationEligibilityEpoch = FAR_FUTURE_EPOCH →
        w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)

theorem EligibilityGranted.refl (ready : BeaconState preset fork) :
    EligibilityGranted ready ready := fun i v w found entry => by
  obtain rfl := Option.some.inj (found.symm.trans entry)
  exact ⟨rfl, fun far set => absurd far set⟩

/-- A write of one validator that keeps its effective balance keeps the grant. -/
theorem EligibilityGranted.setValidatorAt {ready a b : BeaconState preset fork} {index : Nat}
    -- From `ready` to `a`, effective balances stay, and eligibility needs the activation balance.
    {old new : Validator} (held : EligibilityGranted ready a)
    -- The registry of `a` holds `old` at `index`.
    (found : getValidatorAt a index = .ok old)
    -- The write of `new` at `index` takes `a` to `b`.
    (set : a.setValidatorAt index new = .ok b)
    -- The write keeps the effective balance.
    (effective : new.effectiveBalance = old.effectiveBalance)
    -- If only `new` is eligible, the effective balance of `old` is at least the activation balance.
    (granted : old.activationEligibilityEpoch = FAR_FUTURE_EPOCH →
      new.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
      preset.MIN_ACTIVATION_BALANCE ≤ old.effectiveBalance) :
    -- From `ready` to `b`, the same holds.
    EligibilityGranted ready b := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read := getValidatorAt_eq_ok_iff.mp found
  intro i v w entry later
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at later
  split at later
  · rename_i equal
    subst equal
    cases later
    obtain ⟨same, before⟩ := held index v old entry read
    refine ⟨effective.trans same, fun far set => ?_⟩
    by_cases unassigned : old.activationEligibilityEpoch = FAR_FUTURE_EPOCH
    · rw [← same]
      exact granted unassigned set
    · exact before far unassigned
  · exact held i v w entry later

/-- From Electra, an update of one registry entry keeps the grant. -/
theorem EligibilityGranted.updateRegistryEntryElectra {ready a b : BeaconState preset fork}
    {epoch : Epoch} {index : Nat} (electra : .pectra ≤ fork) (held : EligibilityGranted ready a)
    (run : updateRegistryEntryElectra config epoch a index = .ok b) :
    EligibilityGranted ready b := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at run
  obtain ⟨old, found, rest⟩ := run
  split at rest
  · rename_i queued
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at rest
    obtain ⟨_, _, set⟩ := rest
    refine held.setValidatorAt found set rfl fun _ _ => ?_
    simp only [isEligibleForActivationQueue, electra, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at queued
    exact queued.2
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨position, _, exited⟩ := rest
    obtain ⟨validator, foundExit, unchanged | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok exited
    · rw [unchanged.2]
      exact held
    · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
      rw [setValidator_eq_setValidatorAt] at set
      have queuedFound : getValidatorAt queued position.toNat = .ok validator := by
        rw [← getValidator_eq_getValidatorAt, getValidator_of_validators_eq same]
        exact foundExit
      have heldQueued : EligibilityGranted ready queued := fun i v w entry later =>
        held i v w entry (by rw [← same]; exact later)
      exact heldQueued.setValidatorAt queuedFound set rfl fun far set => absurd far set
  split at rest
  · exact held.setValidatorAt found (liftAccessor_ok.mp rest) rfl fun far set => absurd far set
  · cases rest
    exact held

/-- From Electra, an epoch makes a key eligible only on its reserve before the epoch. -/
theorem processEpoch_eligible_reserve {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (run : processEpoch config checks s = .ok t) {i : Nat} {v w : Validator}
    (found : s.validators.data[i]? = some v) (later : t.validators.data[i]? = some w)
    (unassigned : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (eligible : w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) :
    preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance := by
  obtain ⟨ready, registered, beforeRegistry, registry, suffix⟩ := processEpoch_registryCut run
  have validators : ready.validators = s.validators := by
    apply beforeRegistry.transport (fun (a b : BeaconState preset fork) =>
      b.validators = a.validators) (fun _ => rfl) (fun one two => two.trans one)
    intro stage member a b step
    have edge := EpochStage.action_cases.mp step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact edge.validators_eq ⟨nofun, nofun, nofun⟩
  have foundReady : ready.validators.data[i]? = some v := by rw [validators]; exact found
  have granted := processRegistryUpdates_invariant_of_electra electra (EligibilityGranted ready)
    (fun _ _ _ _ _ held step => held.updateRegistryEntryElectra electra step)
    (.refl ready) registry
  have sizes := (sameSizes_processRegistryUpdates registry).1
  have inside : i < registered.validators.data.size := by
    rw [sizes]
    exact (Array.getElem?_eq_some_iff.mp foundReady).1
  have foundRegistered := Array.getElem?_eq_getElem inside
  have kept := suffix.transport EligibilityKept EligibilityKept.refl EligibilityKept.trans
    (fun stage member _ _ step => eligibilityKept_epochStage step (by
      intro registryStage
      subst registryStage
      simp [EpochStage.middleStages, EpochStage.tailStages] at member))
  obtain ⟨w', foundT, same⟩ := kept i _ foundRegistered
  obtain rfl := Option.some.inj (foundT.symm.trans later)
  exact (granted i v _ foundReady foundRegistered).2 unassigned (same ▸ eligible)

/-- From Electra, a slot makes a key eligible only on its reserve before the slot. -/
theorem advanceSlot_eligible_reserve {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (run : advanceSlot config checks s = .ok t) {i : Nat} {v w : Validator}
    (found : s.validators.data[i]? = some v) (later : t.validators.data[i]? = some w)
    (unassigned : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (eligible : w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) :
    preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance := by
  obtain ⟨slotRun, rfl⟩ := advanceSlot_steps run
  obtain ⟨_, cacheEq⟩ := processSlot_ok slotRun.cachedOk
  have foundCached : slotRun.cached.validators.data[i]? = some v := by
    rw [cacheEq]
    exact found
  rcases processEpochIfLastSlot_cases slotRun.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
  · exact processEpoch_eligible_reserve electra epochOk foundCached later unassigned eligible
  · have foundEpoched : slotRun.epoched.validators.data[i]? = some v := by
      rw [same]
      exact foundCached
    obtain rfl := Option.some.inj (foundEpoched.symm.trans later)
    exact absurd unassigned eligible

end EthLib.Consensus
