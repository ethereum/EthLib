module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.BlockStep
-- The proofs use the private trace bounds and the rules for composing them.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
import Batteries.Data.UInt

/-!
# Departure-queue frames

The frames describe which steps keep the exit queue, consolidation queue and partial withdrawals.

Registry coverage relates newly assigned exits to their queue calls.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The calls append their entries, in order, to the queue of partial withdrawals. -/
private def PartialsAppended {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) (calls : List (IndexedDepartureCall preset config)) : Prop :=
  (t.pendingPartialWithdrawals electra).data.toList =
    (s.pendingPartialWithdrawals electra).data.toList ++ calls.filterMap (·.entry)

private theorem PartialsAppended.append {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} {first second : List (IndexedDepartureCall preset config)}
    (one : PartialsAppended electra s t first) (two : PartialsAppended electra t u second) :
    PartialsAppended electra s u (first ++ second) := by
  rw [PartialsAppended, two, one, List.filterMap_append, List.append_assoc]

private theorem PartialsAppended.of_kept {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (kept : (t.pendingPartialWithdrawals electra).data =
      (s.pendingPartialWithdrawals electra).data) :
    PartialsAppended (config := config) electra s t [] := by
  rw [PartialsAppended, kept, List.filterMap_nil, List.append_nil]

private theorem PartialsAppended.kept_left {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} {calls : List (IndexedDepartureCall preset config)}
    (kept : (t.pendingPartialWithdrawals electra).data = (s.pendingPartialWithdrawals electra).data)
    (two : PartialsAppended electra t u calls) : PartialsAppended electra s u calls := by
  rw [PartialsAppended, two, kept]

private theorem PartialsAppended.kept_right {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} {calls : List (IndexedDepartureCall preset config)}
    (one : PartialsAppended electra s t calls)
    (kept : (u.pendingPartialWithdrawals electra).data =
      (t.pendingPartialWithdrawals electra).data) :
    PartialsAppended electra s u calls := by
  rw [PartialsAppended, kept, one]

/-- Tagged calls cover all newly assigned exits of existing registry entries. -/
private def DepartureCoverage {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h)
    (calls : List (IndexedDepartureCall preset config)) : Prop :=
  ∀ i old next, s.validators.data[i]? = some old → t.validators.data[i]? = some next →
    old.exitEpoch = FAR_FUTURE_EPOCH → next.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ called ∈ calls, called.index = some i ∧ called.call.epoch = next.exitEpoch ∧
      called.call.amount = old.effectiveBalance

/-- Accessor-level matching covers every existing index of a registry with 64-bit positions. -/
private theorem DepartureCoverage.of_accessor {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {calls : List (IndexedDepartureCall preset config)}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    (indexable : s.RegistryIndexable)
    -- Each validator index read as `old` in `s` and `next` in `t`, newly exiting, has a call.
    (covered : ∀ other old next, getValidator s other = .ok old →
      getValidator t other = .ok next → old.exitEpoch = FAR_FUTURE_EPOCH →
      next.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ called ∈ calls,
        -- The call of `calls` is tagged with the position of the validator index.
        called.index = some other.toNat ∧
          -- The call gives the exit epoch of `next`.
          called.call.epoch = next.exitEpoch ∧
          -- The call spends the effective balance of `old`.
          called.call.amount = old.effectiveBalance) :
    -- The calls cover every newly assigned exit from `s` to `t`.
    DepartureCoverage s t calls := by
  intro i old next before after unset assigned
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  have small : i < 2 ^ 64 := Nat.lt_of_lt_of_le inside indexable
  have converted : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  have found : getValidator s i.toUInt64 = .ok old := by
    simp only [getValidator, converted, before]
  have read : getValidator t i.toUInt64 = .ok next := by
    simp only [getValidator, converted, after]
  simpa only [converted] using covered i.toUInt64 old next found read unset assigned

/-- Coverage composes while assigned epochs and pre-scheduling effective balances persist. -/
private theorem DepartureCoverage.append {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {first second : List (IndexedDepartureCall preset config)}
    -- The calls `first` cover the new exits from `s` to `t`.
    (one : DepartureCoverage s t first)
    -- The calls `second` cover the new exits from `t` to `u`.
    (two : DepartureCoverage t u second)
    -- From `s` to `t`, each validator stays at its position, with its assigned epochs.
    (lifeOne : RegistryLifecycle s t)
    -- From `t` to `u`, each validator stays at its position, with its assigned epochs.
    (lifeTwo : RegistryLifecycle t u)
    -- From `s` to `t`, each validator of `s` keeps its effective balance.
    (balances : ∀ (i : Nat) (old next : Validator), s.validators.data[i]? = some old →
      t.validators.data[i]? = some next → next.effectiveBalance = old.effectiveBalance) :
    -- The calls `first`, then `second`, cover the new exits from `s` to `u`.
    DepartureCoverage s u (first ++ second) := by
  intro i old last before after unset assigned
  obtain ⟨middle, middleFound, _⟩ := lifeOne.validators i old before
  by_cases pending : middle.exitEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨called, member, index, epoch, amount⟩ :=
      two i middle last middleFound after pending assigned
    exact ⟨called, List.mem_append_right _ member, index, epoch,
      amount.trans (balances i old middle before middleFound)⟩
  · obtain ⟨called, member, index, epoch, amount⟩ :=
      one i old middle before middleFound unset pending
    obtain ⟨later, laterFound, kept⟩ := lifeTwo.validators i middle middleFound
    have same := Option.some.inj (laterFound.symm.trans after)
    subst later
    exact ⟨called, List.mem_append_left _ member, index,
      epoch.trans (kept.exitEpoch pending).symm, amount⟩

/-- Effective-balance preservation supplies the balance premise of coverage composition. -/
private theorem DepartureCoverage.append_of_effectiveKept {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {first second : List (IndexedDepartureCall preset config)}
    -- The calls `first` cover the new exits from `s` to `t`.
    (one : DepartureCoverage s t first)
    -- The calls `second` cover the new exits from `t` to `u`.
    (two : DepartureCoverage t u second)
    -- From `s` to `t`, each validator stays at its position, with its assigned epochs.
    (lifeOne : RegistryLifecycle s t)
    -- From `t` to `u`, each validator stays at its position, with its assigned epochs.
    (lifeTwo : RegistryLifecycle t u)
    -- From `s` to `t`, each position of the registry of `s` keeps its effective balance.
    (balances : ∀ i, i < s.validators.data.size →
      effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i) :
    -- The calls `first`, then `second`, cover the new exits from `s` to `u`.
    DepartureCoverage s u (first ++ second) := by
  apply one.append two lifeOne lifeTwo
  intro i old next before after
  have kept := balances i (Array.getElem?_eq_some_iff.mp before).1
  apply UInt64.toNat_inj.mp
  simpa only [effectiveAt, before, after, Option.map_some, Option.getD_some] using kept

/-- An operation that preserves exit epochs generates no departure charge. -/
private theorem DepartureCoverage.of_exit_epochs {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    (epochs : ∀ (i : Nat) (old next : Validator), s.validators.data[i]? = some old →
      t.validators.data[i]? = some next → next.exitEpoch = old.exitEpoch) :
    DepartureCoverage (config := config) s t [] := by
  intro i old next before after unset assigned
  exact False.elim (assigned ((epochs i old next before after).trans unset))

/-- An unchanged registry needs no departure call. -/
private theorem DepartureCoverage.of_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data) :
    DepartureCoverage (config := config) s t [] := by
  apply DepartureCoverage.of_exit_epochs
  intro i old next before after
  rw [same, before] at after
  cases Option.some.inj after
  rfl

/-- Appending validators preserves the exit epochs of all existing entries. -/
private theorem DepartureCoverage.of_append {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {added : Array Validator}
    (same : t.validators.data = s.validators.data ++ added) :
    DepartureCoverage (config := config) s t [] := by
  apply DepartureCoverage.of_exit_epochs
  intro i old next before after
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  rw [same, Array.getElem?_append_left inside, before] at after
  cases Option.some.inj after
  rfl

/-- Replacing one validator without changing its exit epoch creates no departure. -/
private theorem DepartureCoverage.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {position : Nat} {old next : Validator}
    (found : getValidatorAt s position = .ok old)
    (set : s.setValidatorAt position next = .ok t) (epoch : next.exitEpoch = old.exitEpoch) :
    DepartureCoverage (config := config) s t [] := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  apply DepartureCoverage.of_exit_epochs
  intro i before after read written
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at written
  split at written
  · rename_i same
    subst i
    have oldSame := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans read)
    have nextSame := Option.some.inj written
    subst before after
    exact epoch
  · have same := Option.some.inj (read.symm.trans written)
    subst after
    rfl

/-- A suffix preserving exit epochs keeps coverage without requiring unchanged balances. -/
private theorem DepartureCoverage.suffix {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {calls : List (IndexedDepartureCall preset config)}
    (covered : DepartureCoverage s t calls) (life : RegistryLifecycle s t)
    (epochs : ∀ (i : Nat) (old next : Validator), t.validators.data[i]? = some old →
      u.validators.data[i]? = some next → next.exitEpoch = old.exitEpoch) :
    DepartureCoverage s u calls := by
  intro i old last before after unset assigned
  obtain ⟨middle, middleFound, _⟩ := life.validators i old before
  have same := epochs i middle last middleFound after
  obtain ⟨called, member, index, epoch, amount⟩ :=
    covered i old middle before middleFound unset (same ▸ assigned)
  exact ⟨called, member, index, epoch.trans same.symm, amount⟩

/-- An uncharged suffix preserves earlier coverage even when effective balances change. -/
private theorem DepartureCoverage.suffix_of_empty {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {calls : List (IndexedDepartureCall preset config)}
    (covered : DepartureCoverage s t calls) (empty : DepartureCoverage (config := config) t u [])
    (lifeOne : RegistryLifecycle s t) (lifeTwo : RegistryLifecycle t u) :
    DepartureCoverage s u calls := by
  apply covered.suffix lifeOne
  intro i old next before after
  by_cases pending : old.exitEpoch = FAR_FUTURE_EPOCH
  · by_cases assigned : next.exitEpoch = FAR_FUTURE_EPOCH
    · exact assigned.trans pending.symm
    · obtain ⟨_, member, _⟩ := empty i old next before after pending assigned
      cases member
  · obtain ⟨later, found, kept⟩ := lifeTwo.validators i old before
    have same := Option.some.inj (found.symm.trans after)
    subst later
    exact kept.exitEpoch pending

/-- Deposits append validators or change balances, without assigning existing validators exits. -/
private theorem deposit_coverage {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {before : fork < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    DepartureCoverage (config := config) s t [] := by
  obtain ⟨_, _, _, _, credited⟩ := processDeposit_ok ok
  have applyCoverage {a b : BeaconState preset fork} {key credentials amount signature}
      (applied : applyDeposit config checks a key credentials amount signature = .ok b) :
      DepartureCoverage (config := config) a b [] := by
    rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, admitted⟩, -, rfl⟩ | ⟨early, _⟩
    · exact DepartureCoverage.of_data rfl
    · exact DepartureCoverage.of_data rfl
    · apply DepartureCoverage.of_append
      simpa only [Array.push_eq_append] using addValidatorToRegistry_validators_eq_push admitted
    · exact absurd electra (Nat.not_le_of_lt early)
  exact (applyCoverage credited :)

/-- The effective-balance pass assigns no exits and therefore preserves earlier charge amounts. -/
private theorem effectiveBalances_coverage {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    DepartureCoverage (config := config) s t [] := by
  -- The coverage composes only along a registry lifecycle, so the pass carries both.
  refine (processEffectiveBalanceUpdates_induction
    (fun t => DepartureCoverage (config := config) s t [] ∧ RegistryLifecycle s t)
    (fun a index b before stepped => ?_) ⟨DepartureCoverage.of_data rfl, .refl s⟩ ok).1
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at stepped
  obtain ⟨_, found, _, _, _, _, set⟩ := stepped
  have life : RegistryLifecycle a b := .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨before.1.suffix_of_empty (DepartureCoverage.setValidatorAt found set rfl) before.2 life,
    before.2.trans life⟩

/-- Crediting a pending deposit does not assign an exit to an existing validator. -/
private theorem pendingDeposit_coverage {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) :
    DepartureCoverage (config := config) s t [] := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact DepartureCoverage.of_data rfl
  · exact DepartureCoverage.of_data (congrArg (·.data) (increaseBalance_validators raised))
  · apply DepartureCoverage.of_append
    simpa only [Array.push_eq_append] using addValidatorToRegistry_validators_eq_push added

/-- Pending deposits assign no exits, independently of pending-source provenance. -/
private theorem pendingDeposits_coverage {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks s electra = .ok t) :
    DepartureCoverage (config := config) s t [] := by
  -- The lifecycle of the registry carries the empty coverage across each deposit applied.
  exact (processPendingDeposits_of
    (fun a b => DepartureCoverage (config := config) a b [] ∧ RegistryLifecycle a b)
    (fun a => ⟨.of_data rfl, .refl a⟩)
    (fun one two => ⟨one.1.suffix_of_empty two.1 one.2 two.2, one.2.trans two.2⟩)
    (fun credited => ⟨pendingDeposit_coverage credited,
      registryLifecycle_applyPendingDeposit credited⟩)
    (fun _ _ _ => ⟨.of_data rfl, .of_data rfl⟩) ok).1

private theorem preActivation_departureQueues {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : queuePreActivation s electra index = .ok t) :
    departureQueues electra t = departureQueues electra s := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, _, _, _, setBalance, _, setValidator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setValidator_ok setValidator
  obtain ⟨_, rfl⟩ := setBalance_ok setBalance
  rfl

private theorem compoundingExcess_departureQueues {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : Nat}
    (ok : queueCompoundingExcess s electra index = .ok t) :
    departureQueues electra t = departureQueues electra s := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
  · rfl
  · exact queueExcess_departureQueues electra queueOk

/-- The Electra upgrade sets both departure queues and an empty queue of partial withdrawals. -/
private theorem electra_departure_initialization {s : BeaconState preset .dencun}
    -- The upgrade to Electra takes `s` to `t`.
    {t : BeaconState preset .pectra} (ok : upgradeToElectra config s = .ok t) :
    -- Some epochs `first`, `exitEpoch` and some balances `exitRate`, `consolidationRate`.
    ∃ first exitEpoch exitRate consolidationRate,
      -- The epoch `first` is the activation exit epoch of the current epoch of `s`.
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first ∧
      -- The epoch `exitEpoch` is one past the max of `first` and the assigned exit epochs of `s`.
      Uint64.addChecked (s.validators.data.foldl (init := first) fun latest validator =>
        if validator.exitEpoch = FAR_FUTURE_EPOCH then latest else max latest validator.exitEpoch)
        1 = .ok exitEpoch ∧
      -- The fields are `exitEpoch`, `exitRate`, `first`, `consolidationRate` and an empty queue.
      departureQueues (by decide) t = (exitEpoch, exitRate, first, consolidationRate, #[]) := by
  simp only [upgradeToElectra, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
  obtain ⟨first, firstOk, exitEpoch, exitOk, exitRate, _, consolidationRate, _, middle,
    queued, compounded⟩ := ok
  -- The two folds keep all five fields.
  have one := foldlM_ok_invariant
    (fun u => departureQueues (by decide) u = (exitEpoch, exitRate, first, consolidationRate, #[]))
    (fun a i b kept step => (preActivation_departureQueues (by decide) step).trans kept)
    rfl queued
  have two := foldlM_ok_invariant
    (fun u => departureQueues (by decide) u = (exitEpoch, exitRate, first, consolidationRate, #[]))
    (fun a i b kept step => (compoundingExcess_departureQueues (by decide) step).trans kept)
    one compounded
  exact ⟨first, exitEpoch, exitRate, consolidationRate, firstOk, exitOk, two⟩

/-- Both initialized departure queues open strictly after the crossing epoch. -/
private theorem electra_departure_epochs {s : BeaconState preset .dencun}
    {t : BeaconState preset .pectra} (ok : upgradeToElectra config s = .ok t) :
    (getCurrentEpoch s).toNat < (t.earliestExitEpoch (by decide)).toNat ∧
    (getCurrentEpoch s).toNat < (t.earliestConsolidationEpoch (by decide)).toNat := by
  obtain ⟨first, exitEpoch, exitRate, consolidationRate, firstOk, exitOk, queues⟩ :=
    electra_departure_initialization ok
  have firstEq := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have latest : ∀ (vs : List Validator) (start : Epoch),
      start.toNat ≤ (vs.foldl (fun latest validator =>
        if validator.exitEpoch = FAR_FUTURE_EPOCH then latest else max latest validator.exitEpoch)
        start).toNat := by
    intro vs
    induction vs with
    | nil => intro start; exact Nat.le_refl _
    | cons v rest ih =>
      intro start
      have restLe := ih (if v.exitEpoch = FAR_FUTURE_EPOCH then start
        else max start v.exitEpoch)
      simp only [List.foldl_cons]
      apply Nat.le_trans _ restLe
      split
      · exact Nat.le_refl _
      · rw [UInt64.toNat_max]; exact Nat.le_max_left _ _
  have bound := latest s.validators.data.toList first
  rw [Array.foldl_toList] at bound
  have exitEq := (Uint64.addChecked_ok_iff.mp exitOk).2
  have exitField := congrArg Prod.fst queues
  have consolidationField := congrArg (fun q => q.2.2.1) queues
  change t.earliestExitEpoch (by decide) = exitEpoch at exitField
  change t.earliestConsolidationEpoch (by decide) = first at consolidationField
  rw [exitField, consolidationField]
  simp only [UInt64.reduceToNat] at exitEq
  have firstBefore : (getCurrentEpoch s).toNat < first.toNat := by omega
  refine ⟨firstBefore.trans_le ?_, firstBefore⟩
  rw [exitEq]
  exact bound.trans (Nat.le_add_right _ _)

/-- Processing pending transfers never replenishes either departure queue. -/
private theorem processPendingConsolidations_departureQueues {fork : Fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (ok : processPendingConsolidations s electra = .ok t) :
    departureQueues electra t = departureQueues electra s := by
  obtain ⟨-, _, _, _, processed, -, rfl⟩ := processPendingConsolidations_eq ok
  exact passPendingConsolidations_departureQueues electra processed

private theorem inactivity_departureQueues {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {altair : .altair ≤ fork}
    (ok : processInactivityUpdates config s altair = .ok t) :
    departureQueues electra t = departureQueues electra s := by
  unfold processInactivityUpdates at ok
  split at ok
  · cases ok; rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    rfl

/-- From Electra, every epoch stage except registry updates keeps both departure queues. -/
private theorem epochStage_departureQueues {fork : Fork} {stage : EpochStage}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .registry) :
    departureQueues electra t = departureQueues electra s := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  cases stage <;> simp only [EpochStage.Edge, electra, capella, altair,
    ↓reduceDIte] at edge
  case registry => exact absurd rfl other
  case justification => exact justification_departureQueues electra edge
  case inactivity => exact inactivity_departureQueues electra edge
  case rewards => exact rewards_departureQueues electra edge
  case slashings => exact slashingPenalties_departureQueues electra edge
  case eth1Reset =>
    split at edge
    · unfold processEth1DataReset at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · exact edge ▸ rfl
  case pendingDeposits => exact pendingDeposits_departureQueues electra edge
  case pendingConsolidations => exact processPendingConsolidations_departureQueues electra edge
  case effectiveBalances => exact effectiveBalances_departureQueues electra edge
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals rfl
  case participation =>
    subst edge
    rfl
  case syncCommittees =>
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals rfl
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl
  -- From Gloas, the builder payments write only builder fields.
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      rfl
    · exact edge ▸ rfl
  -- From Gloas, the window of payload committees writes only that window.
  case ptcWindow =>
    split at edge
    · rename_i gloas
      rw [processPtcWindow_eq] at edge
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl
  case aggregationWindow =>
    split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      rfl
    · exact edge ▸ rfl

/-- Every epoch stage except registry updates assigns no exit and keeps the registry entries. -/
private theorem epochStage_coverage {fork : Fork} {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry) :
    DepartureCoverage (config := config) s t [] ∧ RegistryLifecycle s t := by
  cases stage
  case registry => exact absurd rfl other
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact ⟨pendingDeposits_coverage edge, registryLifecycle_processPendingDeposits edge⟩
    · exact edge ▸ ⟨.of_data rfl, .refl _⟩
  case effectiveBalances =>
    exact ⟨effectiveBalances_coverage edge, registryLifecycle_processEffectiveBalanceUpdates edge⟩
  all_goals
    have same := congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)
    exact ⟨.of_data same, .of_data same⟩

/-- A registry update either preserves both queues or executes an ejection's exit call. -/
private theorem registryEntry_departureQueues {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {activation : Epoch} {index : Nat}
    (ok : updateRegistryEntryElectra config activation s index = .ok t) :
    departureQueues electra t = departureQueues electra s ∨
      ∃ validatorIndex, initiateValidatorExit config s validatorIndex = .ok t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨epoch, _, set⟩ := ok
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact .inl rfl
  · split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨validatorIndex, _, exited⟩ := ok
      exact .inr ⟨validatorIndex, exited⟩
    · split at ok
      · obtain ⟨_, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp ok)
        exact .inl rfl
      · cases ok
        exact .inl rfl

/-- Before Gloas every successful exit rate is bounded by the configured shared cap. -/
private theorem exitChurnLimitAtFork_le_cap {fork : Fork} {s : BeaconState preset fork}
    {rate : Gwei}
    (early : fork < .glamsterdam) (ok : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  simp only [exitChurnLimitAtFork, notGloas, ↓reduceIte, getActivationExitChurnLimit,
    bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨whole, _, rfl⟩ := ok
  exact UInt64.le_iff_toNat_le.mp Std.min_le_left

/-- The exit churn limit of a state is at most a bound, whenever it is computed. -/
private def ExitRateBelow (config : Config) {fork : Fork} (exitCap : Nat)
    (s : BeaconState preset fork) : Prop :=
  ∀ rate : Gwei, exitChurnLimitAtFork config s = .ok rate → rate.toNat ≤ exitCap

/-- Before Gloas, every state keeps its exit churn limit below the shared cap. -/
private theorem ExitRateBelow.of_max {fork : Fork} (early : fork < .glamsterdam)
    (s : BeaconState preset fork) :
    ExitRateBelow config config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat s :=
  fun _ ok => exitChurnLimitAtFork_le_cap early ok

private theorem exitUpdate_consolidationFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {amount : Gwei} {epoch : Epoch}
    (ok : computeExitEpochAndUpdateChurn config s electra amount = .ok (t, epoch)) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
  rfl

private theorem initiateExit_consolidationFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  obtain ⟨v, _, unchanged | ⟨_, queued, epoch, _, scheduled, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]
  · have called : computeExitEpochAndUpdateChurn config (removeValidatorPqRegistration s index)
        electra v.effectiveBalance = .ok (queued, epoch) := by
      simpa only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] using scheduled
    obtain ⟨_, rfl⟩ := setValidator_ok set
    change (departureQueues electra queued).2.2 = (departureQueues electra s).2.2
    exact (exitUpdate_consolidationFrame electra called :)

private structure SitePrefix {fork : Fork} (s t : BeaconState preset fork) : Prop where
  grows : s.validators.data.size ≤ t.validators.data.size
  active : ActiveStep s t
  effective : EffectiveKept s t

private theorem SitePrefix.refl {fork : Fork} (s : BeaconState preset fork) : SitePrefix s s :=
  ⟨Nat.le_refl _, .refl _, EffectiveKept.refl _⟩

private theorem SitePrefix.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : SitePrefix s t) (two : SitePrefix t u) : SitePrefix s u :=
  ⟨Nat.le_trans one.grows two.grows, one.active.trans two.active,
    EffectiveKept.trans one.effective two.effective one.grows⟩

private theorem SitePrefix.fold {fork : Fork} {α : Type}
    {action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (kept : ∀ s a t, action s a = .ok t → SitePrefix s t)
    {s t : BeaconState preset fork} {items : List α}
    (ok : items.foldlM action s = .ok t) : SitePrefix s t :=
  foldlM_ok_rel SitePrefix SitePrefix.refl (fun one two => one.trans two) kept ok

/-- A step that keeps the slot, the activity and the effective balances keeps the exit churn limit.

At every fork the limit reads only the total active balance of the current epoch. -/
private theorem ExitRateBelow.of_prefix {fork : Fork} {s t : BeaconState preset fork}
    {exitCap : Nat} (kept : SitePrefix s t)
    (below : ExitRateBelow config exitCap s) : ExitRateBelow config exitCap t := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, kept.active.1]
  have total := total_active_congr
    (kept.active.2.mono (getCurrentEpoch_le_activityFixedEpoch s)) epoch kept.effective
  intro rate computed
  apply below rate
  rw [← computed]
  simp only [exitChurnLimitAtFork, getExitChurnLimit, getActivationExitChurnLimit,
    getBalanceChurnLimit, total]

/-- A state with the same registry and slot has the same exit churn limit. -/
private theorem ExitRateBelow.of_validators {fork : Fork} {s t : BeaconState preset fork}
    {exitCap : Nat}
    (validators : t.validators.data = s.validators.data) (slot : t.slot = s.slot)
    (below : ExitRateBelow config exitCap s) : ExitRateBelow config exitCap t :=
  ExitRateBelow.of_prefix
    ⟨Nat.le_of_eq (congrArg Array.size validators).symm,
      ActiveStep.of_validators validators slot, effectiveKept_data validators⟩ below

/-- From Electra, the upgrades to Fulu, Gloas and Heze carry the departure queues and registry. -/
private theorem upgrades_departureQueues {s t : ForkedBeaconState preset}
    -- The fork of `s` is Electra or later.
    (electra : .pectra ≤ s.fork) (within : PqUncrossed s.fork t.fork)
    -- The upgrades due take `s` to `t`.
    (ok : processUpgrades config checks s = .ok t)
    -- The fork of `t` is Electra or later.
    (targetElectra : .pectra ≤ t.fork) :
    -- The departure queues and the partial withdrawals stay.
    departureQueues targetElectra t.state = departureQueues electra s.state ∧
      -- The registry stays.
      t.state.validators.data = s.state.validators.data ∧
      -- The balances stay.
      t.state.balances.data = s.state.balances.data ∧
      -- The pending consolidations stay.
      (t.state.pendingConsolidations targetElectra).data =
        (s.state.pendingConsolidations electra).data := by
  rcases within with beforePq | late
  swap
  · obtain rfl := processUpgrades_eq_of_pq_le ok late
    exact ⟨rfl, rfl, rfl, rfl⟩
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have nextElectra := Nat.le_trans electra (Nat.le_of_lt next.property)
    have nextEarly := Nat.lt_of_le_of_lt (processUpgrades_fork_le rest) beforePq
    obtain ⟨queues, registry, balances, pending⟩ :=
      ih next nextElectra rest targetElectra beforePq
    rw [queues, registry, balances, pending]
    obtain ⟨fork, state⟩ := s
    -- The upgrade from Heze reaches PQ, which the run does not.
    have notHegota : fork ≠ .hegota := by
      rintro rfl
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, -, rfl⟩ := nextOk
      exact absurd nextEarly (Nat.lt_irrefl _)
    have forkCases : fork = .pectra ∨ fork = .fusaka ∨ fork = .glamsterdam := by
      change Fork.pectra ≤ fork at electra
      cases fork <;> simp_all (config := { decide := true })
      all_goals cases nextOk
    rcases forkCases with rfl | rfl | rfl
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      refine ⟨?_, (upgradeToFulu_spec upgraded).1, (upgradeToFulu_spec upgraded).2.1, ?_⟩
      all_goals
        simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
        obtain ⟨_, _, rfl⟩ := upgraded
        rfl
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      refine ⟨?_, (upgradeToGloas_spec upgraded).1, (upgradeToGloas_spec upgraded).2.1,
        (upgradeToGloas_kept upgraded).2.1⟩
      unfold upgradeToGloas at upgraded
      obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
      obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
      -- Onboarding the builders changes only the builders and the pending deposits.
      obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
      rfl
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      rw [upgradeToHeze_ok_iff.mp upgraded]
      exact ⟨rfl, rfl, rfl, rfl⟩
  | case2 s notDue => cases ok; exact ⟨rfl, rfl, rfl, rfl⟩

/-- From Electra, the upgrades of a slot that do not cross into PQ keep the registry.

The upgrades to Fulu, Gloas and Heze carry the validators as they are. -/
theorem processUpgrades_validators_of_electra {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork) (within : PqUncrossed s.fork t.fork)
    (ok : processUpgrades config checks s = .ok t) :
    t.state.validators.data = s.state.validators.data :=
  (upgrades_departureQueues electra within ok
    (Nat.le_trans electra (processUpgrades_fork_le ok))).2.1

private theorem sitePrefixPreRequestLaws {fork : Fork} :
    BlockPreRequestLaws config checks (@SitePrefix preset fork) where
  refl := SitePrefix.refl
  trans := SitePrefix.trans
  proposerSlashing := fun ok => ⟨(frame_processProposerSlashing ok).registryGrows,
    activeStep_processProposerSlashing ok, effectiveKept_proposerSlashing ok⟩
  attesterSlashing := fun ok => ⟨(frame_processAttesterSlashing ok).registryGrows,
    activeStep_processAttesterSlashing ok, effectiveKept_attesterSlashing ok⟩
  attestation := fun ok => ⟨(frame_processAttestation ok).registryGrows,
    activeStep_processAttestation ok,
    effectiveKept_data (congrArg (·.data) (processAttestation_registry ok).1)⟩
  deposit := fun ok => ⟨(frame_processDeposit ok).registryGrows,
    activeStep_processDeposit ok, effectiveKept_processDeposit ok⟩
  initiateValidatorExit := fun ok => ⟨(frame_initiateValidatorExit ok).registryGrows,
    activeStep_initiateValidatorExit ok, effectiveKept_exit ok⟩
  setValidatorAt := by
    intro a _ _ old new address found written _ credentials
    subst new
    have active : ∀ epoch ≤ activityFixedEpoch a,
        isActiveValidator
          { old with withdrawalCredentials := eth1WithdrawalCredentials address } epoch =
          isActiveValidator old epoch := by
      intro _ _
      simp only [isActiveValidator]
    exact ⟨Nat.le_of_eq (sameSizes_setValidatorAt written).1.symm,
      activeStep_setValidatorAt found active written,
      effectiveKept_setValidatorAt found written rfl⟩

/-- The header, execution, randao and eth1 data of a block keep the registry and activity.

From Heze no eth1 data step runs. -/
private theorem blockHead_sitePrefix {fork : Fork} {engine : ExecutionEngine preset fork}
    {s : BeaconState preset fork} {block : BeaconBlock preset fork} (bellatrix : .bellatrix ≤ fork)
    (run : StateBeforeOperationsRun config checks engine s block) :
    SitePrefix run.parented run.result := by
  have headedOk := run.headedOk
  have executedOk := run.executedOk bellatrix
  have revealedOk := run.revealedOk
  have head : SitePrefix run.parented run.headed := by
    refine ⟨(frame_processBlockHeader headedOk).registryGrows,
      activeStep_processBlockHeader headedOk, ?_⟩
    obtain ⟨_, _, same⟩ := processBlockHeader_eq headedOk
    rw [same]
    exact EffectiveKept.refl _
  have execution : SitePrefix run.headed run.executed :=
    ⟨(frame_processBlockExecution executedOk).registryGrows,
      activeStep_processBlockExecution executedOk,
      effectiveKept_data (congrArg (·.data) (processBlockExecution_validators executedOk))⟩
  have randao : SitePrefix run.executed run.revealed := by
    refine ⟨(frame_processRandao revealedOk).registryGrows,
      activeStep_processRandao revealedOk, ?_⟩
    obtain ⟨_, same⟩ := processRandao_eq revealedOk
    rw [same]
    exact EffectiveKept.refl _
  have vote : SitePrefix run.revealed run.voted := by
    by_cases before : fork < .hegota
    · have votedOk := run.votedOk before
      refine ⟨(frame_processEth1Data votedOk).registryGrows,
        activeStep_processEth1Data votedOk, ?_⟩
      obtain ⟨_, _, rest⟩ := processEth1Data_eq votedOk
      exact effectiveKept_data (congrArg (·.validators.data) rest)
    · rw [run.votedSkipped (Nat.le_of_not_lt before)]
      exact SitePrefix.refl _
  exact head.trans (execution.trans (randao.trans vote))

private theorem slashing_consolidationFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  obtain ⟨exited, initiated, frame⟩ := slashValidator_departureQueues electra ok
  exact (congrArg (fun q => q.2.2) frame).trans
    (initiateExit_consolidationFrame electra initiated)

private theorem proposerSlashing_consolidationFrame {fork : Fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slashing_consolidationFrame electra slashed

private theorem attesterSlashing_consolidationFrame {fork : Fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s slashing = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  have foldedOk := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel
    (fun a b => (departureQueues electra b).2.2 = (departureQueues electra a).2.2)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ slashed => slashing_consolidationFrame electra slashed) foldedOk

/-- A withdrawal request keeps the consolidation queue, and may add a partial withdrawal. -/
private theorem withdrawalRequest_consolidationFrame {fork : Fork}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork) {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    ((departureQueues electra t).2.2.1, (departureQueues electra t).2.2.2.1) =
      ((departureQueues electra s).2.2.1, (departureQueues electra s).2.2.2.1) := by
  rcases withdrawalRequest_cases ok with rfl | ⟨index, _, _, initiated⟩ | ⟨index, v, owed, _, paid⟩
  · rfl
  · have frame := initiateExit_consolidationFrame electra initiated
    rw [frame]
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at paid
    obtain ⟨_, _, _, _, paid⟩ := paid
    split at paid
    · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at paid
      obtain ⟨⟨queued, epoch⟩, called, _, _, _, _, rfl⟩ := paid
      have frame := exitUpdate_consolidationFrame electra called
      change ((departureQueues electra queued).2.2.1, (departureQueues electra queued).2.2.2.1) = _
      rw [frame]
    · cases paid; rfl

private theorem epoch_consolidationFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (ok : processEpoch config checks s = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  apply (processEpoch_trace ok).transport
    (fun a b => (departureQueues electra b).2.2 = (departureQueues electra a).2.2)
    (fun _ => rfl) (fun one two => two.trans one)
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  cases k
  case registry =>
    simp only [EpochStage.Edge] at edge
    refine processRegistryUpdates_invariant_of_electra electra
      (fun t => (departureQueues electra t).2.2 = (departureQueues electra a).2.2)
      ?_ rfl edge
    intro _ _ c index d kept stepped
    rcases registryEntry_departureQueues electra stepped with frame | ⟨_, initiated⟩
    · exact (congrArg (fun q => q.2.2) frame).trans kept
    · exact (initiateExit_consolidationFrame electra initiated).trans kept
  all_goals exact congrArg (fun q => q.2.2) (epochStage_departureQueues electra edge nofun)

private theorem slot_consolidationFrame {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (ok : advanceSlot config checks s = .ok t) :
    (departureQueues electra t).2.2 = (departureQueues electra s).2.2 := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cachedFrame : (departureQueues electra run.cached).2.2 =
      (departureQueues electra s).2.2 := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    exact cachedEq ▸ rfl
  change (departureQueues electra run.epoched).2.2 = (departureQueues electra s).2.2
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact (epoch_consolidationFrame electra advance).trans cachedFrame
  · rw [same]
    exact cachedFrame

/-- Before Gloas, a block keeps the registry outside its operations, and its sync the queues. -/
private theorem block_departure_parts {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Some states `voted` and `operated` sit between the stages.
    ∃ voted operated,
      -- The input stage takes `s` to `voted`.
      OperationsInput config checks engine s block voted ∧
      -- The operations take `voted` to `operated`.
      processOperations config checks voted block.body s.latestBlockHeader.slot = .ok operated ∧
      -- The input stage keeps the registry.
      voted.validators = s.validators ∧
      -- The sync aggregate keeps the registry.
      t.validators = operated.validators ∧
      -- The sync aggregate keeps the departure queues and the partial withdrawals.
      departureQueues electra t = departureQueues electra operated := by
  obtain ⟨voted, operated, started, operations, -, head, -, finish⟩ :=
    processBlock_parts_of
      (fun a b => b.validators = a.validators)
      (fun _ _ => True)
      (fun a b => b.validators = a.validators ∧
        departureQueues electra b = departureQueues electra a)
      (fun started => started.validators_eq early)
      (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩)
      (fun synced => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ⟨rfl, rfl⟩) ok
  exact ⟨voted, operated, started, operations, head, finish⟩

/-- A step within one epoch keeps every existing effective balance. -/
theorem step_same_epoch_effective {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (epoch : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ i, i < x.state.validators.data.size → effectiveAt y i = effectiveAt x i :=
  Run.effectiveKept_of_same_epoch (Run.nil.snoc step) epoch

/-- A run inside one epoch keeps every existing effective balance.

Blocks keep them at every fork, and a slot inside the epoch runs no epoch transition.

The slot is not an epoch boundary, so it runs no upgrade. -/
theorem run_same_epoch_effective {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (epoch : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ i, i < x.state.validators.data.size → effectiveAt y i = effectiveAt x i :=
  Run.effectiveKept_of_same_epoch tail epoch

/-- Upgrades from Electra preserve the registry, the balances and the pending consolidations.

The upgrades must not cross into PQ. -/
theorem processUpgrades_retained_data {preset : Preset} {config : Config}
    {checks : SignatureChecks} {s t : ForkedBeaconState preset}
    -- The fork of `s` is Electra or later.
    (electra : .pectra ≤ s.fork) (within : PqUncrossed s.fork t.fork)
    -- The upgrades due take `s` to `t`.
    (ok : processUpgrades config checks s = .ok t)
    -- The fork of `t` is Electra or later.
    (targetElectra : .pectra ≤ t.fork) :
    -- The registry stays.
    t.state.validators.data = s.state.validators.data ∧
      -- The balances stay.
      t.state.balances.data = s.state.balances.data ∧
      -- The pending consolidations stay.
      (t.state.pendingConsolidations targetElectra).data =
        (s.state.pendingConsolidations electra).data :=
  (upgrades_departureQueues electra within ok targetElectra).2

end EthLib.Consensus.DirectSafety
