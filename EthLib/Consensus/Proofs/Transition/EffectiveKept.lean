module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Base.Proofs.Nat
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.UpgradeHysteresis
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.EpochPending
import Batteries.Data.UInt

/-!
# Effective-balance changes from the actual balance path

A block operation keeps the effective balance of every validator that existed before it.

A whole block keeps them, at every fork.

Registry updates keep them as well.

Only rewards, slashings and the two pending stages can change the balances.

An effective-balance update never raises the larger of the effective and the actual balance.

Loss uses initial slack, balance debits and rounding.

Gain uses initial excess and credits.

The effective-balance update of an epoch reads its intermediate balance, before later upgrades.

So the balance path of a slot holds that intermediate state, not just its endpoints.

A validator admitted along a run starts with an effective balance funded by its own balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The effective balance at a registry position, or zero past the end of the registry. -/
def effectiveAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position, or zero past the end of the balances. -/
def actualBalanceAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.balances.data[i]?).map (·.toNat)).getD 0

/-- A balance increase adds its amount at its own index and keeps every other balance. -/
theorem actualBalanceAt_increaseBalance {fork : Fork} {u w : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : increaseBalance u index delta = .ok w)
    (j : Nat) : actualBalanceAt ⟨fork, w⟩ j =
      actualBalanceAt ⟨fork, u⟩ j + if index.toNat = j then delta.toNat else 0 := by
  cases found : u.balances.data[j]? with
  | none =>
    obtain ⟨inside, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
    have apart : index.toNat ≠ j := by
      rintro rfl
      rw [Array.getElem?_eq_getElem inside] at found
      cases found
    simp [actualBalanceAt, BeaconState.putBalance, found, apart]
  | some balance =>
    obtain ⟨raised, located, value⟩ := balance_increaseBalance computed found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some, value]

/-- A balance decrease subtracts its amount at its own index and keeps every other balance. -/
theorem actualBalanceAt_decreaseBalance {fork : Fork} {u w : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : decreaseBalance u index delta = .ok w)
    (j : Nat) : actualBalanceAt ⟨fork, w⟩ j =
      actualBalanceAt ⟨fork, u⟩ j - if index.toNat = j then delta.toNat else 0 := by
  cases found : u.balances.data[j]? with
  | none =>
    obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
    have apart : index.toNat ≠ j := by
      rintro rfl
      rw [Array.getElem?_eq_getElem inside] at found
      cases found
    simp [actualBalanceAt, BeaconState.putBalance, found, apart]
  | some balance =>
    obtain ⟨lowered, located, value⟩ := balance_decreaseBalance computed found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some, value]
    split <;> omega

/-- Appending a balance keeps every balance below and reads the new one at the end. -/
theorem actualBalanceAt_push {fork : Fork} {s t : BeaconState preset fork}
    {balance : Gwei}
    (pushed : t.balances.data = s.balances.data.push balance) (i : ℕ) :
    actualBalanceAt ⟨fork, t⟩ i = if i = s.balances.data.size then balance.toNat
      else actualBalanceAt ⟨fork, s⟩ i := by
  simp only [actualBalanceAt, pushed, Array.getElem?_push]
  split
  · simp
  · rfl

/-- Include the state before fork upgrades, where the effective balance was last updated. -/
def _root_.EthLib.Consensus.Step.balancePath {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    List (ForkedBeaconState preset) :=
  match step with
  | .block _ _ _ _ => [x, y]
  | .slot _ => match (advanceSlot config checks x.state).toOption with
    | none => [x, y]
    -- The effective-balance update of an epoch reads its intermediate balance, before upgrades.
    --
    -- So the path of a slot holds that intermediate state, not just its endpoints.
    | some s => [x, ⟨x.fork, s⟩, y]

/-- The balance path of a run joins the paths of its steps. -/
def _root_.EthLib.Consensus.Run.balancePath {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List (ForkedBeaconState preset)
  | _, .nil => [x]
  | _, .snoc pre step => pre.balancePath ++ step.balancePath

/-- A state on the balance path of a run is a state of the run, or the state inside a slot step. -/
theorem Run.mem_balancePath_split {z w : ForkedBeaconState preset}
    -- A run from `z` to `w`, and a state `p` on its balance path.
    (r : Run config checks z w) {p : ForkedBeaconState preset} (member : p ∈ r.balancePath) :
    -- The run splits at `p` into a run to `p` and a run from it.
    (∃ (rp : Run config checks z p) (rest : Run config checks p w), r = rp.append rest) ∨
    -- Or the run has a slot step from `q` to `n` between a run to `q` and a run from `n`.
    (∃ (q n : ForkedBeaconState preset) (rq : Run config checks z q)
      (ok : advanceSlotAcross config checks q = .ok n) (rest : Run config checks n w)
      (adv : BeaconState preset q.fork), r = (rq.snoc (Step.slot ok)).append rest ∧
        -- The slot and its epoch transition take `q` to `adv`.
        advanceSlot config checks q.state = .ok adv ∧
        -- The state `p` is `adv`.
        p = ⟨q.fork, adv⟩ ∧
        -- The upgrades then take `adv` to `n`.
        processUpgrades config checks ⟨q.fork, adv⟩ = .ok n) := by
  induction r with
  | nil =>
    simp only [Run.balancePath, List.mem_singleton] at member
    subst member
    exact .inl ⟨.nil, .nil, rfl⟩
  | @snoc q last pre step ih =>
    simp only [Run.balancePath, List.mem_append] at member
    rcases member with member | member
    · rcases ih member with ⟨rp, rest, eq⟩ | ⟨q', n, rq, ok, rest, adv, eq, advanced, hp, up⟩
      · exact .inl ⟨rp, rest.snoc step, by rw [eq]; rfl⟩
      · exact .inr ⟨q', n, rq, ok, rest.snoc step, adv, by rw [eq]; rfl, advanced, hp, up⟩
    · cases step with
      | block engine signed due ok =>
        simp only [Step.balancePath, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact .inl ⟨pre, (Run.nil.snoc (.block engine signed due ok)), rfl⟩
        · exact .inl ⟨pre.snoc (.block engine signed due ok), .nil, rfl⟩
      | slot ok =>
        obtain ⟨adv, advOk, upgrades⟩ := bind_ok_iff.mp ok
        simp only [Step.balancePath, advOk, Except.toOption, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl | rfl
        · exact .inl ⟨pre, (Run.nil.snoc (.slot ok)), rfl⟩
        · exact .inr ⟨_, last, pre, ok, .nil, adv, rfl, advOk, rfl, upgrades⟩
        · exact .inl ⟨pre.snoc (.slot ok), .nil, rfl⟩

/-- From a state on the balance path of a run to its end, no cap of an existing validator falls. -/
theorem Run.validatorCap_mono_of_mem_balancePath {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (i : Nat)
    {p : ForkedBeaconState preset} (member : p ∈ run.balancePath) (u : Validator)
    (found : p.state.validators.data[i]? = some u) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      maxEffectiveBalanceAtFork preset p.fork u ≤
        maxEffectiveBalanceAtFork preset y.fork w := by
  rcases run.mem_balancePath_split member with ⟨_, rest, -⟩ | ⟨_, _, _, _, rest, _, -, -, rfl, up⟩
  · exact rest.validatorCap_mono caps i u found
  · -- The state inside a slot reaches the end through the upgrades of the slot.
    obtain ⟨w, read, le⟩ := processUpgrades_validatorCap_mono caps up i u found
    obtain ⟨z, read', le'⟩ := rest.validatorCap_mono caps i w read
    exact ⟨z, read', UInt64.le_trans le le'⟩

/-- A step's balance path starts at its start and ends at its end. -/
theorem Step.balancePath_ends {m n : ForkedBeaconState preset}
    (step : Step config checks m n) :
    step.balancePath.head? = some m ∧ step.balancePath.getLast? = some n := by
  cases step with
  | block => simp [Step.balancePath]
  | slot ok =>
    simp only [Step.balancePath]
    split <;> simp

/-- A run's balance path starts at its start and ends at its end. -/
theorem Run.balancePath_ends {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.balancePath.head? = some x ∧ run.balancePath.getLast? = some y := by
  induction run with
  | nil => simp [Run.balancePath]
  | snoc pre step ih =>
    have ends := Step.balancePath_ends step
    simp only [Run.balancePath, List.head?_append, List.getLast?_append, ih.1, ends.2]
    simp

/-- The balance path of an appended run.

The second path loses its first state, which is the first path's last. -/
theorem Run.balancePath_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (rest : Run config checks m y) :
    (pre.append rest).balancePath = pre.balancePath ++ rest.balancePath.tail := by
  induction rest with
  | nil => simp [Run.append, Run.balancePath]
  | snoc rest step ih =>
    simp only [Run.append, Run.balancePath, ih, List.append_assoc]
    obtain ⟨head, _⟩ := Run.balancePath_ends rest
    cases h : rest.balancePath with
    | nil => simp [h] at head
    | cons a l => simp

/-- The source of a step belongs to the balance path of its run. -/
theorem Run.source_mem_balancePath {x y z w : ForkedBeaconState preset} {r : Run config checks x y}
    {st : Step config checks z w} (member : r.Contains st) : z ∈ r.balancePath := by
  obtain ⟨pre, post, split⟩ := r.contains_split st member
  rw [split, Run.balancePath_append]
  refine List.mem_append_left _ ?_
  simp only [Run.balancePath, List.mem_append]
  exact .inr (List.mem_of_mem_head? (Step.balancePath_ends st).1)

/-- A run that extends to a run ending in a step is that whole run, or extends to its prefix. -/
theorem Run.prefix_snoc {x m k n : ForkedBeaconState preset}
    (p : Run config checks x m) (r : Run config checks m n)
    (q : Run config checks x k) (step : Step config checks k n)
    (split : p.append r = q.snoc step) :
    (m = n ∧ HEq p (q.snoc step)) ∨ ∃ r' : Run config checks m k, p.append r' = q := by
  cases r with
  | nil => exact .inl ⟨rfl, heq_of_eq split⟩
  | snoc r' last =>
    simp only [Run.append] at split
    injection split with middle _ prefixEq _
    subst middle
    exact .inr ⟨r', eq_of_heq prefixEq⟩

/-- Two runs with a common extension are ordered: one extends the other. -/
theorem Run.prefix_total_of {x m1 m2 : ForkedBeaconState preset}
    (p1 : Run config checks x m1) (p2 : Run config checks x m2) :
    ∀ {y : ForkedBeaconState preset} (r2 : Run config checks m2 y)
      (r1 : Run config checks m1 y), p1.append r1 = p2.append r2 →
    (∃ r : Run config checks m1 m2, p1.append r = p2) ∨
      ∃ r : Run config checks m2 m1, p2.append r = p1 := by
  intro y r2
  induction r2 with
  | nil => exact fun r1 same => .inl ⟨r1, same⟩
  | snoc r2 last ih =>
    intro r1 same
    simp only [Run.append] at same
    rcases Run.prefix_snoc p1 r1 (p2.append r2) last same with ⟨rfl, joined⟩ | ⟨r', earlier⟩
    · exact .inr ⟨r2.snoc last, (eq_of_heq joined).symm⟩
    · exact ih r' earlier

/-- Two splits of one run are ordered. -/
theorem Run.prefix_total {x m1 m2 y : ForkedBeaconState preset}
    {tail : Run config checks x y}
    (p1 : Run config checks x m1) (r1 : Run config checks m1 y)
    (p2 : Run config checks x m2) (r2 : Run config checks m2 y)
    (one : p1.append r1 = tail) (two : p2.append r2 = tail) :
    (∃ r : Run config checks m1 m2, p1.append r = p2) ∨
      ∃ r : Run config checks m2 m1, p2.append r = p1 :=
  Run.prefix_total_of p1 p2 r2 r1 (one.trans two.symm)

/-- A run's balance path is a list that ends at the end of the run. -/
theorem Run.balancePath_last {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ∃ pre, run.balancePath = pre ++ [y] :=
  List.getLast?_eq_some_iff.mp (Run.balancePath_ends run).2

/-- A run's balance path is a list that starts at the start of the run. -/
theorem Run.balancePath_head {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ∃ rest, run.balancePath = x :: rest :=
  List.head?_eq_some_iff.mp (Run.balancePath_ends run).1

/-- The balance increases at one position between consecutive states of a path. -/
def pathCredits (i : Nat) : List (ForkedBeaconState preset) → Nat
  | x :: y :: rest => (actualBalanceAt y i - actualBalanceAt x i) + pathCredits i (y :: rest)
  | _ => 0

/-- The balance decreases at one position between consecutive states of a path. -/
def pathDebits (i : Nat) : List (ForkedBeaconState preset) → Nat
  | x :: y :: rest => (actualBalanceAt x i - actualBalanceAt y i) + pathDebits i (y :: rest)
  | _ => 0

/-- The increases along two paths that share one state add up. -/
theorem pathCredits_append (i : Nat) (a b : List (ForkedBeaconState preset))
    (x : ForkedBeaconState preset) :
    pathCredits i (a ++ x :: b) = pathCredits i (a ++ [x]) + pathCredits i (x :: b) := by
  induction a with
  | nil => simp [pathCredits]
  | cons first rest ih =>
    cases rest with
    | nil => simp [pathCredits]
    | cons second rest => simpa [pathCredits, Nat.add_assoc] using ih

/-- The balance at the end of a path is at most the balance at its start and its increases. -/
theorem balance_le_pathCredits (i : Nat) :
    ∀ (path : List (ForkedBeaconState preset)) (a b : ForkedBeaconState preset),
      path.head? = some a → path.getLast? = some b →
        actualBalanceAt b i ≤ actualBalanceAt a i + pathCredits i path
  | [], _, _, first, _ => by simp at first
  | [c], a, b, first, last => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at first last
    subst first last
    omega
  | c :: d :: rest, a, b, first, last => by
    simp only [List.head?_cons, Option.some.injEq] at first
    subst first
    have tail := balance_le_pathCredits i (d :: rest) d b rfl
      (by simpa [List.getLast?_cons_cons] using last)
    simp only [pathCredits]
    omega

/-- The increases along a run are those of its two parts. -/
theorem Run.pathCredits_append {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) (i : Nat) :
    pathCredits i (pre.append rest).balancePath =
      pathCredits i pre.balancePath + pathCredits i rest.balancePath := by
  obtain ⟨initial, last⟩ := Run.balancePath_last pre
  obtain ⟨later, head⟩ := Run.balancePath_head rest
  rw [Run.balancePath_append, last, head, List.tail_cons, List.append_assoc,
    List.singleton_append, EthLib.Consensus.pathCredits_append]

/-- The activation balance is at most the largest effective balance before Electra.

With the cap order, the two are equal, as the upgrade to Electra needs. -/
def ActivationWithinMaxEffective (preset : Preset) : Prop :=
  preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE

/-- The mainnet preset activates within the largest effective balance before Electra. -/
theorem ActivationWithinMaxEffective.mainnet : ActivationWithinMaxEffective Preset.mainnet := by
  unfold ActivationWithinMaxEffective
  decide

/-- The minimal preset activates within the largest effective balance before Electra. -/
theorem ActivationWithinMaxEffective.minimal : ActivationWithinMaxEffective Preset.minimal := by
  unfold ActivationWithinMaxEffective
  decide

/-- The cap order and an activation within the largest balance make the two balances equal. -/
theorem CapOrder.maxEffective_eq (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset) :
    preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE :=
  UInt64.le_antisymm caps.activation activation

/-- Each validator of the first state keeps its effective balance in the second. -/
def EffectiveKept {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop :=
  ∀ i, i < s.validators.data.size → effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i

/-- Each state keeps its own effective balances. -/
theorem EffectiveKept.refl {f : Fork} (s : BeaconState preset f) : EffectiveKept s s :=
  fun _ _ => rfl

/-- Kept balances compose when the registry does not shrink in the middle. -/
theorem EffectiveKept.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : EffectiveKept s t) (two : EffectiveKept t u)
    (grows : s.validators.data.size ≤ t.validators.data.size) : EffectiveKept s u :=
  fun i inside => (two i (Nat.lt_of_lt_of_le inside grows)).trans (one i inside)

namespace DirectSafety

/-- Two states with the same active validators and effective balances have the same total.

The second state is in the same epoch and keeps the activity of that epoch.

It also keeps the effective balance of every validator of the first state. -/
theorem total_active_congr {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    (active : ActiveKept (getCurrentEpoch s) s t) (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (effective : ∀ i, i < s.validators.data.size →
      effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  classical
  have checked := active.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _)
  have targetIndices := active.getActiveValidatorIndices_eq (UInt64.le_refl _)
  unfold getTotalActiveBalance
  rw [epoch, checked]
  cases found : getActiveValidatorIndicesChecked s (getCurrentEpoch s) with
  | error e => rfl
  | ok indices =>
    simp only [bind, Except.bind]
    have listed := getActiveValidatorIndicesChecked_ok found
    have inside (i : ValidatorIndex) (member : i ∈ indices) :
        i.toNat < s.validators.data.size :=
      lt_size_of_mem_getActiveValidatorIndices (listed ▸ member)
    have targetInside (i : ValidatorIndex) (member : i ∈ indices) :
        i.toNat < t.validators.data.size := by
      rw [listed, ← targetIndices] at member
      exact lt_size_of_mem_getActiveValidatorIndices member
    have sum : Models.stake (fun i => balanceAt t i.toNat) indices.toFinset =
        Models.stake (fun i => balanceAt s i.toNat) indices.toFinset := by
      apply Finset.sum_congr rfl
      intro i member
      exact effective i.toNat (inside i (List.mem_toFinset.mp member))
    have sourceNone : indices.find? (s.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := inside i member
      simp only [decide_eq_true_eq]
      omega
    have targetNone : indices.find? (t.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := targetInside i member
      simp only [decide_eq_true_eq]
      omega
    simp only [getTotalBalance, sourceNone, targetNone, sumMarked_markIndices_eq_stake, sum]

end DirectSafety

/-- A state with the same registry keeps the effective balances. -/
theorem effectiveKept_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data := by rfl) :
    EffectiveKept s t := by
  intro i _
  simp only [effectiveAt, same]

/-- A write that keeps the old validator's effective balance preserves all effective balances. -/
theorem effectiveKept_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {index : Nat} {old v : Validator} (found : getValidatorAt s index = .ok old)
    (set : s.setValidatorAt index v = .ok t)
    (same : v.effectiveBalance = old.effectiveBalance) : EffectiveKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : s.validators.data[index]? = some old := by
    simpa [getValidatorAt, inside] using found
  intro i _
  by_cases eq : i = index
  · subst i
    simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      read, same]
  · simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Ne.symm eq]

theorem effectiveKept_setValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {old v : Validator} (found : getValidator s index = .ok old)
    (set : s.setValidator index v = .ok t)
    (same : v.effectiveBalance = old.effectiveBalance) : EffectiveKept s t :=
  effectiveKept_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) same

private theorem effectiveKept_increase {f : Fork} {s t : BeaconState preset f}
    {index amount : UInt64} (ok : increaseBalance s index amount = .ok t) : EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (increaseBalance_validators ok))

theorem effectiveKept_decrease {f : Fork} {s t : BeaconState preset f}
    {index amount : UInt64} (ok : decreaseBalance s index amount = .ok t) : EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (decreaseBalance_validators ok))

theorem effectiveKept_exit {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    EffectiveKept s t := by
  obtain ⟨v, found, unchanged | ⟨_, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact EffectiveKept.refl _
  · have same := (exitQueue_validators_removed queue).1
    exact EffectiveKept.trans (effectiveKept_data (congrArg (·.data) same))
      (effectiveKept_setValidator (old := v)
        (by rw [getValidator_of_validators_eq same]; exact found) set rfl)
      (Nat.le_of_eq (by rw [same]))

theorem effectiveKept_slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have first := EffectiveKept.trans (effectiveKept_exit run.exitedOk)
    (effectiveKept_setValidator run.validatorOk run.markedOk rfl)
    (frame_initiateValidatorExit run.exitedOk).registryGrows
  have second := EffectiveKept.trans (effectiveKept_decrease run.loweredOk)
    (EffectiveKept.trans (effectiveKept_increase run.raisedOk)
      (effectiveKept_increase run.whistleblowerPaidOk)
      (frame_increaseBalance run.raisedOk).registryGrows)
    (frame_decreaseBalance run.loweredOk).registryGrows
  have middle := EffectiveKept.trans (effectiveKept_data (s := run.marked)
    (t := { run.marked with slashings := run.slashings })) second (Nat.le_refl _)
  have total := EffectiveKept.trans first middle
    (Nat.le_trans (frame_initiateValidatorExit run.exitedOk).registryGrows
      (Nat.le_of_eq (sameSizes_setValidator run.markedOk).1.symm))
  rw [run.result_writes]
  exact total

theorem effectiveKept_fold {f : Fork} {s t : BeaconState preset f}
    {α ε : Type} {step : BeaconState preset f → α → Except ε _} {xs : List α}
    (kept : ∀ a b c, step a b = .ok c → EffectiveKept a c)
    (grows : ∀ a b c, step a b = .ok c → a.validators.data.size ≤ c.validators.data.size)
    (ok : xs.foldlM step s = .ok t) : EffectiveKept s t := by
  exact (foldlM_ok_rel
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun a b c ok => ⟨kept a b c ok, grows a b c ok⟩) ok).1

private theorem effectiveKept_add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras = .ok t) : EffectiveKept s t := by
  intro i inside
  simp [effectiveAt, addValidatorToRegistry_validators_eq_push ok, Array.getElem?_push,
    Nat.ne_of_lt inside]

private theorem effectiveKept_deposit {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) : EffectiveKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_increase raised
  · exact effectiveKept_add added

private theorem effectiveKept_applyDeposit {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (ok : applyDeposit config checks s key credentials amount signature = .ok t) :
    EffectiveKept s t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact EffectiveKept.refl _
  · exact EffectiveKept.refl _
  · exact EffectiveKept.trans (effectiveKept_add added) (effectiveKept_data rfl)
      (by rw [addValidatorToRegistry_validators_eq_push added]; simp)
  · exact effectiveKept_deposit ok

theorem effectiveKept_processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) : EffectiveKept s t := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact EffectiveKept.trans (effectiveKept_data (s := s)
    (t := { s with eth1DepositIndex := fun _ => next }))
    (effectiveKept_applyDeposit credited) (Nat.le_refl _)

theorem effectiveKept_registryElectra {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {index : Nat}
    (ok : updateRegistryEntryElectra config epoch s index = .ok t) : EffectiveKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact effectiveKept_setValidatorAt found set rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact effectiveKept_exit exited
  split at ok
  · exact effectiveKept_setValidatorAt found (liftAccessor_ok.mp ok) rfl
  · cases ok; exact EffectiveKept.refl _

/-- Registry updates keep the effective balance of every validator. -/
theorem effectiveKept_registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) : EffectiveKept s t := by
  intro i inside
  obtain ⟨_, found, _, same, _⟩ :=
    (processRegistryUpdates_kept ok).1 i _ (Array.getElem?_eq_getElem inside)
  simp [effectiveAt, found, same, Array.getElem?_eq_getElem inside]

private theorem effectiveKept_excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra index = .ok t) : EffectiveKept s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact EffectiveKept.refl _

private theorem effectiveKept_compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact EffectiveKept.trans (effectiveKept_setValidator run.validatorOk run.switchedOk rfl)
    (effectiveKept_excess run.queuedOk)
    (Nat.le_of_eq (sameSizes_setValidator run.switchedOk).1.symm)

private theorem effectiveKept_consolidate {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have kept := EffectiveKept.trans (effectiveKept_setValidator (old := source)
    (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk rfl) (effectiveKept_data rfl)
    (Nat.le_of_eq (sameSizes_setValidator run.writtenOk).1.symm)
  exact kept

theorem effectiveKept_consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : EffectiveKept s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_compounding switched
  · exact effectiveKept_consolidate accepted.sourceAt queued

private theorem effectiveKept_partial {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (requestPartialWithdrawal_kept ok).1)

theorem effectiveKept_withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : EffectiveKept s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_exit exited
  · exact effectiveKept_partial withdrawn

theorem effectiveKept_voluntaryExitRequest {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) : EffectiveKept s t := by
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_exit exited

/-- The payload of the parent keeps the size of the registry and each effective balance in it. -/
theorem effectiveKept_parentPayload {f : Fork} {s t : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    EffectiveKept s t ∧ t.validators.data.size = s.validators.data.size :=
  processParentExecutionPayload_step_of
    (fun a b => EffectiveKept a b ∧ b.validators.data.size = a.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, rfl⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 (Nat.le_of_eq one.2.symm),
      two.2.trans one.2⟩)
    (fun _ validators => ⟨effectiveKept_data (congrArg (·.data) validators), by rw [validators]⟩)
    (fun requested => ⟨effectiveKept_withdrawalRequest requested,
      (sameSizes_processWithdrawalRequest requested).1⟩)
    (fun requested => ⟨effectiveKept_consolidationRequest requested,
      (sameSizes_processConsolidationRequest requested).1⟩)
    (fun requested => ⟨effectiveKept_voluntaryExitRequest requested,
      (sameSizes_processVoluntaryExitRequest requested).1⟩) ok

theorem effectiveKept_depositRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : EffectiveKept s t := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
  exact EffectiveKept.refl _

theorem effectiveKept_requests {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : EffectiveKept s t := by
  exact (processExecutionRequests_step_of
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun ok => ⟨effectiveKept_depositRequest ok,
      (registryLifecycle_processDepositRequest ok).size_le⟩)
    (fun ok => ⟨effectiveKept_withdrawalRequest ok,
      (registryLifecycle_processWithdrawalRequest ok).size_le⟩)
    (fun ok => ⟨effectiveKept_consolidationRequest ok,
      (registryLifecycle_processConsolidationRequest ok).size_le⟩) ok).1

theorem effectiveKept_proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) : EffectiveKept s t := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact effectiveKept_slash slashed

theorem effectiveKept_attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : EffectiveKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  -- The registry only grows, which the transitivity of the kept balances needs.
  exact (foldlM_slashIfSlashable_rel
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun _ => ⟨EffectiveKept.refl _, Nat.le_refl _⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩)
    (fun _ _ slashed =>
      ⟨effectiveKept_slash slashed, (frame_slashValidator slashed).registryGrows⟩)
    folded).1

theorem effectiveKept_voluntaryExit {f : Fork} {s t : BeaconState preset f}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t) : EffectiveKept s t :=
  effectiveKept_exit (processVoluntaryExit_initiates ok)

theorem effectiveKept_blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact effectiveKept_setValidator found set rfl

/-- A block keeps the effective balance of every existing validator, at every fork.

From Gloas the payload of the parent runs first, and its requests keep these balances too. -/
theorem effectiveKept_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (ok : processBlock config checks engine s block = .ok t) : EffectiveKept s t := by
  -- Composing two steps needs the registry growth of the first.
  let Kept (a b : BeaconState preset f) : Prop :=
    EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size
  have refl (a : BeaconState preset f) : Kept a a := ⟨EffectiveKept.refl a, Nat.le_refl _⟩
  have trans {a b c : BeaconState preset f} (one : Kept a b) (two : Kept b c) : Kept a c :=
    ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators) : Kept a b :=
    ⟨effectiveKept_data (congrArg (·.data) validators),
      Nat.le_of_eq (congrArg (·.data.size) validators).symm⟩
  let laws : BlockOperationLaws config checks Kept :=
    { refl := refl
      trans := trans
      proposerSlashing := fun ok =>
        ⟨effectiveKept_proposerSlashing ok, (frame_processProposerSlashing ok).registryGrows⟩
      attesterSlashing := fun ok =>
        ⟨effectiveKept_attesterSlashing ok, (frame_processAttesterSlashing ok).registryGrows⟩
      attestation := fun ok => same (processAttestation_registry ok).1
      deposit := fun ok =>
        ⟨effectiveKept_processDeposit ok, (frame_processDeposit ok).registryGrows⟩
      initiateValidatorExit := fun ok =>
        ⟨effectiveKept_exit ok, (frame_initiateValidatorExit ok).registryGrows⟩
      setValidatorAt := by
        intro a b index old new address found set _ credentials
        subst new
        exact ⟨effectiveKept_setValidatorAt found set rfl,
          Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm⟩
      executionRequests := fun ok =>
        ⟨effectiveKept_requests ok, (registryLifecycle_processExecutionRequests ok).size_le⟩ }
  let input : BlockInputLaws config checks Kept :=
    { refl := refl
      trans := trans
      parentPayload := fun paid => by
        obtain ⟨kept, size⟩ := effectiveKept_parentPayload paid
        exact ⟨kept, Nat.le_of_eq size.symm⟩
      header := fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact same rfl
      execution := fun executed => same (processBlockExecution_validators executed)
      randao := fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact same rfl
      eth1 := fun voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact same rfl }
  exact (laws.processBlock (fun started => input.walk started)
    (fun synced => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced; exact same rfl) ok).1

/-- The stages after the effective-balance update keep the validators and the balances. -/
theorem balanceDrift_late {f : Fork} {s t : BeaconState preset f}
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .effectiveBalances) s t) :
    t.validators = s.validators ∧ t.balances = s.balances := by
  refine EpochTrace.transport
    (R := fun a b : BeaconState preset f => b.validators = a.validators ∧ b.balances = a.balances)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) ?_ trace
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  cases k
  case rewards | registry | slashings | pendingDeposits | pendingConsolidations
    | effectiveBalances => exact absurd member (by decide)
  all_goals
    have kept := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact ⟨kept.1, kept.2.1⟩

/-! ## The bands of hysteresis at the start of an epoch -/

section Epochs

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Right after the epoch transition, each effective balance lies within the bands of its balance.

The update of the effective balances puts them there.

The later stages of the epoch keep the validators and the balances.

The increment must be positive and at most the upward band. -/
private theorem hysteresis_of_epochTransition (bands : preset.IncrementWithinUpwardBand)
    (computed : processEpoch config checks state = .ok after) : Hysteresis after := by
  obtain ⟨_, _, -, updated, tail⟩ := processEpoch_cut .effectiveBalances computed
  have last := balanceDrift_late tail
  exact (processEffectiveBalanceUpdates_hysteresis bands
    (EpochStage.action_cases.mp updated)).of_data (congrArg (·.data) last.1)
    (congrArg (·.data) last.2) fun _ => rfl

/-- A slot step that reaches the first slot of an epoch ends within the bands of hysteresis. -/
theorem hysteresis_of_advanceSlot (bands : preset.IncrementWithinUpwardBand)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0) : Hysteresis after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have epochOk := run.epochedOk
  rw [processEpochIfLastSlot_of_boundary
    (show run.next % preset.SLOTS_PER_EPOCH = 0 from boundary)] at epochOk
  exact (hysteresis_of_epochTransition bands epochOk).of_data rfl rfl fun _ => rfl

/-- A slot step of a run from genesis to an epoch's first slot ends within the bands of hysteresis.

The epoch transition of the step sets the bands.

The upgrades of the slot keep them.

Every effective balance is at most its cap before the upgrades. -/
theorem hysteresis_of_run_slot {g middle last : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (run : Run config checks g middle) (ok : advanceSlotAcross config checks middle = .ok last)
    (first : last.state.slot % preset.SLOTS_PER_EPOCH = 0) :
    Hysteresis last.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have kept : last.state.slot = advanced.slot := processUpgrades_slot upgraded
  exact Hysteresis.upgrade (forked := ⟨middle.fork, advanced⟩)
    (hysteresis_of_advanceSlot bands advancedOk (kept ▸ first)) (caps.maxEffective_eq activation)
    caps.compounding
    (advanceSlot_capped advancedOk
      (run.effectiveBalance_capped genesis caps))
    upgraded

/-- The state at the first slot of an epoch, reached by slot steps, is within the bands. -/
theorem hysteresis_of_processSlots (bands : preset.IncrementWithinUpwardBand)
    {slot : Slot} (computed : processSlots config checks state slot = .ok after)
    (boundary : slot % preset.SLOTS_PER_EPOCH = 0) : Hysteresis after := by
  obtain ⟨later, reached⟩ := processSlots_slot computed
  obtain ⟨-, advanced⟩ := processSlots_ok_iff.mp computed
  have gap := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨count, counted⟩ : ∃ count, slot.toNat - state.slot.toNat = count + 1 :=
    ⟨slot.toNat - state.slot.toNat - 1, by omega⟩
  rw [counted] at advanced
  -- The last of the slot steps reaches the slot.
  clear counted gap later computed
  induction count generalizing state with
  | zero =>
    obtain ⟨_, first, rest⟩ := bind_ok_iff.mp advanced
    cases rest
    exact hysteresis_of_advanceSlot bands first (by rw [reached]; exact boundary)
  | succ count ih =>
    obtain ⟨_, first, rest⟩ := bind_ok_iff.mp advanced
    exact ih rest

end Epochs

/-- An effective-balance update cannot increase the funding held at any registry position. -/
private theorem updateEffectiveBalance_funding {fork : Fork} {s t : BeaconState preset fork}
    {index : Nat} (ok : updateEffectiveBalance s index = .ok t) (i : Nat) :
    max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, balance, read, effective, updated, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have old : s.validators.data[index]? = some validator := by
    simpa [getValidatorAt, inside] using found
  by_cases same : i = index
  · subst i
    have actual : actualBalanceAt ⟨fork, s⟩ index = balance.toNat := by
      simp [actualBalanceAt, getBalanceAt_eq_ok_iff.mp read]
    have bound := updatedEffectiveBalance_le_max updated
    simpa [effectiveAt, actualBalanceAt, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, old, ← actual] using
      (Nat.max_le.mpr ⟨bound, Nat.le_max_right validator.effectiveBalance.toNat balance.toNat⟩)
  · simp [effectiveAt, actualBalanceAt, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Ne.symm same]

/-- The full effective-balance pass cannot mint funding, including at inactive positions. -/
theorem processEffectiveBalanceUpdates_max_le {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) :
    max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) := by
  exact processEffectiveBalanceUpdates_induction
    (fun t => max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i))
    (fun _ _ _ previous step => Nat.le_trans (updateEffectiveBalance_funding step i) previous)
    (Nat.le_refl _) ok

/-- The pending deposits keep the effective balance of every validator that exists before them. -/
theorem effectiveKept_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f}
    (ok : processPendingDeposits config checks s electra = .ok t) : EffectiveKept s t := by
  -- Registry growth keeps the original indices in range at every step.
  exact (processPendingDeposits_of
    (fun a b => EffectiveKept a b ∧ RegistryLifecycle a b)
    (fun a => ⟨EffectiveKept.refl a, .refl a⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2.size_le, one.2.trans two.2⟩)
    (fun credited => ⟨effectiveKept_deposit credited,
      registryLifecycle_applyPendingDeposit credited⟩)
    (fun _ _ _ => ⟨effectiveKept_data rfl, .of_data rfl⟩) ok).1

/-- The epoch stages before payments keep every existing validator's effective balance. -/
theorem effectiveKept_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t) : EffectiveKept s t := by
  rw [epochBeforePayments_eq_run] at ok
  have head := EpochTrace.run_ok_iff.mp ok
  have kept : EffectiveKept s t ∧ s.validators.data.size ≤ t.validators.data.size := by
    refine head.transport
      (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
      (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
      (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    cases k
    case registry =>
      exact ⟨effectiveKept_registry edge, (registryLifecycle_processRegistryUpdates edge).size_le⟩
    case pendingDeposits =>
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact ⟨effectiveKept_pendingDeposits edge,
          (registryLifecycle_processPendingDeposits edge).size_le⟩
      · exact edge ▸ ⟨EffectiveKept.refl _, Nat.le_refl _⟩
    case effectiveBalances => simp [EpochStage.prefixStages] at member
    all_goals
      have same := edge.validators_eq ⟨nofun, nofun, nofun⟩
      exact ⟨effectiveKept_data (congrArg (·.data) same),
        Nat.le_of_eq (congrArg (·.data.size) same).symm⟩
  exact kept.1

/-- The epoch stages before the payments keep the total active balance, at every fork.

They keep the slot, the active set of the current epoch, and each existing effective balance. -/
theorem getTotalActiveBalance_epochBeforePayments
    {fork : Fork} {state after : BeaconState preset fork}
    (computed : epochBeforePayments config checks state = .ok after) :
    getTotalActiveBalance after = getTotalActiveBalance state := by
  have keeps := activeStep_epochBeforePayments computed
  exact DirectSafety.total_active_congr (keeps.2.mono (getCurrentEpoch_le_activityFixedEpoch _))
    (by simp only [getCurrentEpoch, keeps.1]) (effectiveKept_epochBeforePayments computed)

/-- After the slot step and the epoch stages before the payments, the quorum is the one before.

The payments stage reads the quorum on that state. -/
theorem getBuilderPaymentQuorumThreshold_processSlot_epochBeforePayments
    {fork : Fork} {state cached pending : BeaconState preset fork}
    (cachedOk : processSlot state = .ok cached)
    (pendingOk : epochBeforePayments config checks cached = .ok pending) :
    getBuilderPaymentQuorumThreshold pending = getBuilderPaymentQuorumThreshold state := by
  -- The slot step writes the roots, the header and the payload bits, so it keeps the validators.
  obtain ⟨w, rfl⟩ := processSlot_ok cachedOk
  have slotStep : getTotalActiveBalance (w.apply state) = getTotalActiveBalance state :=
    DirectSafety.total_active_congr (ActiveKept.of_validators rfl _) rfl (effectiveKept_data rfl)
  unfold getBuilderPaymentQuorumThreshold
  rw [getTotalActiveBalance_epochBeforePayments pendingOk, slotStep]

/-- An epoch stage keeps the balances, unless it is one of six stages.

Those are rewards, registry updates, slashings, the two pending stages and effective balances.

Of those, only rewards, slashings and the two pending stages can change the balances. -/
theorem EpochStage.Edge.balances_eq {f : Fork} {stage : EpochStage}
    {s t : BeaconState preset f} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .rewards ∧ stage ≠ .registry ∧ stage ≠ .slashings ∧
      stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧ stage ≠ .effectiveBalances) :
    t.balances = s.balances :=
  (edge.records other).2.1

/-- An epoch keeps every existing effective balance until its effective-balance update.

Before it, registry updates and pending deposits keep existing effective balances.

The other stages before it keep the validators.

The stages after it keep the validators and the balances. -/
theorem balanceDrift_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    ∃ before after, EffectiveKept s before ∧
      processEffectiveBalanceUpdates before = .ok after ∧
      t.validators = after.validators ∧ t.balances = before.balances := by
  obtain ⟨before, after, head, updated, tail⟩ := processEpoch_cut .effectiveBalances ok
  have kept : EffectiveKept s before ∧
      s.validators.data.size ≤ before.validators.data.size := by
    refine head.transport
      (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
      (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
      (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    cases k
    case registry =>
      exact ⟨effectiveKept_registry edge, (registryLifecycle_processRegistryUpdates edge).size_le⟩
    case pendingDeposits =>
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact ⟨effectiveKept_pendingDeposits edge,
          (registryLifecycle_processPendingDeposits edge).size_le⟩
      · exact edge ▸ ⟨EffectiveKept.refl _, Nat.le_refl _⟩
    case effectiveBalances => exact absurd member (by decide)
    all_goals
      have same := edge.validators_eq ⟨nofun, nofun, nofun⟩
      exact ⟨effectiveKept_data (congrArg (·.data) same),
        Nat.le_of_eq (congrArg (·.data.size) same).symm⟩
  have last := balanceDrift_late tail
  have updated := EpochStage.action_cases.mp updated
  exact ⟨before, after, kept.1, updated, last.1,
    last.2.trans (processEffectiveBalanceUpdates_balances updated)⟩

private theorem balanceDrift_update_upper {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, s⟩ i) := by
  have result := processEffectiveBalanceUpdates_induction
    (fun t => t.balances = s.balances ∧
      effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, s⟩ i))
    (fun a index b previous step => ?_)
    ⟨rfl, Nat.le_max_left _ _⟩ ok
  · exact result.2
  · simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨old, found, balance, read, next, updated, set⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨previous.1, ?_⟩
    have found' := getValidatorAt_eq_ok_iff.mp found
    have read' := getBalanceAt_eq_ok_iff.mp read
    by_cases eq : i = index
    · subst i
      have bound := updatedEffectiveBalance_le_max updated
      have funded : balance.toNat = actualBalanceAt ⟨f, s⟩ index := by
        simp only [actualBalanceAt, ← previous.1, read', Option.map_some, Option.getD_some]
      have oldBound := previous.2
      simp only [effectiveAt, found', Option.map_some, Option.getD_some] at oldBound
      simp only [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.map_some, Option.getD_some]
      rw [funded] at bound
      omega
    · simpa [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using previous.2

/-- A slot keeps an existing effective balance or leaves it no greater than its actual balance. -/
private theorem effective_origin_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (i : ℕ) (inside : i < s.validators.data.size) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i ∨
      effectiveAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  have life := (registryLifecycle_advanceSlot ok).size_le
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epoch⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epoch
    obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch epoch
    have sizes := (sameSizes_processEffectiveBalanceUpdates updated).1
    have insideTail : i < run.epoched.validators.data.size := by
      simpa using Nat.lt_of_lt_of_le inside life
    have insideBefore : i < before.validators.data.size := by
      rw [validators] at insideTail
      omega
    have found : before.validators.data[i]? = some before.validators.data[i] :=
      Array.getElem?_eq_getElem insideBefore
    obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updated found
    obtain ⟨new, read, updatedOk⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq updated found owned
    have eNew : effectiveAt ⟨f, run.result⟩ i = new.toNat := by
      simp only [effectiveAt, validators, read, Option.map_some, Option.getD_some]
    have bNew : actualBalanceAt ⟨f, run.result⟩ i =
        balance.toNat := by
      simp only [actualBalanceAt, balances, owned, Option.map_some, Option.getD_some]
    have keptS : effectiveAt ⟨f, before⟩ i = effectiveAt ⟨f, s⟩ i := kept i inside
    rcases updatedEffectiveBalance_cases updatedOk with same | rounded
    · left
      rw [eNew, ← keptS, same]
      simp [effectiveAt, found]
    · right
      rw [eNew, bNew, rounded, UInt64.toNat_min, toNat_rounded]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)
  · rw [AdvanceSlotRun.result, same, cachedEq]
    exact .inl rfl

theorem balanceDrift_slot_upper {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (inside : i < s.validators.data.size) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, t⟩ i) := by
  rcases effective_origin_slot ok i inside with kept | funded
  · rw [kept]; exact Nat.le_max_left _ _
  · exact funded.trans (Nat.le_max_right _ _)

/-- The upgrade to PQ keeps the effective balance at each position. -/
private theorem effectiveAt_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) (i : Nat) :
    effectiveAt ⟨.pq, after⟩ i = effectiveAt ⟨.hegota, pre⟩ i := by
  unfold effectiveAt
  cases found : pre.validators.data[i]? with
  | none =>
    have size := upgradeToPq_validators_size computed
    have outside := Array.getElem?_eq_none_iff.mp found
    simp only [Array.getElem?_eq_none (show after.validators.data.size ≤ i by omega),
      Option.map_none]
  | some v =>
    obtain ⟨migrated, read, holds⟩ := upgradeToPq_validator computed found
    simp only [read, Option.map_some, Option.getD_some, holds.kept.2.1]

private theorem balanceDrift_upgrade_upper {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (i : Nat) :
    effectiveAt t.val i ≤ effectiveAt s i := by
  have reset {f : Fork} {a b : BeaconState preset f} {electra : .pectra ≤ f}
      {index : ValidatorIndex} (ok : queuePreActivation a electra index = .ok b) :
      effectiveAt ⟨f, b⟩ i ≤ effectiveAt ⟨f, a⟩ i := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok balance
    obtain ⟨inside, rfl⟩ := setValidator_ok validator
    by_cases eq : i = index.toNat
    · subst i
      simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    · simp [effectiveAt, BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToAltair_spec upgraded).1, Nat.le_refl]
  · subst ok; exact Nat.le_refl _
  · subst ok; exact Nat.le_refl _
  · subst ok; exact Nat.le_refl _
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    have one := foldlM_ok_invariant
      (fun t => effectiveAt ⟨.pectra, t⟩ i ≤ effectiveAt ⟨.dencun, state⟩ i)
      (fun _ _ _ previous ok => (reset ok).trans previous) (Nat.le_refl _) queued
    refine foldlM_ok_invariant
      (fun t => effectiveAt ⟨.pectra, t⟩ i ≤ effectiveAt ⟨.dencun, state⟩ i)
      (fun a index b previous ok => ?_) one compounded
    rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
    · exact previous
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
      exact previous
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToFulu_spec upgraded).1, Nat.le_refl]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToGloas_spec upgraded).1, Nat.le_refl]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact Nat.le_refl _
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact Nat.le_of_eq (effectiveAt_upgradeToPq upgraded i)

theorem balanceDrift_upgrades_upper {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (i : Nat) :
    effectiveAt t i ≤ effectiveAt s i := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    exact (ih next rest).trans (balanceDrift_upgrade_upper nextOk i)
  | case2 s notDue => cases ok; exact Nat.le_refl _

/-- A slot inside one epoch only caches the slot.

It runs no epoch transition and no upgrade, so it keeps the fork. -/
theorem advanceSlotAcross_of_same_epoch {middle last : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks middle = .ok last)
    (same : getCurrentEpoch last.state = getCurrentEpoch middle.state) :
    ∃ (cached : BeaconState preset middle.fork) (next : Slot),
      processSlot middle.state = .ok cached ∧
        last = ⟨middle.fork, { cached with slot := next }⟩ := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have epoch : getCurrentEpoch next = getCurrentEpoch middle.state := by
    have slot : last.state.slot = next.slot := processUpgrades_induction
      (property := fun t => t.state.slot = next.slot)
      (fun prior ok => (upgradeFrame_upgradeNext ok).slot.trans prior) rfl upgraded
    have eq : getCurrentEpoch last.state = getCurrentEpoch next := by
      simp only [getCurrentEpoch, slot]
    exact eq.symm.trans same
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  have notFirst : run.next % preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro firstSlot
    have sum := run.next_toNat
    have rem : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat firstSlot
    have eq := congrArg UInt64.toNat epoch
    simp only [getCurrentEpoch_toNat] at eq
    have divide := Nat.mod_add_div run.next.toNat preset.SLOTS_PER_EPOCH.toNat
    have before := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [eq] at divide
    omega
  rw [processUpgrades_of_not_due (upgradeDue_of_not_first notFirst)] at upgraded
  cases upgraded
  have epochOk := run.epochedOk
  rw [processEpochIfLastSlot_of_inside notFirst, Except.ok.injEq] at epochOk
  exact ⟨run.cached, run.next, run.cachedOk, by rw [AdvanceSlotRun.result, ← epochOk]⟩

/-- Induct over a run inside one epoch, with the run so far. -/
theorem Run.induction_of_same_epoch {x : ForkedBeaconState preset}
    -- A property of each state reached from `x` and of the run to it.
    (motive : (z : ForkedBeaconState preset) → Run config checks x z → Prop)
    -- It holds for the empty run.
    (start : motive x .nil)
    -- It passes through a block step, which applies one signed block.
    (blockStep : ∀ {f : Fork} {s t : BeaconState preset f} (engine : ExecutionEngine preset f)
      (signed : SignedBeaconBlock preset f) (due : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (pre : Run config checks x ⟨f, s⟩), motive ⟨f, s⟩ pre →
        motive ⟨f, t⟩ (pre.snoc (.block engine signed due ok)))
    -- It passes through a slot step that only processes the slot and sets the next one.
    (slotStep : ∀ {middle last : ForkedBeaconState preset} {cached : BeaconState preset middle.fork}
      {next : Slot} (pre : Run config checks x middle)
      (ok : advanceSlotAcross config checks middle = .ok last),
      last = ⟨middle.fork, { cached with slot := next }⟩ →
      processSlot middle.state = .ok cached →
      -- That slot step stays in the epoch of `middle`.
      getCurrentEpoch ({ cached with slot := next } : BeaconState preset middle.fork) =
        getCurrentEpoch middle.state → motive middle pre →
      motive last (pre.snoc (.slot ok)))
    -- A run from `x` to `y`.
    {y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The run stays in the epoch of `x`.
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    -- The property holds for `y` and the run.
    motive y tail := by
  refine Run.induction_of_same_period 1 motive start blockStep ?_ tail (by simp only [same])
  intro middle last pre ok inside prior
  have kept : getCurrentEpoch last.state = getCurrentEpoch middle.state := by
    rcases inside with equal | inside
    · exact equal
    · exact (inside (UInt64.toNat_inj.mp (by simp))).elim
  obtain ⟨cached, next, cachedOk, lastEq⟩ := advanceSlotAcross_of_same_epoch ok kept
  rw [lastEq] at kept
  exact slotStep pre ok lastEq cachedOk kept prior

/-- Within one epoch, each existing index keeps its effective balance. -/
theorem Run.effectiveKept_of_same_epoch {x y : ForkedBeaconState preset}
    (_tail : Run config checks x y)
    (_same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    EffectiveKept x.state y.state :=
  Run.induction_of_same_epoch (fun z _ => EffectiveKept x.state z.state) (EffectiveKept.refl _)
    (fun _ _ _ ok pre prior => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact EffectiveKept.trans prior (effectiveKept_processBlock run.processedOk)
        pre.validators_size_le)
    (fun _ _ lastEq cachedOk _ prior => by
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact prior)
    _tail _same

/-- Within one epoch, an existing index cannot gain effective balance. -/
theorem Run.effectiveAt_le_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (i : Nat) (present : i < x.state.validators.data.size) :
    effectiveAt y i ≤ effectiveAt x i :=
  Nat.le_of_eq (tail.effectiveKept_of_same_epoch same i present)

private theorem balanceDrift_gain {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) :
    max (effectiveAt y i) (actualBalanceAt y i) ≤
      max (effectiveAt x i) (actualBalanceAt x i) + pathCredits i tail.balancePath := by
  induction tail with
  | nil => simp [Run.balancePath, pathCredits]
  | @snoc middle last pre step ih =>
    have bound := ih
    have inside := Nat.lt_of_lt_of_le present pre.validators_size_le
    obtain ⟨initial, path⟩ := Run.balancePath_last pre
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have kept := effectiveKept_processBlock run.processedOk i inside
      have credits : pathCredits i (pre.snoc (.block engine signed due ok)).balancePath =
          pathCredits i pre.balancePath +
            (actualBalanceAt ⟨fork, run.result⟩ i - actualBalanceAt ⟨fork, before⟩ i) := by
        simp only [Run.balancePath, Step.balancePath, path, List.append_assoc]
        simp only [List.cons_append, List.nil_append]
        rw [pathCredits_append]
        simp [pathCredits]
      rw [credits, kept]
      dsimp only at *
      omega
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have update := balanceDrift_slot_upper advanced i inside
      change effectiveAt ⟨middle.fork, next⟩ i ≤
        max (effectiveAt middle i) (actualBalanceAt ⟨middle.fork, next⟩ i) at update
      have upgrade := balanceDrift_upgrades_upper upgraded i
      have credits : pathCredits i (pre.snoc (.slot ok)).balancePath =
          pathCredits i pre.balancePath +
            ((actualBalanceAt ⟨middle.fork, next⟩ i - actualBalanceAt middle i) +
              (actualBalanceAt last i - actualBalanceAt ⟨middle.fork, next⟩ i)) := by
        simp only [Run.balancePath, Step.balancePath, advanced, Except.toOption,
          path, List.append_assoc]
        simp only [List.cons_append, List.nil_append]
        rw [pathCredits_append]
        simp [pathCredits]
      rw [credits]
      omega

private theorem balanceDrift_reference_update {f : Fork} {s t : BeaconState preset f}
    -- The update of effective balances takes `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t)
    -- A registry position `i` and a reference amount.
    (i : Nat) (reference : Gwei)
    -- The reference is a multiple of the increment.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The balance at `i` in `s` is at least the reference.
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, s⟩ i)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference.toNat ≤ effectiveAt ⟨f, s⟩ i)
    -- The validator at `i` in `t` has a largest effective balance of at least the reference.
    (cap : ∀ v, t.validators.data[i]? = some v →
      reference ≤ maxEffectiveBalanceAtFork preset f v) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference.toNat ≤ effectiveAt ⟨f, t⟩ i := by
  rcases found : s.validators.data[i]? with _ | v
  -- Without a validator, the old effective balance reads as zero, and so does the reference.
  · simp only [effectiveAt, found, Option.map_none, Option.getD_none] at previous
    omega
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨next, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq ok found owned
    -- The update keeps the credentials, so the cap after is the cap of the old validator.
    have capped := cap _ read
    change reference ≤ maxEffectiveBalanceAtFork preset f v at capped
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at funded previous
    simp only [effectiveAt, read, Option.map_some, Option.getD_some]
    rcases updatedEffectiveBalance_cases changed with rfl | rfl
    · exact previous
    · rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
      refine Nat.le_min.mpr ⟨?_, UInt64.le_iff_toNat_le.mp capped⟩
      simpa only [aligned, Nat.sub_zero] using
        Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat funded

private theorem balanceDrift_reference_epoch {f : Fork} {s t : BeaconState preset f}
    -- The epoch transition takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t)
    -- The registry of `s` holds `v` at position `i`, and a reference amount.
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) (reference : Gwei)
    -- The reference is a multiple of the increment.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The balance at `i` in `t` is at least the reference.
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, t⟩ i)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference.toNat ≤ effectiveAt ⟨f, s⟩ i)
    -- The largest effective balance of `v` is at least the reference.
    (cap : reference ≤ maxEffectiveBalanceAtFork preset f v) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference.toNat ≤ effectiveAt ⟨f, t⟩ i := by
  obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch ok
  obtain ⟨w, located, monotone⟩ := processEpoch_validatorCap_mono ok i v found
  have capAfter : ∀ z, after.validators.data[i]? = some z →
      reference ≤ maxEffectiveBalanceAtFork preset f z := by
    intro z read
    rw [validators] at located
    rw [located, Option.some.injEq] at read
    subst z
    exact UInt64.le_trans cap monotone
  have prior : reference.toNat ≤ effectiveAt ⟨f, before⟩ i := by
    rw [kept i (Array.getElem?_eq_some_iff.mp found).1]
    exact previous
  have bound := balanceDrift_reference_update updated i reference aligned
    (by simpa only [actualBalanceAt, balances] using funded) prior capAfter
  simpa only [effectiveAt, validators] using bound

private theorem balanceDrift_reference_slot {f : Fork} {s t : BeaconState preset f}
    -- Advancing a slot takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t)
    -- The registry of `s` holds `v` at position `i`, and a reference amount.
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) (reference : Gwei)
    -- The reference is a multiple of the increment.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The balance at `i` in `t` is at least the reference.
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, t⟩ i)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference.toNat ≤ effectiveAt ⟨f, s⟩ i)
    -- The largest effective balance of `v` is at least the reference.
    (cap : reference ≤ maxEffectiveBalanceAtFork preset f v) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference.toNat ≤ effectiveAt ⟨f, t⟩ i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · exact balanceDrift_reference_epoch advance i v found reference aligned funded previous cap
  · rw [AdvanceSlotRun.result, same]
    exact previous

private theorem balanceDrift_preActivation_excludes {f : Fork} {s : BeaconState preset f}
    (indexable : s.RegistryIndexable) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ index ∈ preActivationIndices s, index.toNat ≠ i := by
  intro index member equal
  obtain ⟨w, read, waiting⟩ := preActivation_waiting indexable member
  rw [equal, found, Option.some.injEq] at read
  subst w
  exact activated waiting

private theorem balanceDrift_upgrade_active {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    effectiveAt t.val i = effectiveAt s i := by
  have reset {f : Fork} {a b : BeaconState preset f} {electra : .pectra ≤ f}
      {index : ValidatorIndex} (different : index.toNat ≠ i)
      (ok : queuePreActivation a electra index = .ok b) :
      effectiveAt ⟨f, b⟩ i = effectiveAt ⟨f, a⟩ i := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok balance
    obtain ⟨inside, rfl⟩ := setValidator_ok validator
    simp [effectiveAt, BeaconState.putValidator, BeaconState.putBalance,
      Serialization.Ssz.RootedForkList.data_set, different]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToAltair_spec upgraded).1]
  · subst ok; rfl
  · subst ok; rfl
  · subst ok; rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    have pass : ∀ (xs : List ValidatorIndex) {a b : BeaconState preset .pectra},
        (∀ j ∈ xs, j.toNat ≠ i) →
        xs.foldlM (fun s j => queuePreActivation s (by decide) j) a = .ok b →
        effectiveAt ⟨.pectra, b⟩ i = effectiveAt ⟨.pectra, a⟩ i := by
      intro xs
      induction xs with
      | nil => intro a b _ ok; cases ok; rfl
      | cons j xs ih =>
        intro a b different ok
        obtain ⟨middle, first, rest⟩ := bind_ok_iff.mp ok
        exact (ih (fun k member => different k (List.mem_cons_of_mem j member)) rest).trans
          (reset (different j List.mem_cons_self) first)
    have excluded := balanceDrift_preActivation_excludes
      (BeaconState.RegistryWithinLimit.indexable (state.validators.size_le (by decide))) i v found
      activated
    have one := pass _ (by exact excluded) queued
    have second := foldlM_ok_invariant
        (fun t => effectiveAt ⟨.pectra, t⟩ i = effectiveAt ⟨.dencun, state⟩ i)
        (fun a index b previous ok => ?_) one compounded
    · exact second
    · rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
      · exact previous
      · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
        exact previous
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToFulu_spec upgraded).1]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToGloas_spec upgraded).1]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact effectiveAt_upgradeToPq upgraded i

theorem balanceDrift_upgrades_active {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    effectiveAt t i = effectiveAt s i := by
  fun_induction processUpgrades config checks s generalizing t v with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨w, located, lifecycle⟩ := (upgradeNext_activationKept nextOk).validators i v found
    exact (ih next rest w located (by rwa [lifecycle activated])).trans
      (balanceDrift_upgrade_active nextOk i v found activated)
  | case2 s notDue => cases ok; rfl

/-- An effective balance stays at or above a reference while the balance does, at every fork. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_balanceFloor
    {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The registry of `x` holds `v` at position `i`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    -- The reference is a whole number of increments.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- On the balance path, read by updates, the balance is at least the reference.
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    -- The reference is at most the effective balance at `x`.
    (previous : reference.toNat ≤ effectiveAt x i)
    -- The reference is also at most the cap of the validator at `x`.
    (cap : reference ≤ maxEffectiveBalanceAtFork preset x.fork v) :
    -- The effective balance at `y` is at least the reference.
    reference.toNat ≤ effectiveAt y i := by
  induction tail with
  | nil => exact previous
  | @snoc middle last pre step ih =>
    obtain ⟨w, located, lifecycle⟩ := pre.activationKept.validators i v found
    have assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      rwa [lifecycle activated]
    obtain ⟨z, locatedZ, capMono⟩ := pre.validatorCap_mono caps
      i v found
    have eq : z = w := by rw [located, Option.some.injEq] at locatedZ; exact locatedZ.symm
    subst z
    have capMiddle := UInt64.le_trans cap capMono
    have prior := ih fun p member => floor p (List.mem_append_left _ member)
    have later (p : ForkedBeaconState preset) (member : p ∈ step.balancePath) :=
      floor p (List.mem_append_right _ member)
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      rw [effectiveKept_processBlock blockRun.processedOk i
        (Array.getElem?_eq_some_iff.mp located).1]
      exact prior
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have funded := later ⟨middle.fork, next⟩
        (by simp [Step.balancePath, advanced, Except.toOption])
      have updated := balanceDrift_reference_slot advanced i w located reference
        aligned funded prior capMiddle
      obtain ⟨a, read, life⟩ := (registryLifecycle_advanceSlot advanced).validators i w located
      have kept := balanceDrift_upgrades_active upgraded i a read
        (by rwa [life.activationEpoch assigned])
      rwa [kept]

/-- An effective balance loses at most a drop less its initial headroom, plus under an increment. -/
theorem effective_loss_from_floor {g x y : ForkedBeaconState preset}
    -- A run goes from `g` to `x`.
    (shared : Run config checks g x)
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The registry of `x` holds `v` at position `i`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (drop : Nat)
    -- Where an update of effective balances reads it, the balance is at least `x`'s less the drop.
    (floor : ∀ p ∈ tail.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + drop) :
    -- The effective balance falls from `x` to `y` by at most the sum of two terms.
    effectiveAt x i - effectiveAt y i ≤
      -- The first term is the drop less the headroom, the balance minus the effective one at `x`.
      (effectiveAt x i + drop - actualBalanceAt x i) +
        -- The second term is one increment less one Gwei.
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  let amount := min (effectiveAt x i) (actualBalanceAt x i - drop)
  let rounded := amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have effective : effectiveAt x i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
  have amount_le : amount ≤ v.effectiveBalance.toNat := by dsimp [amount]; omega
  have rounded_le : rounded ≤ amount := Nat.sub_le _ _
  have small : rounded < 2 ^ 64 := lt_of_le_of_lt (rounded_le.trans amount_le)
    v.effectiveBalance.toNat_lt
  let reference : Gwei := rounded.toUInt64
  have value : reference.toNat = rounded := by
    dsimp [reference]; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  by_cases affordable : drop ≤ actualBalanceAt x i
  · have capped := shared.effectiveBalance_capped genesis caps v
      (Array.mem_of_getElem? found)
    have bound := tail.effectiveAt_ge_of_balanceFloor caps i v found activated reference
      (by rw [value]; dsimp [rounded]
          have division := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          have eq : amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat =
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
                (amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by omega
          rw [eq, Nat.mul_mod_right])
      (fun p member => by
        have below := floor p member
        rw [value]; dsimp [rounded, amount]; omega)
      (by rw [value]; omega)
      (UInt64.le_iff_toNat_le.mpr (by
        have cap := UInt64.le_iff_toNat_le.mp capped
        rw [value]; omega))
    have remainder := Nat.mod_lt amount increment
    rw [value] at bound
    dsimp [rounded, amount] at *
    omega
  · omega

private theorem balanceDrift_band_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, s⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  rcases found : s.validators.data[i]? with _ | v
  -- Past the registry, both effective balances read as zero.
  · have size := (sameSizes_processEffectiveBalanceUpdates ok).1
    have outside : t.validators.data[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp [effectiveAt, found, outside]
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨next, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq ok found owned
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at below above
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some]
    -- Inside both bands the update keeps the old value; leaving a band contradicts them.
    rcases updatedEffectiveBalance_split changed with ⟨kept, -, -⟩ | ⟨-, outside⟩
    · rw [kept]
    · omega

private theorem balanceDrift_band_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (present : i < s.validators.data.size)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, t⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch ok
  have same := kept i present
  have funded : actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, before⟩ i := by
    simp only [actualBalanceAt, balances]
  rw [← same, funded] at below above
  have bound := balanceDrift_band_update updated i below above
  rw [← same, ← bound]
  simp only [effectiveAt, validators]

private theorem balanceDrift_band_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, t⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · exact balanceDrift_band_epoch advance i (Array.getElem?_eq_some_iff.mp found).1 below above
  · rw [AdvanceSlotRun.result, same]
    rfl

/-- An effective balance stays at its value at `x` while the balance stays in its bands. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_eq_of_balanceBand
    {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The registry of `x` holds `v` at position `i`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- On the balance path, read by updates, the balance stays in the bands around `x`'s value.
    (band : ∀ p ∈ tail.balancePath,
      -- The balance is at least the effective balance at `x` less the downward band.
      effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand ∧
        -- The balance is at most the effective balance at `x` plus the upward band.
        actualBalanceAt p i ≤ effectiveAt x i + preset.upwardBand) :
    -- The effective balance at `y` equals the effective balance at `x`.
    effectiveAt y i = effectiveAt x i := by
  induction tail with
  | nil => rfl
  | @snoc middle last pre step ih =>
    obtain ⟨w, located, lifecycle⟩ := pre.activationKept.validators i v found
    have assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      rwa [lifecycle activated]
    have prior := ih fun p member => band p (List.mem_append_left _ member)
    have later (p : ForkedBeaconState preset) (member : p ∈ step.balancePath) :=
      band p (List.mem_append_right _ member)
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [effectiveKept_processBlock run.processedOk i
        (Array.getElem?_eq_some_iff.mp located).1]
      exact prior
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have inBand := later ⟨middle.fork, next⟩
        (by simp [Step.balancePath, advanced, Except.toOption])
      rw [← prior] at inBand
      have updated := balanceDrift_band_slot advanced i w located inBand.1 inBand.2
      obtain ⟨a, read, life⟩ := (registryLifecycle_advanceSlot advanced).validators i w located
      have kept := balanceDrift_upgrades_active upgraded i a read
        (by rwa [life.activationEpoch assigned])
      rw [kept]
      exact updated.trans prior

/-- The validator at position `i` of a state has a cap above a reference. -/
private abbrev CapAbove (reference : Nat) (p : ForkedBeaconState preset) (i : Nat) : Prop :=
  ∃ w, p.state.validators.data[i]? = some w ∧
    reference < (maxEffectiveBalanceAtFork preset p.fork w).toNat

private theorem balanceDrift_escape_update {f : Fork} {s t : BeaconState preset f}
    -- The update of effective balances takes `s` to `t`.
    (ok : processEffectiveBalanceUpdates s = .ok t)
    -- A registry position `i` and a reference amount.
    (i reference : Nat)
    -- The reference is a multiple of the increment.
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    -- The validator at `i` in `t` has a largest effective balance of at least the reference.
    (cap : ∀ w, t.validators.data[i]? = some w →
      reference ≤ (maxEffectiveBalanceAtFork preset f w).toNat)
    -- If the balance in `s` falls past the downward band, it is at least the reference.
    (fall : actualBalanceAt ⟨f, s⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, s⟩ i) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      -- If it is above the reference, the effective balance in `s` was already above it.
      reference < effectiveAt ⟨f, s⟩ i ∨
        -- Or the balance in `s` is more than the upward band above the reference.
        (reference + preset.upwardBand < actualBalanceAt ⟨f, s⟩ i ∧
          -- And the validator at `i` in `t` has a cap above the reference.
          CapAbove reference ⟨f, t⟩ i)) := by
  rcases found : s.validators.data[i]? with _ | v
  -- Past the registry, both effective balances read as zero.
  · have size := (sameSizes_processEffectiveBalanceUpdates ok).1
    have outside : t.validators.data[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp only [effectiveAt, found, outside, Option.map_none, Option.getD_none] at previous ⊢
    omega
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨next, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq ok found owned
    -- The update keeps the credentials, so the cap after is the cap of the old validator.
    have capped := cap _ read
    change reference ≤ (maxEffectiveBalanceAtFork preset f v).toNat at capped
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at fall previous ⊢
    simp only [read, Option.map_some, Option.getD_some]
    rcases updatedEffectiveBalance_split changed with ⟨rfl, -, -⟩ | ⟨rfl, outside⟩
    · exact ⟨previous, Or.inl⟩
    · rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
      -- Leaving a band, the balance is at least the reference: it fell from above, or rose.
      have funded : reference ≤ balance.toNat := by
        rcases outside with down | up
        · exact fall down
        · omega
      have rounded : reference ≤ balance.toNat -
          balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
        simpa only [aligned, Nat.sub_zero] using
          Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat funded
      refine ⟨Nat.le_min.mpr ⟨rounded, capped⟩, fun above => ?_⟩
      rcases outside with down | up
      · exact Or.inl (by omega)
      · -- A rise above the reference needs a cap above it.
        have under := Nat.lt_of_lt_of_le above (Nat.min_le_right _ _)
        exact Or.inr ⟨by omega, _, read, under⟩

private theorem balanceDrift_escape_epoch {f : Fork} {s t : BeaconState preset f}
    -- The epoch transition takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) (i reference : Nat) (v : Validator)
    -- The registry of `s` holds `v` at position `i`.
    (found : s.validators.data[i]? = some v)
    -- The reference is a multiple of the increment.
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    -- The largest effective balance of `v` is at least the reference.
    (cap : reference ≤ (maxEffectiveBalanceAtFork preset f v).toNat)
    -- If the balance in `t` falls past the downward band, it is at least the reference.
    (fall : actualBalanceAt ⟨f, t⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, t⟩ i) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      -- If it is above the reference, the effective balance in `s` was already above it.
      reference < effectiveAt ⟨f, s⟩ i ∨
        -- Or the balance in `t` is more than the upward band above the reference.
        (reference + preset.upwardBand < actualBalanceAt ⟨f, t⟩ i ∧
          -- And the validator at `i` in `t` has a cap above the reference.
          CapAbove reference ⟨f, t⟩ i)) := by
  obtain ⟨before, after, kept, updated, validators, balances⟩ := balanceDrift_epoch ok
  obtain ⟨w, located, monotone⟩ := processEpoch_validatorCap_mono ok i v found
  -- The cap only grows through the epoch, so the cap after the update is above the reference.
  have capAfter : ∀ z, after.validators.data[i]? = some z →
      reference ≤ (maxEffectiveBalanceAtFork preset f z).toNat := by
    intro z read
    rw [validators] at located
    rw [located, Option.some.injEq] at read
    subst z
    exact cap.trans (UInt64.le_iff_toNat_le.mp monotone)
  have same := kept i (Array.getElem?_eq_some_iff.mp found).1
  have funded : actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, before⟩ i := by
    simp only [actualBalanceAt, balances]
  have effective : effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, after⟩ i := by
    simp only [effectiveAt, validators]
  have bound := balanceDrift_escape_update updated i reference aligned (same ▸ previous) capAfter
    (by rw [same, ← funded]; exact fall)
  rw [effective, funded, ← same]
  refine ⟨bound.1, fun above => (bound.2 above).imp_right fun ⟨peak, z, read, under⟩ =>
    ⟨peak, z, ?_, under⟩⟩
  simpa only [validators] using read

private theorem balanceDrift_escape_slot {f : Fork} {s t : BeaconState preset f}
    -- Advancing a slot takes `s` to `t`.
    (ok : advanceSlot config checks s = .ok t) (i reference : Nat) (v : Validator)
    -- The registry of `s` holds `v` at position `i`.
    (found : s.validators.data[i]? = some v)
    -- The reference is a multiple of the increment.
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance at `i` in `s` is at least the reference.
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    -- The largest effective balance of `v` is at least the reference.
    (cap : reference ≤ (maxEffectiveBalanceAtFork preset f v).toNat)
    -- If the balance in `t` falls past the downward band, it is at least the reference.
    (fall : actualBalanceAt ⟨f, t⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, t⟩ i) :
    -- The effective balance at `i` in `t` is at least the reference.
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      -- If it is above the reference, the effective balance in `s` was already above it.
      reference < effectiveAt ⟨f, s⟩ i ∨
        -- Or the balance in `t` is more than the upward band above the reference.
        (reference + preset.upwardBand < actualBalanceAt ⟨f, t⟩ i ∧
          -- And the validator at `i` in `t` has a cap above the reference.
          CapAbove reference ⟨f, t⟩ i)) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · exact balanceDrift_escape_epoch advance i reference v found aligned previous cap fall
  · rw [AdvanceSlotRun.result, same]
    exact ⟨previous, Or.inl⟩

private theorem balanceDrift_escape_run {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`, and the caps on effective balances are ordered.
    (tail : Run config checks x y) (caps : CapOrder preset)
    -- The registry of `x` holds `v` at position `i`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` has an activation epoch assigned.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- Its effective balance in `x` is a multiple of the increment.
    (aligned : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- Its effective balance in `x` is at most its largest effective balance.
    (cap : effectiveAt x i ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- No balance on the path is more than the downward band below that effective balance.
    (low : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand)
    -- Take a state `p` of the path and a later state `q`.
    (escape : ∀ p q, [p, q].Sublist tail.balancePath →
      -- Suppose `p` has a balance more than the upward band above that effective balance.
      effectiveAt x i + preset.upwardBand < actualBalanceAt p i →
      -- Suppose `p` has a cap above that effective balance.
      CapAbove (effectiveAt x i) p i →
      -- Then `q` has a balance of at least that effective balance.
      effectiveAt x i ≤ actualBalanceAt q i) :
    -- The effective balance at `i` in `y` is at least that in `x`.
    effectiveAt x i ≤ effectiveAt y i ∧ (effectiveAt x i < effectiveAt y i →
      -- If it rises, some state of the path has a balance above it by more than the upward band.
      ∃ p ∈ tail.balancePath, effectiveAt x i + preset.upwardBand < actualBalanceAt p i ∧
        -- That state gives the validator at `i` a cap above it.
        CapAbove (effectiveAt x i) p i) := by
  induction tail with
  | nil => exact ⟨Nat.le_refl _, fun above => absurd above (Nat.lt_irrefl _)⟩
  | @snoc middle last pre step ih =>
    obtain ⟨w, located, lifecycle⟩ := pre.activationKept.validators i v found
    have assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      rwa [lifecycle activated]
    obtain ⟨z, locatedZ, capMono⟩ := pre.validatorCap_mono caps i v found
    have eq : z = w := by rw [located, Option.some.injEq] at locatedZ; exact locatedZ.symm
    subst z
    have capMiddle := cap.trans (UInt64.le_iff_toNat_le.mp capMono)
    have prior := ih (fun p member => low p (List.mem_append_left _ member))
      fun p q sub => escape p q (sub.trans (List.sublist_append_left _ _))
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [effectiveKept_processBlock run.processedOk i
        (Array.getElem?_eq_some_iff.mp located).1]
      refine ⟨prior.1, fun above => ?_⟩
      obtain ⟨p, member, peak, capped⟩ := prior.2 above
      exact ⟨p, List.mem_append_left _ member, peak, capped⟩
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have inPath : (⟨middle.fork, next⟩ : ForkedBeaconState preset) ∈
          (Step.slot (config := config) (checks := checks) ok).balancePath := by
        simp [Step.balancePath, advanced, Except.toOption]
      -- A fall out of the downward band reaches the reference only after a rise above it.
      have fall : actualBalanceAt ⟨middle.fork, next⟩ i + preset.downwardBand <
          effectiveAt middle i → effectiveAt x i ≤ actualBalanceAt ⟨middle.fork, next⟩ i := by
        intro dropped
        by_cases above : effectiveAt x i < effectiveAt middle i
        · obtain ⟨p, member, peak, capped⟩ := prior.2 above
          exact escape p _ (List.Sublist.append (List.singleton_sublist.mpr member)
            (List.singleton_sublist.mpr inPath)) peak capped
        · have floor := low _ (List.mem_append_right _ inPath)
          omega
      have updated := balanceDrift_escape_slot advanced i (effectiveAt x i) w located aligned
        prior.1 capMiddle fall
      obtain ⟨a, read, life⟩ := (registryLifecycle_advanceSlot advanced).validators i w located
      have kept := balanceDrift_upgrades_active upgraded i a read
        (by rwa [life.activationEpoch assigned])
      rw [kept]
      refine ⟨updated.1, fun above => ?_⟩
      rcases updated.2 above with earlier | ⟨peak, capped⟩
      · obtain ⟨p, member, rest⟩ := prior.2 earlier
        exact ⟨p, List.mem_append_left _ member, rest⟩
      · exact ⟨_, List.mem_append_right _ inPath, peak, capped⟩

/-- An effective balance keeps at least its value at `x`, at every fork, while it cannot fall. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_noEscape
    {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The registry of `x` holds `v` at position `i`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The effective balance at `x` is a whole number of increments.
    (aligned : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The effective balance at `x` is at most the cap of `v` at the fork of `x`.
    (cap : effectiveAt x i ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- On the balance path, read by updates, the balance is within the downward band of `x`'s value.
    (low : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand)
    -- The conditions below apply to each state `p` and each later state `q` of the balance path.
    (escape : ∀ p q, [p, q].Sublist tail.balancePath →
      -- Assume the balance at `p` is more than the upward band above the effective balance at `x`.
      effectiveAt x i + preset.upwardBand < actualBalanceAt p i →
      -- Assume also that the validator at `i` in `p` has a cap above the effective balance at `x`.
      (∃ w, p.state.validators.data[i]? = some w ∧
        effectiveAt x i < (maxEffectiveBalanceAtFork preset p.fork w).toNat) →
      -- Then the balance at `q` is at least the effective balance at `x`.
      effectiveAt x i ≤ actualBalanceAt q i) :
    -- The effective balance at `y` is at least the effective balance at `x`.
    effectiveAt x i ≤ effectiveAt y i :=
  (balanceDrift_escape_run tail caps i v found activated aligned cap low escape).1

/-- An effective-balance gain is at most the initial excess balance and the credits. -/
theorem effective_gain_from_balance {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) :
    effectiveAt y i - effectiveAt x i ≤
      (actualBalanceAt x i - effectiveAt x i) + pathCredits i tail.balancePath := by
  have bound := balanceDrift_gain tail i present
  omega

private def AdmissionFunded {f : Fork} (n : Nat) (s : BeaconState preset f) : Prop :=
  ∀ i, n ≤ i → effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, s⟩ i

private theorem admissionFunded_empty {f : Fork} (s : BeaconState preset f) :
    AdmissionFunded s.validators.data.size s := by
  intro i large
  simp [effectiveAt, Array.getElem?_eq_none large]

private theorem admissionFunded_increase {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index amount : UInt64} (holds : AdmissionFunded n s)
    (ok : increaseBalance s index amount = .ok t) : AdmissionFunded n t := by
  intro i large
  have prior := holds i large
  have validators := increaseBalance_validators ok
  simp only [effectiveAt, validators] at *
  cases found : s.balances.data[i]? with
  | none =>
    have zero : actualBalanceAt ⟨f, s⟩ i = 0 := by simp [actualBalanceAt, found]
    rw [zero] at prior
    exact prior.trans (Nat.zero_le _)
  | some balance =>
    obtain ⟨now, located, value⟩ := balance_increaseBalance ok found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some] at *
    omega

private theorem admissionFunded_decrease {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index amount : UInt64} (holds : AdmissionFunded n s)
    (old : index.toNat < n) (ok : decreaseBalance s index amount = .ok t) :
    AdmissionFunded n t := by
  intro i large
  have prior := holds i large
  have validators := decreaseBalance_validators ok
  simp only [effectiveAt, validators] at *
  cases found : s.balances.data[i]? with
  | none =>
    have zero : actualBalanceAt ⟨f, s⟩ i = 0 := by simp [actualBalanceAt, found]
    rw [zero] at prior
    exact prior.trans (Nat.zero_le _)
  | some balance =>
    obtain ⟨now, located, value⟩ := balance_decreaseBalance ok found
    have different : index.toNat ≠ i := by omega
    simpa only [actualBalanceAt, found, located, Option.map_some, Option.getD_some,
      value, ite_eq_right different] using prior

private theorem admissionFunded_syncRewards {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {reward proposerReward : Gwei} {proposer : Except AccessorError ValidatorIndex}
    {members : List (ValidatorIndex × Bool)} (holds : AdmissionFunded n s)
    (old : ∀ member ∈ members, member.1.toNat < n)
    (ok : members.foldlM (applySyncReward reward proposerReward proposer) s = .ok t) :
    AdmissionFunded n t := by
  induction members generalizing s with
  | nil => cases ok; exact holds
  | cons member rest ih =>
    obtain ⟨middle, stepped, folded⟩ := bind_ok_iff.mp ok
    apply ih (s := middle) ?_ (fun item mem => old item (List.mem_cons_of_mem _ mem)) folded
    cases signed : member.2
    · exact admissionFunded_decrease holds (old member (List.mem_cons_self))
        ((applySyncReward_ok_iff_of_unsigned signed).mp stepped)
    · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed stepped
      exact admissionFunded_increase (admissionFunded_increase holds run.raisedOk) run.paidOk

private theorem balanceDrift_indexOfPubkey_lt {f : Fork} {s : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {index : ValidatorIndex} {n : Nat}
    (existsOld : ∃ j, j < n ∧ ∃ v, s.validators.data[j]? = some v ∧ v.pubkey = key)
    (ok : validatorIndexOfPubkey s key = .ok index) : index.toNat < n := by
  unfold validatorIndexOfPubkey at ok
  split at ok
  · rename_i position found
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at ok
    rw [(Base.Uint64.ofNatChecked_ok_iff.mp ok).2]
    obtain ⟨inside, _, first⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    obtain ⟨j, old, v, located, keyEq⟩ := existsOld
    by_contra large
    have earlier : j < position := by omega
    have different := first j earlier
    have value : s.validators.data[j]'(by omega) = v := by
      exact (Array.getElem?_eq_some_iff.mp located).2
    simp [value, keyEq] at different
  · cases ok

private theorem balanceDrift_old_key {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {key : Cryptography.Bls.BLSPubkey}
    (kept : validatorKeys s <+: validatorKeys t) (member : key ∈ validatorKeys s) :
    ∃ j, j < s.validators.data.size ∧ ∃ v,
      t.validators.data[j]? = some v ∧ v.pubkey = key := by
  obtain ⟨j, inside, value⟩ := List.mem_iff_getElem.mp member
  have later := (List.prefix_iff_getElem?.mp kept) j inside
  rw [value] at later
  simp only [validatorKeys, List.getElem?_map, Array.getElem?_toList] at later
  cases found : t.validators.data[j]? with
  | none => simp [found] at later
  | some v =>
    exact ⟨j, by simpa [validatorKeys] using inside, v, found, by simpa [found] using later⟩

private theorem admissionFunded_sync {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {altair : .altair ≤ f ∧ f < .pq} {aggregate : SyncAggregate preset}
    (holds : AdmissionFunded n s)
    (old : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toArray,
      ∀ index, validatorIndexOfPubkey s key = .ok index → index.toNat < n)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    AdmissionFunded n t := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  apply admissionFunded_syncRewards holds ?_ folded
  intro member mem
  have memberIn := Array.mem_toList_iff.mp mem
  obtain ⟨key, keyIn, indexed⟩ := array_mapM_ok_mem run.membersOk member.1
    (Array.of_mem_zip memberIn).1
  exact old key keyIn member.1 indexed

private theorem admissionFunded_add {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (holds : AdmissionFunded n s) (matched : BalancesMatch s)
    {extras : DepositExtras}
    (ok : addValidatorToRegistry s key credentials amount extras =
      .ok t) : AdmissionFunded n t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  change s.balances.data.size = s.validators.data.size at matched
  intro i large
  by_cases same : s.validators.data.size = i
  · subst i
    have rounded : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount :=
      Base.Uint64.mod_le _ _
    simp only [effectiveAt, actualBalanceAt, validators, balances,
      Array.getElem?_push, matched,
      ↓reduceIte, Option.map_some, Option.getD_some,
      validatorOfDeposit, validatorOfRounded, UInt64.toNat_min,
      UInt64.toNat_sub_of_le _ _ rounded]
    omega
  · simpa only [effectiveAt, actualBalanceAt, validators, balances,
      Array.getElem?_push, matched, Ne.symm same, ↓reduceIte] using holds i large

private theorem admissionFunded_deposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {deposit : PendingDeposit} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : applyPendingDeposit config checks s deposit = .ok t) : AdmissionFunded n t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact holds
  · exact admissionFunded_increase holds ok
  · exact admissionFunded_add holds matched ok

private theorem admissionFunded_applyDeposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : applyDeposit config checks s key credentials amount signature = .ok t) :
    AdmissionFunded n t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact holds
  · exact holds
  · simpa only [AdmissionFunded, effectiveAt, actualBalanceAt] using
      admissionFunded_add holds matched added
  · exact admissionFunded_deposit holds matched ok

private theorem admissionFunded_processDeposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {before : f < .hegota} {deposit : Deposit}
    (holds : AdmissionFunded n s) (matched : BalancesMatch s)
    (ok : processDeposit config checks before s deposit = .ok t) : AdmissionFunded n t := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact admissionFunded_applyDeposit
    (s := { s with eth1DepositIndex := fun _ => next }) holds matched credited

private theorem admissionFunded_kept {f : Fork} {s t : BeaconState preset f}
    {n : Nat} (holds : AdmissionFunded n s) (kept : EffectiveKept s t)
    (size : t.validators.data.size = s.validators.data.size)
    (balances : t.balances = s.balances) : AdmissionFunded n t := by
  intro i large
  by_cases inside : i < s.validators.data.size
  · rw [kept i inside]
    simpa only [actualBalanceAt, balances] using holds i large
  · have absent : t.validators.data[i]? = none := by
      apply Array.getElem?_eq_none; omega
    simp [effectiveAt, absent]

private theorem admissionFunded_exit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index : ValidatorIndex} (holds : AdmissionFunded n s)
    (ok : initiateValidatorExit config s index = .ok t) : AdmissionFunded n t := by
  have balances : t.balances = s.balances := by
    obtain ⟨_, _, unchanged | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
    · rw [unchanged.2]
    · obtain ⟨_, rfl⟩ := setValidator_ok set
      exact (exitQueue_validators_removed queue).2
  exact admissionFunded_kept holds (effectiveKept_exit ok) (sameSizes_initiateValidatorExit ok).1
    balances

private theorem admissionFunded_blsChange {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {signed : SignedBLSToExecutionChange} (holds : AdmissionFunded n s)
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : AdmissionFunded n t := by
  have balances : t.balances = s.balances := by
    rw [processBlsToExecutionChange_frame ok]
  exact admissionFunded_kept holds (effectiveKept_blsChange ok)
    (sameSizes_processBlsToExecutionChange ok).1 balances

private theorem admissionFunded_partial {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {index : ValidatorIndex} {v : Validator}
    {amount owed : Gwei} (holds : AdmissionFunded n s)
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    AdmissionFunded n t := by
  obtain ⟨validators, balances, _⟩ := requestPartialWithdrawal_kept ok
  simpa only [AdmissionFunded, effectiveAt, actualBalanceAt, validators, balances] using holds

private theorem admissionFunded_withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (holds : AdmissionFunded n s)
    (ok : processWithdrawalRequest config s electra request = .ok t) : AdmissionFunded n t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact holds
  · exact admissionFunded_exit holds exited
  · exact admissionFunded_partial holds withdrawn

private theorem admissionFunded_compounding {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {index : ValidatorIndex}
    (holds : AdmissionFunded n s) (old : index.toNat < n)
    (ok : switchToCompoundingValidator s electra index = .ok t) : AdmissionFunded n t := by
  have size := (switchToCompoundingValidator_compounding ok).1.1
  have kept := effectiveKept_compounding ok
  have balances : ∀ i, n ≤ i → t.balances.data[i]? = s.balances.data[i]? := by
    obtain ⟨run, after⟩ := switchToCompoundingValidator_steps ok
    obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    -- The new credentials keep the balances.
    have same : run.switched.balances = s.balances := by
      rw [switched]
      rfl
    intro i large
    have different : i ≠ index.toNat := by omega
    rw [after.trans queued, queue.getElem?_balances_result, same]
    simp [different]
  intro i large
  by_cases inside : i < s.validators.data.size
  · rw [kept i inside]
    simpa only [actualBalanceAt, balances i large] using holds i large
  · have absent : t.validators.data[i]? = none := by
      apply Array.getElem?_eq_none; omega
    simp [effectiveAt, absent]

private theorem admissionFunded_consolidate {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex}
    {source : Validator} (holds : AdmissionFunded n s)
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    AdmissionFunded n t :=
  admissionFunded_kept holds (effectiveKept_consolidate found ok)
    (sameSizes_queueConsolidation ok).1 (queueConsolidation_balances ok)

private theorem admissionFunded_consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (holds : AdmissionFunded n s)
    (pending : ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : processConsolidationRequest config s electra request = .ok t) : AdmissionFunded n t := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact holds
  · -- A validator from the index `n` on is not active, so it cannot pass the switch check.
    refine admissionFunded_compounding holds (Nat.lt_of_not_le fun large => ?_) switched
    have epochs := pending index.toNat validator large switch.found
    have inactive : isActiveValidator validator (getCurrentEpoch s) = false := by
      simp only [isActiveValidator, epochs.1, epochs.2, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases h : FAR_FUTURE_EPOCH ≤ getCurrentEpoch s
      · exact Or.inr (UInt64.not_lt.mpr h)
      · exact Or.inl h
    have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, inactive, Bool.and_false, Bool.false_and,
      Bool.false_eq_true] at valid
  · exact admissionFunded_consolidate holds accepted.sourceAt queued

private theorem admissionFunded_requests {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (holds : AdmissionFunded n s)
    (pending : ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : processExecutionRequests config s body electra = .ok t) : AdmissionFunded n t := by
  let Funded (a : BeaconState preset f) : Prop := AdmissionFunded n a ∧
    ∀ i v, n ≤ i → a.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH
  have preserved : Funded s → Funded t :=
    processExecutionRequests_step_of (fun a b => Funded a → Funded b) (fun _ prior => prior)
      (fun one two prior => two (one prior))
      (fun ok prior => by
        have validators := validators_processDepositRequest ok
        have balances := balances_processDepositRequest ok
        exact ⟨by simpa only [AdmissionFunded, effectiveAt, actualBalanceAt, validators, balances]
            using prior.1,
          by simpa only [validators] using prior.2⟩)
      (fun ok prior => ⟨admissionFunded_withdrawalRequest prior.1 ok,
        processWithdrawalRequest_epochs_unassigned ok prior.2⟩)
      (fun ok prior => ⟨admissionFunded_consolidationRequest prior.1 prior.2 ok,
        processConsolidationRequest_epochs_unassigned ok prior.2⟩) ok
  exact (preserved ⟨holds, pending⟩).1

private theorem balanceDrift_unassigned_before {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {n : Nat}
    (lifecycle : RegistryLifecycle s t)
    (pending : ∀ i v, n ≤ i → t.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  intro i v large found
  obtain ⟨w, located, life⟩ := lifecycle.validators i v found
  have epochs := pending i w large located
  constructor
  · by_contra assigned
    exact assigned ((life.activationEpoch assigned).symm.trans epochs.1)
  · by_contra assigned
    exact assigned ((life.exitEpoch assigned).symm.trans epochs.2)

/-- Block operations fund every validator that they admit, from its deposit.

The three folds before the deposits keep the registry size, so no entry needs funding there.

After them each step funds new entries if the entries of its end state are still unassigned.

The end state of the operations has all new entries unassigned. -/
private theorem admissionFunded_operations {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {parentSlot : Slot}
    (matched : BalancesMatch s)
    (ok : processOperations config checks s body parentSlot = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  let n := s.validators.data.size
  let Pending (a : BeaconState preset f) : Prop := ∀ i v, n ≤ i → a.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH
  let Funds (a b : BeaconState preset f) : Prop := RegistryLifecycle a b ∧
    (Pending b → AdmissionFunded n a → BalancesMatch a → AdmissionFunded n b ∧ BalancesMatch b)
  have refl (a : BeaconState preset f) : Funds a a := ⟨.refl a, fun _ funded m => ⟨funded, m⟩⟩
  have trans {a b c : BeaconState preset f} (one : Funds a b) (two : Funds b c) : Funds a c :=
    ⟨one.1.trans two.1, fun pending funded m =>
      have middle := one.2 (balanceDrift_unassigned_before two.1 pending) funded m
      two.2 pending middle.1 middle.2⟩
  obtain ⟨attested, before, rest⟩ :=
    processOperations_parts_of SameSizes Funds SameSizes.refl (fun one two => one.trans two)
      (fun ok => sameSizes_processProposerSlashing ok)
      (fun ok => sameSizes_processAttesterSlashing ok)
      (fun ok => sameSizes_processAttestation ok)
      refl trans
      (fun deposited => ⟨registryLifecycle_processDeposit deposited, fun _ funded m =>
        ⟨admissionFunded_processDeposit funded m deposited,
          balancesMatch_processDeposit deposited m⟩⟩)
      (fun exited => ⟨registryLifecycle_processVoluntaryExit exited, fun _ funded m =>
        ⟨admissionFunded_exit funded (processVoluntaryExit_initiates exited),
          balancesMatch_of_sameSizes (sameSizes_processVoluntaryExit exited) m⟩⟩)
      (fun changed => ⟨registryLifecycle_processBlsToExecutionChange changed, fun _ funded m =>
        ⟨admissionFunded_blsChange funded changed,
          balancesMatch_of_sameSizes (sameSizes_processBlsToExecutionChange changed) m⟩⟩)
      (fun requested => ⟨registryLifecycle_processExecutionRequests requested,
        fun pending funded m => ⟨admissionFunded_requests funded (balanceDrift_unassigned_before
          (registryLifecycle_processExecutionRequests requested) pending) requested,
          (frame_processExecutionRequests requested).toFrame.balancesMatch m⟩⟩) ok
  have initial : AdmissionFunded n attested := by
    change AdmissionFunded s.validators.data.size attested
    rw [← before.1]
    exact admissionFunded_empty _
  exact (rest.2 (processOperations_new_validator_epochs_unassigned ok) initial
    (balancesMatch_of_sameSizes before matched)).1

/-- A block funds every validator that it admits.

The steps before the operations keep the size of the registry and the keys.

They also keep the current sync committee.

The sync aggregate then pays only validators whose keys were in the registry before the block. -/
private theorem admissionFunded_block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (matched : BalancesMatch s)
    (keys : ∀ altair : .altair ≤ f ∧ f < .pq,
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ∈ validatorKeys s)
    (ok : processBlock config checks engine s block = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have started := OperationsInput.of_run run.input
  have head (altair : .altair ≤ f ∧ f < .pq) :
      run.input.result.currentSyncCommittee altair = s.currentSyncCommittee altair :=
    OperationsInput.step_of (fun a b : BeaconState preset f =>
        b.currentSyncCommittee altair = a.currentSyncCommittee altair) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ paid => processParentExecutionPayload_currentSyncCommittee altair paid)
      (fun headed => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed; rfl)
      (fun _ executed => processBlockExecution_currentSyncCommittee altair executed)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        rfl)
      (fun _ voted => by obtain ⟨_, _, rest⟩ := processEth1Data_eq voted; rw [← rest])
      started
  have frame := frame_operationsInput started
  have funded := admissionFunded_operations (frame.balancesMatch matched) run.operatedOk
  rw [started.validators_size_eq] at funded
  by_cases altair : .altair ≤ f ∧ f < .pq
  · apply admissionFunded_sync funded ?_ (run.syncedOk altair)
    intro key member index indexed
    apply balanceDrift_indexOfPubkey_lt ?_ indexed
    apply balanceDrift_old_key
      (frame.pubkeysPrefix.trans (frame_processOperations run.operatedOk).pubkeysPrefix)
    apply keys altair key
    have same : run.operated.currentSyncCommittee altair = s.currentSyncCommittee altair := by
      rw [processOperations_currentSyncCommittee altair run.operatedOk, head altair]
    simpa only [same, Vector.toList_toArray] using (Array.mem_toList_iff.mpr member)
  -- Before Altair and from PQ no sync aggregate runs, so the result is the operated state.
  · rw [show run.result = run.operated from run.syncedBefore altair]
    exact funded

private theorem admissionFunded_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : processPendingDeposits config checks s electra = .ok t) : AdmissionFunded n t := by
  -- Each deposit keeps the balances matched, which the next deposit needs.
  have funded := processPendingDeposits_of
    (fun a b => AdmissionFunded n a ∧ BalancesMatch a → AdmissionFunded n b ∧ BalancesMatch b)
    (fun _ prior => prior) (fun one two prior => two (one prior))
    (fun credited prior => ⟨admissionFunded_deposit prior.1 prior.2 credited,
      (frame_applyPendingDeposit credited).balancesMatch prior.2⟩) (fun _ _ _ prior => prior) ok
  exact (funded ⟨holds, matched⟩).1

private theorem admissionFunded_passConsolidations {f : Fork} {n : Nat} {nextEpoch : Epoch}
    {entries : List PendingConsolidation} {s : BeaconState preset f} {result}
    (holds : AdmissionFunded n s)
    (old : ∀ entry ∈ entries, entry.sourceIndex.toNat < n)
    (ok : passPendingConsolidations nextEpoch s entries = .ok result) :
    AdmissionFunded n result.1 := by
  induction entries generalizing s result with
  | nil => cases ok; exact holds
  | cons entry rest ih =>
    unfold passPendingConsolidations at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok
    split at ok
    · split at ok
      · cases ok
      rename_i output passed
      cases ok
      exact ih (result := output) holds
        (fun entry mem => old entry (List.mem_cons_of_mem _ mem)) passed
    split at ok
    · cases ok; exact holds
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i lowered loweredOk
    split at ok
    · cases ok
    rename_i raised raisedOk
    split at ok
    · cases ok
    rename_i output passed
    cases ok
    exact ih (result := output) (admissionFunded_increase
      (admissionFunded_decrease holds (old entry (List.mem_cons_self))
        (liftAccessor_ok.mp loweredOk)) (liftAccessor_ok.mp raisedOk))
      (fun entry mem => old entry (List.mem_cons_of_mem _ mem)) passed

private theorem admissionFunded_consolidations {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} (holds : AdmissionFunded n s)
    (old : ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
      entry.sourceIndex.toNat < n)
    (ok : processPendingConsolidations s electra = .ok t) : AdmissionFunded n t := by
  obtain ⟨-, _, _, _, pass, -, rfl⟩ := processPendingConsolidations_eq ok
  exact admissionFunded_passConsolidations holds old pass

/-- Validators admitted by an epoch start with an effective balance funded by their balance.

Before pending deposits the registry, the balances and the consolidation queue keep their sizes.

Pending deposits and consolidations then fund new entries, and later stages keep the funding. -/
private theorem admissionFunded_epoch {f : Fork} {s t : BeaconState preset f}
    (matched : BalancesMatch s) (sources : PendingSources s)
    (ok : processEpoch config checks s = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  have transport {a b : BeaconState preset f} {n : Nat} (funded : AdmissionFunded n a)
      (same : b.validators = a.validators ∧ b.balances = a.balances) : AdmissionFunded n b := by
    intro i large
    simpa only [effectiveAt, actualBalanceAt, same.1, same.2] using funded i large
  obtain ⟨reset, deposited, head, depositedOk, tail⟩ := processEpoch_cut .pendingDeposits ok
  have start : SameSizes s reset ∧ reset.pendingConsolidations = s.pendingConsolidations := by
    refine head.transport
      (fun a b => SameSizes a b ∧ b.pendingConsolidations = a.pendingConsolidations)
      (fun a => ⟨SameSizes.refl a, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
      ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    cases k
    case rewards => exact ⟨processRewardsAndPenalties_sameSizes edge, edge.samePendingQueue nofun⟩
    case registry => exact ⟨sameSizes_processRegistryUpdates edge, edge.samePendingQueue nofun⟩
    case slashings => exact ⟨sameSizes_processSlashings edge, edge.samePendingQueue nofun⟩
    case justification | inactivity | eth1Reset =>
      have kept := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
      exact ⟨⟨congrArg (·.data.size) kept.1, congrArg (·.data.size) kept.2.1⟩, kept.2.2.1⟩
    all_goals exact absurd member (by decide)
  have size := start.1.1
  obtain ⟨settled, consolidated, early, consolidatedOk, tail⟩ :=
    tail.cut_after (last := .pendingConsolidations) (by decide)
  obtain ⟨cleared, paid, late, paidOk, tail⟩ := tail.cut_after (last := .payments) (by decide)
  obtain ⟨ready, balanced, between, balancedOk, tail⟩ :=
    tail.cut_after (last := .effectiveBalances) (by decide)
  -- The stages around the consolidations keep the registry, the balances and the queue.
  have earlySame := EpochTrace.records (by decide) early
  have lateSame := EpochTrace.records (by decide) late
  -- Before pending deposits the registry has its old size, so no entry needs funding yet.
  have pending : AdmissionFunded s.validators.data.size consolidated := by
    have depositEdge := EpochStage.action_cases.mp depositedOk
    have consolidationEdge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at depositEdge consolidationEdge
    rw [← size]
    by_cases electra : Fork.pectra ≤ f
    · simp only [electra, ↓reduceDIte] at depositEdge consolidationEdge
      have atDeposited := admissionFunded_pendingDeposits (admissionFunded_empty reset)
        (balancesMatch_of_sameSizes start.1 matched) depositEdge
      apply admissionFunded_consolidations
        (transport atDeposited ⟨earlySame.1, earlySame.2.1⟩) ?_ consolidationEdge
      simpa only [earlySame.2.2.1, processPendingDeposits_pendingConsolidations depositEdge,
        start.2, size] using sources electra
    · simp only [electra, ↓reduceDIte] at depositEdge consolidationEdge
      subst depositEdge consolidationEdge
      exact transport (admissionFunded_empty _) ⟨earlySame.1, earlySame.2.1⟩
  have paidEdge := EpochStage.action_cases.mp paidOk
  have atPaid := transport (transport pending ⟨lateSame.1, lateSame.2.1⟩)
    ⟨paidEdge.validators_eq ⟨nofun, nofun, nofun⟩,
      paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩⟩
  have betweenSame := sameBalancesRegistryScores_between between
  have atReady := transport atPaid ⟨betweenSame.2.1, betweenSame.1⟩
  have updated := EpochStage.action_cases.mp balancedOk
  change processEffectiveBalanceUpdates ready = .ok balanced at updated
  have atBalanced : AdmissionFunded s.validators.data.size balanced := by
    intro i large
    have bound := balanceDrift_update_upper updated i
    simpa only [actualBalanceAt, processEffectiveBalanceUpdates_balances updated] using
      bound.trans (max_le (atReady i large) (Nat.le_refl _))
  exact transport atBalanced (balanceDrift_late tail)

private theorem admissionFunded_slot {f : Fork} {s t : BeaconState preset f}
    (matched : BalancesMatch s) (sources : PendingSources s)
    (ok : advanceSlot config checks s = .ok t) : AdmissionFunded s.validators.data.size t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases advance
  · have funded := admissionFunded_epoch (s := _) (t := run.epoched) (by exact matched)
      (by exact sources) advance
    exact funded
  · rw [AdvanceSlotRun.result, same]
    exact admissionFunded_empty s

private theorem balanceDrift_join_of_admission {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, a run from `x` to `y`, and a registry position `i`.
    (shared : Run config checks g x) (tail : Run config checks x y) (i : Nat)
    -- The position `i` is past the registry of `x`.
    (newKey : x.state.validators.data.size ≤ i)
    -- The registry and the balances of `x` have one entry for each validator.
    (matched : BalancesMatch x.state)
    -- Each step after `g` from a registry that ends before `i` funds what it gives at `i`.
    (admitted : ∀ {a b : ForkedBeaconState preset}, Run config checks g a →
      (step : Step config checks a b) → a.state.validators.data.size ≤ i →
      -- The larger of the effective balance and the balance it leaves is at most its increases.
      max (effectiveAt b i) (actualBalanceAt b i) ≤ pathCredits i step.balancePath) :
    -- At `y`, the larger of the two is at most the increases at `i` along the run.
    max (effectiveAt y i) (actualBalanceAt y i) ≤ pathCredits i tail.balancePath := by
  induction tail with
  | nil =>
    have absent : x.state.balances.data[i]? = none := by
      apply Array.getElem?_eq_none; rw [matched]; exact newKey
    simp [Run.balancePath, pathCredits, effectiveAt, actualBalanceAt, absent,
      Array.getElem?_eq_none newKey]
  | @snoc middle last pre step ih =>
    have prior := ih
    have credits : pathCredits i (pre.snoc step).balancePath =
        pathCredits i pre.balancePath + pathCredits i step.balancePath := by
      obtain ⟨initial, path⟩ := Run.balancePath_last pre
      cases step with
      | block engine signed due ok =>
        simp only [Run.balancePath, Step.balancePath, path, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [pathCredits_append]
        simp [pathCredits]
      | slot ok =>
        obtain ⟨next, advanced, _⟩ := bind_ok_iff.mp ok
        simp only [Run.balancePath, Step.balancePath, advanced, Except.toOption,
          path, List.append_assoc, List.cons_append, List.nil_append]
        rw [pathCredits_append]
        simp [pathCredits]
    rw [credits]
    by_cases present : i < middle.state.validators.data.size
    · have gained := balanceDrift_gain (.snoc .nil step) i present
      have single : pathCredits i (Run.snoc Run.nil step).balancePath =
          pathCredits i step.balancePath := by
        cases step with
        | block engine signed due ok => simp [Run.balancePath, Step.balancePath, pathCredits]
        | slot ok =>
          obtain ⟨next, advanced, _⟩ := bind_ok_iff.mp ok
          simp [Run.balancePath, Step.balancePath, advanced, Except.toOption, pathCredits]
      rw [single] at gained
      omega
    · exact (admitted (shared.append pre) step (by omega)).trans (Nat.le_add_left _ _)

private theorem balanceDrift_admission_step {g x y : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (sources : PendingSources x.state) (step : Step config checks x y)
    (i : Nat) (absent : x.state.validators.data.size ≤ i) :
    max (effectiveAt y i) (actualBalanceAt y i) ≤ pathCredits i step.balancePath := by
  have matched := reachable_balancesMatch run genesis
  change x.state.balances.data.size = x.state.validators.data.size at matched
  have zero : actualBalanceAt x i = 0 := by
    have missing : x.state.balances.data[i]? = none :=
      Array.getElem?_eq_none (by simpa only [matched] using absent)
    simp only [actualBalanceAt, missing, Option.map_none, Option.getD_none]
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have funded := admissionFunded_block matched
      (fun altair => (run.syncCommittee_keys genesis altair).1)
      blockRun.processedOk i absent
    simp only [Step.balancePath, pathCredits, zero, Nat.sub_zero, Nat.add_zero]
    exact max_le funded (Nat.le_refl _)
  | slot ok =>
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
    have funded := admissionFunded_slot matched sources advanced i absent
    change effectiveAt ⟨x.fork, next⟩ i ≤ actualBalanceAt ⟨x.fork, next⟩ i at funded
    have upper := balanceDrift_upgrades_upper upgraded i
    simp only [Step.balancePath, advanced, Except.toOption, pathCredits, zero,
      Nat.sub_zero, Nat.add_zero]
    omega

private theorem balanceDrift_join_of_sources {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (sources : ∀ {a : ForkedBeaconState preset}, Run config checks g a → PendingSources a.state)
    (i : Nat) (newKey : x.state.validators.data.size ≤ i) :
    effectiveAt y i ≤ pathCredits i tail.balancePath := by
  apply (Nat.le_max_left _ _).trans
  apply balanceDrift_join_of_admission shared tail i newKey
    (reachable_balancesMatch shared genesis)
  intro a b run step absent
  exact balanceDrift_admission_step run genesis (sources run) step i absent

/-- New keys are bounded from their actual admission balance, not a fictitious zero receipt. -/
theorem joining_growth_from_admission {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (i : Nat) (newKey : x.state.validators.data.size ≤ i) :
    effectiveAt y i ≤ pathCredits i tail.balancePath :=
  -- A validator admitted along a run starts with an effective balance funded by its own balance.
  balanceDrift_join_of_sources shared tail genesis
    (fun run => run.pendingConsolidation_sources genesis) i newKey

/-! ## The proposer across the steps of a slashing -/

section SlashDebit

variable {fork : Fork}

/-- A state reads the same proposer as an earlier state when it keeps four things of it.

These are the slot, the payload inputs, activity and effective balances. -/
theorem getBeaconProposerIndex_of_kept {r w : BeaconState preset fork}
    (keeps : StepKeeps r w) (inputs : PayloadInputs r w) (effective : EffectiveKept r w) :
    getBeaconProposerIndex w = getBeaconProposerIndex r := by
  apply getBeaconProposerIndex_congr inputs.slot inputs.randaoMixes
    (fun fulu => by rw [inputs.proposerLookahead])
    (keeps.2.2.getActiveValidatorIndicesChecked_eq (getCurrentEpoch_le_activityFixedEpoch r))
  intro j inside
  have same := effective j inside
  have inside' := Nat.lt_of_lt_of_le inside keeps.1
  simp only [effectiveAt, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside',
    Option.map_some, Option.getD_some] at same
  rw [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside', Option.map_some,
    Option.map_some, UInt64.toNat_inj.mp same]

/-- The proposer read after the first steps of a slashing equals that of an earlier state. -/
theorem getBeaconProposerIndex_slashDebit
    {r u exited marked lowered : BeaconState preset fork} {index : ValidatorIndex}
    {current : Validator} {withdrawableEpoch : Epoch}
    {slashings : Serialization.Ssz.RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat}
    {penalty : Gwei}
    -- From `r` to `u` the registry does not shrink, and the slot and activity stay.
    (keeps : StepKeeps r u)
    -- The states `r` and `u` agree on what the checks of a payload and of a bid read.
    (inputs : PayloadInputs r u)
    -- Each validator of `r` keeps its effective balance in `u`.
    (effective : EffectiveKept r u)
    -- The first step of the slashing, the exit of the validator at `index`, takes `u` to `exited`.
    (exitOk : initiateValidatorExit config u index = .ok exited)
    -- The validator at `index` in `exited` is `current`.
    (currentOk : getValidator exited index = .ok current)
    -- Writing `current` as slashed with `withdrawableEpoch` at `index` takes `exited` to `marked`.
    (markedOk : exited.setValidator index { current with slashed := true, withdrawableEpoch } =
      .ok marked)
    -- The slashings write and the debit of `penalty` at `index` take `marked` to `lowered`.
    (lowerOk : decreaseBalance { marked with slashings } index penalty = .ok lowered) :
    -- The proposer reads of `lowered` and `r` are equal, whether they succeed or fail.
    getBeaconProposerIndex lowered = getBeaconProposerIndex r := by
  have exitGrows := (frame_initiateValidatorExit exitOk).registryGrows
  have markedSize := (sameSizes_setValidator markedOk).1
  have keepsLowered : StepKeeps r lowered :=
    ((keeps.trans (stepKeeps_initiateValidatorExit exitOk)).trans
      ((stepKeeps_setValidator currentOk (fun _ _ => by rfl) markedOk).trans
        (StepKeeps.of_validators (state := marked) (after := { marked with slashings })))).trans
      (stepKeeps_decreaseBalance lowerOk)
  have inputsLowered : PayloadInputs r lowered :=
    ((inputs.trans (payloadInputs_initiateValidatorExit exitOk)).trans
      ((payloadInputs_setValidator markedOk).trans
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
          PayloadInputs marked { marked with slashings }))).trans
      (payloadInputs_decreaseBalance lowerOk)
  have effectiveLowered : EffectiveKept r lowered :=
    EffectiveKept.trans effective
      (EffectiveKept.trans
        (EffectiveKept.trans (effectiveKept_exit exitOk)
          (effectiveKept_setValidator currentOk markedOk rfl) exitGrows)
        (EffectiveKept.trans (effectiveKept_data (s := marked) (t := { marked with slashings }))
          (effectiveKept_decrease lowerOk) (Nat.le_refl _))
        (exitGrows.trans (Nat.le_of_eq markedSize.symm)))
      keeps.1
  exact getBeaconProposerIndex_of_kept keepsLowered inputsLowered effectiveLowered

end SlashDebit

/-- An epoch-crossing slot ends within the hysteresis bands if the fork does not advance.

The same holds from Fulu when the slot ends before Gloas.

It assumes `preset.IncrementWithinUpwardBand`: a positive increment within the upward band. -/
theorem hysteresis_of_crossing_slot {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (bands : preset.IncrementWithinUpwardBand)
    (stable : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam))
    (crossing : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat) :
    Hysteresis n.state := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have slot : n.state.slot = next.slot := processUpgrades_slot upgraded
  have boundary := nextSlot_boundary_of_crossing (advanceSlotAcross_cases ok).1
    (by simpa only [getCurrentEpoch_toNat] using crossing)
  obtain rfl := processUpgrades_eq_of_window (z := ⟨m.fork, next⟩) upgraded stable
  exact hysteresis_of_advanceSlot bands advanced boundary

/-- An effective balance of a state with the invariant is a whole number of increments.

It assumes `MaxEffectiveBalancesAligned preset`, the aligned caps of the preset.

An index outside the registry reads zero. -/
theorem Invariant.effective_aligned {x : ForkedBeaconState preset} (holds : Invariant x.state)
    (aligned : MaxEffectiveBalancesAligned preset) (i : ℕ) :
    effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  have whole := holds.aligned aligned
  cases found : x.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have := congrArg UInt64.toNat (whole v (Array.mem_of_getElem? found))
    simpa [effectiveAt, found, UInt64.toNat_mod] using this

/-- A step keeps an existing effective balance or leaves it backed by its ending balance.

The step stays on one fork or runs from Fulu to before Gloas. -/
private theorem effective_origin_step {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (i : ℕ) (inside : i < m.state.validators.data.size)
    (stable : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam)) :
    effectiveAt n i = effectiveAt m i ∨ effectiveAt n i ≤ actualBalanceAt n i := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact .inl (effectiveKept_processBlock blockRun.processedOk i inside)
  | slot ok =>
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_window (z := ⟨m.fork, next⟩) upgraded stable
    exact effective_origin_slot advanced i inside

/-- An existing effective balance ends equal to its start value, or it has a funded origin. -/
theorem Run.effective_origin {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (tail : Run config checks x y)
    -- The run stays on one fork, or starts from Fulu and ends before Gloas.
    (stable : y.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ y.fork < .glamsterdam))
    -- A position `i` of the registry of `x`.
    (i : Nat) (inside : i < x.state.validators.data.size) :
    -- The effective balance at `i` ends equal to its start value.
    effectiveAt y i = effectiveAt x i ∨
      -- Or the run splits at a witness `m`.
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
        -- The effective balance at `i` in `m` equals the end value.
        pre.append post = tail ∧ effectiveAt y i = effectiveAt m i ∧
          -- In `m` that effective balance is at most the balance.
          effectiveAt m i ≤ actualBalanceAt m i := by
  induction tail with
  | nil => exact .inl rfl
  | @snoc m n pre step ih =>
    have xm := fork_le_of_chainSteps pre.chainSteps
    have mn := step.chainStep.fork_le
    have mid : m.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ m.fork < .glamsterdam) :=
      stable.elim (fun fixed => .inl (Nat.le_trans mn fixed))
        (fun ⟨f, e⟩ => .inr ⟨f, Nat.lt_of_le_of_lt mn e⟩)
    have last : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam) :=
      stable.elim (fun fixed => .inl (Nat.le_trans fixed xm))
        (fun ⟨f, e⟩ => .inr ⟨Nat.le_trans f xm, e⟩)
    have room := Nat.lt_of_lt_of_le inside pre.validators_size_le
    rcases effective_origin_step step i room last with kept | set
    · rcases ih mid with same | ⟨k, head, rest, split, eq, below⟩
      · exact .inl (kept.trans same)
      · exact .inr ⟨k, head, rest.snoc step, by simp only [Run.append, split], kept.trans eq, below⟩
    · exact .inr ⟨n, pre.snoc step, .nil, rfl, rfl, set⟩

end EthLib.Consensus
