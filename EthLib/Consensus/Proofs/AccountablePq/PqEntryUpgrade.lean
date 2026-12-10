module

public import EthLib.Consensus.Proofs.AccountablePq.UpgradeDrift
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound

import Batteries.Data.UInt

/-!
# The observables of the a priori drift across the upgrade to PQ

The upgrade to PQ keeps the epoch, the queue starts and carries, and the deposit carry.

It also keeps the start score.

A validator without a PQ registration exits at the current epoch.

So it leaves every sum over the validators active from that epoch on.

A sum that a moved exit can join grows by at most the stake, or the number, of moved validators.

A moved validator has no PQ data, and its exit was after the current epoch.

The upgrade adds no active validator.

The due consolidation credits after it are at most all credits before it.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config}
  {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}

/-! ## Helpers -/

/-- A pointwise bound on two lists of one length bounds the sums of their indexed maps. -/
private theorem sum_zipIdx_map_le {α β : Type} (F : α × Nat → Nat) (G : β × Nat → Nat) :
    ∀ (l₁ : List α) (l₂ : List β) (k : Nat), l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), F (l₁[i], i + k) ≤ G (l₂[i], i + k)) →
      ((l₁.zipIdx k).map F).sum ≤ ((l₂.zipIdx k).map G).sum
  | [], [], _, _, _ => le_refl _
  | a :: t₁, b :: t₂, k, len, point => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    have head := point 0 (by simp) (by simp)
    rw [Nat.zero_add] at head
    refine Nat.add_le_add head ?_
    refine sum_zipIdx_map_le F G t₁ t₂ (k + 1) (by simpa using len) fun i h₁ h₂ => ?_
    have step := point (i + 1) (by simp; omega) (by simp; omega)
    rwa [show i + 1 + k = i + (k + 1) by omega, List.getElem_cons_succ,
      List.getElem_cons_succ] at step
  | [], _ :: _, _, len, _ => by simp at len
  | _ :: _, [], _, len, _ => by simp at len

/-- A pointwise bound on two lists of one length bounds the sums of their maps. -/
private theorem sum_map_le {α β : Type} (f : α → Nat) (g : β → Nat) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), f l₁[i] ≤ g l₂[i]) →
      (l₁.map f).sum ≤ (l₂.map g).sum
  | [], [], _, _ => le_refl _
  | a :: t₁, b :: t₂, len, point => by
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add (point 0 (by simp) (by simp)) ?_
    exact sum_map_le f g t₁ t₂ (by simpa using len) fun i h₁ h₂ =>
      point (i + 1) (by simp; omega) (by simp; omega)
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

/-- A sum over the active indices is a sum over the registry with the inactive terms zero. -/
private theorem sum_map_active {fork : Fork} (s : BeaconState preset fork) (epoch : Epoch)
    (h : ValidatorIndex → Nat) :
    ((getActiveValidatorIndices s epoch).map h).sum =
      (s.validators.data.toList.zipIdx.map fun x =>
        if isActiveValidator x.1 epoch then h x.2.toUInt64 else 0).sum := by
  unfold getActiveValidatorIndices
  induction s.validators.data.toList.zipIdx with
  | nil => rfl
  | cons a t ih =>
    by_cases active : isActiveValidator a.1 epoch <;> simp [active, ih]

/-- A left fold of `max` over a range is monotone in the mapped function. -/
private theorem foldl_max_map_le (f g : Nat → Nat) (point : ∀ e, f e ≤ g e) :
    ∀ (l : List Nat) (a b : Nat), a ≤ b → (l.map f).foldl max a ≤ (l.map g).foldl max b
  | [], _, _, le => le
  | e :: t, a, b, le => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_max_map_le f g point t _ _ (max_le_max le (point e))

/-- A pointwise bound by a sum bounds the sum of the maps by the sum of the two sums. -/
private theorem sum_map_le_add {α : Type} (f g : α → Nat) (e : α × Nat → Nat) (l₁ l₂ : List α)
    (len : l₁.length = l₂.length)
    (point : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), f l₁[i] ≤ g l₂[i] + e (l₂[i], i)) :
    (l₁.map f).sum ≤ (l₂.map g).sum + (l₂.zipIdx.map e).sum := by
  rw [← List.zipIdx_map_fst 0 l₁, ← List.zipIdx_map_fst 0 l₂, List.map_map, List.map_map,
    List.zipIdx_map_fst, ← List.sum_map_add]
  exact sum_zipIdx_map_le _ _ l₁ l₂ 0 len fun i h₁ h₂ => by simpa using point i h₁ h₂

/-- A count is the sum of one for each element that satisfies the predicate. -/
private theorem countP_eq_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- A right fold of `max` over a range grows by at most a pointwise slack. -/
private theorem foldr_max_map_le_add (f g : Nat → Nat) (m : Nat) (point : ∀ t, f t ≤ g t + m) :
    ∀ l : List Nat, (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 + m
  | [] => Nat.zero_le _
  | t :: l => by
    simp only [List.map_cons, List.foldr_cons]
    exact max_le ((point t).trans (Nat.add_le_add_right (le_max_left _ _) m))
      ((foldr_max_map_le_add f g m point l).trans (Nat.add_le_add_right (le_max_right _ _) m))

/-- The upgrade to PQ keeps the slot. -/
private theorem slot_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    after.slot = pre.slot :=
  (upgradeFrame_upgradeToPq computed).slot

/-- The upgrade to PQ keeps the balances. -/
private theorem balances_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    after.balances.data = pre.balances.data := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the pending consolidations. -/
private theorem pendingConsolidations_upgradeToPq (computed : upgradeToPq config pre = .ok after)
    (late : .pectra ≤ Fork.pq) (early : .pectra ≤ Fork.hegota) :
    (after.pendingConsolidations late).data = (pre.pendingConsolidations early).data := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ migrates the validator at each position. -/
private theorem migrated_getElem (computed : upgradeToPq config pre = .ok after) (i : Nat)
    (h : i < pre.validators.data.size) (h' : i < after.validators.data.size) :
    PqMigrated config pre i.toUInt64 pre.validators.data[i] after.validators.data[i] := by
  obtain ⟨migrated, found, holds⟩ := upgradeToPq_validator computed (Array.getElem?_eq_getElem h)
  rw [Array.getElem?_eq_getElem h'] at found
  cases found
  exact holds

/-- A migrated validator keeps its balance fields and does not move its exits later.

If it is active at the current epoch after the upgrade, it keeps its exit epochs. -/
theorem migrated_facts {index : ValidatorIndex} {v w : Validator}
    (holds : PqMigrated config pre index v w) :
    w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed ∧
      w.activationEpoch = v.activationEpoch ∧
      w.withdrawalCredentials = v.withdrawalCredentials ∧ w.exitEpoch ≤ v.exitEpoch ∧
      w.withdrawableEpoch.toNat ≤ v.withdrawableEpoch.toNat ∧
      (isActiveValidator w (getCurrentEpoch pre) = true →
        w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) := by
  have withdrawable := (PqMigrated.withdrawableEpoch_le holds).1
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨rfl, rfl, rfl, rfl, UInt64.le_refl _, withdrawable, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨-, rfl⟩ := holds
    refine ⟨rfl, rfl, rfl, rfl, UInt64.le_iff_toNat_le.mpr (by simp [UInt64.toNat_min]),
      withdrawable, fun active => ?_⟩
    -- An unregistered validator exits by the current epoch, so it is not active there.
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_min] at active
    omega

/-- A migrated validator active in an epoch was active in it before. -/
private theorem migrated_active {index : ValidatorIndex} {v w : Validator}
    (holds : PqMigrated config pre index v w) (epoch : Epoch)
    (active : isActiveValidator w epoch = true) : isActiveValidator v epoch = true := by
  obtain ⟨-, -, activation, -, exit, -⟩ := migrated_facts holds
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at active exit ⊢
  rw [activation] at active
  omega

/-- A term guarded by a weaker condition is at least the term guarded by a stronger one. -/
private theorem ite_le_ite {A B : Prop} [Decidable A] [Decidable B] (imp : A → B) (x : Nat) :
    (if A then x else 0) ≤ (if B then x else 0) := by
  by_cases a : A
  · simp [a, imp a]
  · simp [a]

/-- The largest effective balance of a validator is the same at Heze and at PQ. -/
private theorem withdrawalMax_pq {v w : Validator}
    (same : w.withdrawalCredentials = v.withdrawalCredentials) :
    withdrawalMaxEffectiveBalance preset .pq w =
      withdrawalMaxEffectiveBalance preset .hegota v := by
  have late : Fork.pectra ≤ Fork.pq := by decide
  have early : Fork.pectra ≤ Fork.hegota := by decide
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
  simp only [late, early, ↓reduceIte, same]

/-- The upgrade to PQ keeps the effective balance at each position. -/
private theorem effectiveAt_upgradeToPq (computed : upgradeToPq config pre = .ok after) (j : Nat) :
    effectiveAt ⟨.pq, after⟩ j = effectiveAt ⟨.hegota, pre⟩ j := by
  have size := upgradeToPq_validators_size computed
  unfold effectiveAt
  dsimp only
  by_cases inside : j < pre.validators.data.size
  · rw [Array.getElem?_eq_getElem (size ▸ inside), Array.getElem?_eq_getElem inside]
    simp [(migrated_facts (migrated_getElem computed j inside (size ▸ inside))).1]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The upgrade to PQ keeps the balance at each position. -/
private theorem actualBalanceAt_upgradeToPq (computed : upgradeToPq config pre = .ok after)
    (j : Nat) : actualBalanceAt ⟨.pq, after⟩ j = actualBalanceAt ⟨.hegota, pre⟩ j := by
  unfold actualBalanceAt
  dsimp only
  rw [balances_upgradeToPq computed]

/-- The upgrade to PQ keeps the capped balance at each position. -/
private theorem potential_upgradeToPq (computed : upgradeToPq config pre = .ok after) (j : Nat) :
    Internal.potential ⟨.pq, after⟩ j = Internal.potential ⟨.hegota, pre⟩ j := by
  have size := upgradeToPq_validators_size computed
  unfold Internal.potential
  rw [actualBalanceAt_upgradeToPq computed]
  dsimp only
  by_cases inside : j < pre.validators.data.size
  · rw [Array.getElem?_eq_getElem (size ▸ inside), Array.getElem?_eq_getElem inside]
    have facts := migrated_facts (migrated_getElem computed j inside (size ▸ inside))
    simp [facts.1, withdrawalMax_pq facts.2.2.2.1]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    rfl

/-! ## Observables that the upgrade keeps -/

/-- The upgrade to PQ keeps the current epoch. -/
theorem getCurrentEpoch_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    getCurrentEpoch after = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, slot_upgradeToPq computed]

/-- The upgrade to PQ keeps the number of epochs of a window. -/
theorem driftHorizon_upgradeToPq (computed : upgradeToPq config pre = .ok after) (high : Nat) :
    driftHorizon (⟨.pq, after⟩ : ForkedBeaconState preset) high =
      driftHorizon (⟨.hegota, pre⟩ : ForkedBeaconState preset) high := by
  simp only [driftHorizon]
  rw [getCurrentEpoch_upgradeToPq computed]

/-- The upgrade to PQ keeps the start of the exit queue. -/
theorem exitQueueStart_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    exitQueueStart (⟨.pq, after⟩ : ForkedBeaconState preset) =
      exitQueueStart (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the start of the consolidation queue. -/
theorem consolidationQueueStart_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    consolidationQueueStart (⟨.pq, after⟩ : ForkedBeaconState preset) =
      consolidationQueueStart (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the carry of both queues. -/
theorem queueCarry_upgradeToPq (computed : upgradeToPq config pre = .ok after) (high : Nat) :
    queueCarry (⟨.pq, after⟩ : ForkedBeaconState preset) high =
      queueCarry (⟨.hegota, pre⟩ : ForkedBeaconState preset) high := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the deposit carry. -/
theorem fundingCarry_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    fundingCarry (⟨.pq, after⟩ : ForkedBeaconState preset) =
      fundingCarry (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the start score, for any score bias. -/
theorem startInactivityScore_upgradeToPq (computed : upgradeToPq config pre = .ok after)
    (other : Config) :
    startInactivityScore other (⟨.pq, after⟩ : ForkedBeaconState preset) =
      startInactivityScore other (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-- The upgrade to PQ keeps the count of scheduled activations. -/
theorem scheduledActivationCount_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    scheduledActivationCount (⟨.pq, after⟩ : ForkedBeaconState preset) =
      scheduledActivationCount (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  -- Both registries list the same activation epochs.
  have epochs : after.validators.data.toList.map (·.activationEpoch) =
      pre.validators.data.toList.map (·.activationEpoch) := by
    refine List.ext_getElem (by simp [size]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, Array.getElem_toList]
    exact (migrated_facts (migrated_getElem computed i (by simpa using h₂)
      (by simpa using h₁))).2.2.1
  have counted := congrArg (List.countP fun epoch =>
    decide (getCurrentEpoch pre < epoch) && epoch != FAR_FUTURE_EPOCH) epochs
  simp only [List.countP_map] at counted
  unfold scheduledActivationCount
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  exact counted

/-- The upgrade to PQ keeps the stake without an activation epoch. -/
theorem unassignedPreStake_upgradeToPq (computed : upgradeToPq config pre = .ok after) :
    unassignedPreStake (⟨.pq, after⟩ : ForkedBeaconState preset) =
      unassignedPreStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold unassignedPreStake
  apply le_antisymm
  · refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
    have facts := migrated_facts (migrated_getElem computed i (by simpa using h₂)
      (by simpa using h₁))
    simp only [Array.getElem_toList, facts.2.2.1, effectiveAt_upgradeToPq computed,
      actualBalanceAt_upgradeToPq computed, withdrawalMax_pq facts.2.2.2.1, le_refl]
  · refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
    have facts := migrated_facts (migrated_getElem computed i (by simpa using h₁)
      (by simpa using h₂))
    simp only [Array.getElem_toList, facts.2.2.1, effectiveAt_upgradeToPq computed,
      actualBalanceAt_upgradeToPq computed, withdrawalMax_pq facts.2.2.2.1, le_refl]

/-- The upgrade to PQ keeps the due partial withdrawals of a window. -/
theorem duePartialWithdrawals_upgradeToPq (computed : upgradeToPq config pre = .ok after)
    (horizon : Nat) :
    duePartialWithdrawals (⟨.pq, after⟩ : ForkedBeaconState preset) horizon =
      duePartialWithdrawals (⟨.hegota, pre⟩ : ForkedBeaconState preset) horizon := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp computed
  rfl

/-! ## Observables that the upgrade does not grow -/

/-- The upgrade to PQ does not grow the start slack. -/
theorem startSlack_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    startSlack (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      startSlack (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold startSlack
  dsimp only
  rw [sum_map_active, sum_map_active, getCurrentEpoch_upgradeToPq computed]
  refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList, effectiveAt_upgradeToPq computed,
    actualBalanceAt_upgradeToPq computed]
  exact ite_le_ite (migrated_active holds _) _

/-- The upgrade to PQ does not grow the scheduled exits of a window. -/
theorem scheduledExitStake_upgradeToPq_le (computed : upgradeToPq config pre = .ok after)
    (horizon : Nat) :
    scheduledExitStake (⟨.pq, after⟩ : ForkedBeaconState preset) horizon ≤
      scheduledExitStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) horizon := by
  have size := upgradeToPq_validators_size computed
  unfold scheduledExitStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine sum_map_le _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  have facts := migrated_facts holds
  simp only [Array.getElem_toList, facts.1]
  refine ite_le_ite (fun due => ?_) _
  rw [Bool.and_eq_true] at due ⊢
  obtain ⟨active, early⟩ := due
  exact ⟨migrated_active holds _ active, by simpa [(facts.2.2.2.2.2.2 active).1] using early⟩

/-- The upgrade to PQ does not grow the growth room of an exit cohort. -/
theorem exitCohortGrowth_upgradeToPq_le (computed : upgradeToPq config pre = .ok after)
    (high : Nat) :
    exitCohortGrowth (⟨.pq, after⟩ : ForkedBeaconState preset) high ≤
      exitCohortGrowth (⟨.hegota, pre⟩ : ForkedBeaconState preset) high := by
  have size := upgradeToPq_validators_size computed
  have horizon : horizonEnd (⟨.pq, after⟩ : ForkedBeaconState preset) high =
      horizonEnd (⟨.hegota, pre⟩ : ForkedBeaconState preset) high := by
    simp only [horizonEnd, driftHorizon_upgradeToPq computed]
    rw [show getCurrentEpoch (⟨.pq, after⟩ : ForkedBeaconState preset).state =
      getCurrentEpoch pre from getCurrentEpoch_upgradeToPq computed]
  unfold exitCohortGrowth
  rw [horizon]
  refine foldl_max_map_le _ _ (fun epoch => ?_) _ 0 0 (le_refl _)
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine sum_map_le _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  have facts := migrated_facts holds
  simp only [Array.getElem_toList, facts.1, facts.2.1, withdrawalMax_pq facts.2.2.2.1]
  refine ite_le_ite (fun cohort => ?_) _
  rw [Bool.and_eq_true, Bool.and_eq_true] at cohort ⊢
  obtain ⟨⟨active, fresh⟩, exits⟩ := cohort
  exact ⟨⟨migrated_active holds _ active, fresh⟩,
    by simpa [(facts.2.2.2.2.2.2 active).1] using exits⟩

/-- The upgrade to PQ does not grow the capped excess of the active validators. -/
theorem initialCappedExcess_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    initialCappedExcess (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      initialCappedExcess (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold initialCappedExcess
  dsimp only
  rw [sum_map_active, sum_map_active, getCurrentEpoch_upgradeToPq computed]
  refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList, effectiveAt_upgradeToPq computed,
    potential_upgradeToPq computed]
  exact ite_le_ite (migrated_active holds _) _

/-- The upgrade to PQ does not grow the slashable base. -/
theorem slashableBase_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    slashableBase (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      slashableBase (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold slashableBase
  simp only [effectiveAt_upgradeToPq computed, actualBalanceAt_upgradeToPq computed]
  rw [size, getCurrentEpoch_upgradeToPq computed]
  refine Finset.sum_le_sum fun i member => ?_
  have inside := Finset.mem_range.mp member
  have facts := migrated_facts (migrated_getElem computed i inside (size ▸ inside))
  rw [Array.getElem?_eq_getElem (size ▸ inside), Array.getElem?_eq_getElem inside]
  simp only [Option.map_some, Option.getD_some, facts.2.1]
  refine ite_le_ite (fun open_ => ?_) _
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at open_ ⊢
  exact ⟨open_.1, lt_of_lt_of_le open_.2 facts.2.2.2.2.2.1⟩

/-- The upgrade to PQ does not grow the funded stake. -/
theorem fundedStake_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    fundedStake (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      fundedStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold fundedStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  have facts := migrated_facts holds
  simp only [Array.getElem_toList, effectiveAt_upgradeToPq computed,
    actualBalanceAt_upgradeToPq computed]
  refine ite_le_ite (fun funded => ?_) _
  have late : Fork.pectra ≤ Fork.pq := by decide
  have early : Fork.pectra ≤ Fork.hegota := by decide
  simp only [late, early, dite_true, pendingConsolidations_upgradeToPq computed late early,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at funded ⊢
  rcases funded with (active | ⟨activation, exit⟩) | pending
  · exact Or.inl (Or.inl (migrated_active holds _ active))
  · rw [facts.2.2.1] at activation
    have later := facts.2.2.2.2.1
    rw [UInt64.le_iff_toNat_le] at later
    rw [UInt64.lt_iff_toNat_lt] at exit
    exact Or.inl (Or.inr ⟨activation, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩)
  · exact Or.inr pending

/-! ## Observables that the moved exits change -/

/-- Whether the upgrade to PQ moves the exit of a validator `v` at index `i` to the current epoch.

It does when the validator has no PQ data and its exit epoch is after the current epoch. -/
def upgradeMovesExit (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : Bool :=
  (validatorPqData pre)[i.toUInt64]?.isNone && decide (getCurrentEpoch pre < v.exitEpoch)

/-- The effective balance of the validators whose exit the upgrade to PQ moves.

Slashed validators and validators not yet active count too. -/
def upgradeMovedStake (pre : BeaconState preset .hegota) : Nat :=
  (pre.validators.data.toList.zipIdx.map fun (v, i) =>
    if upgradeMovesExit pre i v then v.effectiveBalance.toNat else 0).sum

/-- The effective balance of the moved validators that are not active at the previous epoch. -/
def upgradeMovedFreshStake (pre : BeaconState preset .hegota) : Nat :=
  (pre.validators.data.toList.zipIdx.map fun (v, i) =>
    if upgradeMovesExit pre i v && !isActiveValidator v (getPreviousEpoch pre) then
      v.effectiveBalance.toNat else 0).sum

/-- The effective balance of the moved validators that are active at the previous epoch. -/
def upgradeMovedPreviousStake (pre : BeaconState preset .hegota) : Nat :=
  (pre.validators.data.toList.zipIdx.map fun (v, i) =>
    if upgradeMovesExit pre i v && isActiveValidator v (getPreviousEpoch pre) then
      v.effectiveBalance.toNat else 0).sum

/-- The moved stake splits by the activity at the previous epoch. -/
theorem upgradeMovedPreviousStake_add_fresh (pre : BeaconState preset .hegota) :
    upgradeMovedPreviousStake pre + upgradeMovedFreshStake pre = upgradeMovedStake pre := by
  unfold upgradeMovedPreviousStake upgradeMovedFreshStake upgradeMovedStake
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨v, i⟩ := p
  cases moves : upgradeMovesExit pre i v <;>
    cases active : isActiveValidator v (getPreviousEpoch pre) <;> simp [moves, active]

/-- The number of validators whose exit the upgrade to PQ moves. -/
def upgradeMovedCount (pre : BeaconState preset .hegota) : Nat :=
  pre.validators.data.toList.zipIdx.countP fun (v, i) => upgradeMovesExit pre i v

/-- A migrated validator whose exit the upgrade does not move keeps its exit epoch. -/
private theorem migrated_exit {i : Nat} {v w : Validator}
    (holds : PqMigrated config pre i.toUInt64 v w) (stay : upgradeMovesExit pre i v = false) :
    w.exitEpoch = v.exitEpoch := by
  unfold PqMigrated at holds
  split at holds
  next => subst holds; rfl
  next found =>
    obtain ⟨-, rfl⟩ := holds
    simp only [upgradeMovesExit, found, Option.isNone_none, Bool.true_and,
      decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt] at stay
    exact UInt64.toNat_inj.mp (by simp [UInt64.toNat_min]; omega)

/-- A migrated validator whose exit the upgrade moves exits at the current epoch. -/
private theorem migrated_exit_of_moves {i : Nat} {v w : Validator}
    (holds : PqMigrated config pre i.toUInt64 v w)
    (moves : upgradeMovesExit pre i v = true) : w.exitEpoch = getCurrentEpoch pre := by
  simp only [upgradeMovesExit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    at moves
  obtain ⟨missing, late⟩ := moves
  unfold PqMigrated at holds
  simp only [missing] at holds
  obtain ⟨-, rfl⟩ := holds
  have := UInt64.lt_iff_toNat_lt.mp late
  exact UInt64.toNat_inj.mp (by simp [UInt64.toNat_min]; omega)

/-- The upgrade to PQ does not grow the number of active validators. -/
theorem activeCount_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    activeCount after ≤ activeCount pre := by
  have size := upgradeToPq_validators_size computed
  have count : ∀ {fork : Fork} (s : BeaconState preset fork), activeCount s =
      ((getActiveValidatorIndices s (getCurrentEpoch s)).map fun _ => 1).sum := fun s => by
    simp [activeCount]
  rw [count, count, sum_map_active, sum_map_active, getCurrentEpoch_upgradeToPq computed]
  refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList]
  exact ite_le_ite (migrated_active holds _) _

/-- The upgrade to PQ grows the previous-only stake by at most the moved stake. -/
theorem previousOnlyStake_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    previousOnlyStake (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      previousOnlyStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) + upgradeMovedStake pre := by
  have size := upgradeToPq_validators_size computed
  have previous : getPreviousEpoch after = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch_upgradeToPq computed]
  unfold previousOnlyStake upgradeMovedStake
  dsimp only
  rw [previous, getCurrentEpoch_upgradeToPq computed]
  refine sum_map_le_add _ _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList]
  generalize pre.validators.data[i] = v at holds ⊢
  generalize after.validators.data[i] = w at holds ⊢
  have facts := migrated_facts holds
  cases moves : upgradeMovesExit pre i v
  · -- An unmoved exit keeps the activity at every epoch.
    have same : ∀ e, isActiveValidator w e = isActiveValidator v e := fun e => by
      simp only [isActiveValidator, facts.2.2.1, migrated_exit holds moves]
    simp only [same, facts.1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, le_refl]
  · simp only [facts.1, ↓reduceIte]
    split <;> omega

/-- The upgrade to PQ grows the exits of two adjacent epochs by at most the moved stake. -/
theorem adjacentExitStake_upgradeToPq_le (computed : upgradeToPq config pre = .ok after)
    (horizon : Nat) :
    adjacentExitStake (⟨.pq, after⟩ : ForkedBeaconState preset) horizon ≤
      adjacentExitStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) horizon +
        upgradeMovedStake pre := by
  have size := upgradeToPq_validators_size computed
  unfold adjacentExitStake upgradeMovedStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine foldr_max_map_le_add _ _ _ (fun t => ?_) _
  refine sum_map_le_add _ _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  simp only [Array.getElem_toList]
  generalize pre.validators.data[i] = v at holds ⊢
  generalize after.validators.data[i] = w at holds ⊢
  have facts := migrated_facts holds
  cases moves : upgradeMovesExit pre i v
  · simp only [migrated_exit holds moves, facts.1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      le_refl]
  · simp only [facts.1, ↓reduceIte]
    split <;> omega

/-- The upgrade to PQ grows the slashed stake not yet withdrawable by at most the moved stake. -/
theorem slashedUnwithdrawnStake_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    slashedUnwithdrawnStake (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      slashedUnwithdrawnStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        upgradeMovedStake pre := by
  have size := upgradeToPq_validators_size computed
  unfold slashedUnwithdrawnStake upgradeMovedStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine sum_map_le_add _ _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have inside : i < pre.validators.data.size := by simpa using h₂
  have inside' : i < after.validators.data.size := by simpa using h₁
  have holds := migrated_getElem computed i inside inside'
  have facts := migrated_facts holds
  simp only [Array.getElem_toList]
  cases moves : upgradeMovesExit pre i pre.validators.data[i]
  · -- An unmoved exit keeps the activity, and the withdrawable epoch does not move later.
    have same : ∀ e, isActiveValidator after.validators.data[i] e =
        isActiveValidator pre.validators.data[i] e := fun e => by
      simp only [isActiveValidator, facts.2.2.1, migrated_exit holds moves]
    simp only [same, facts.1, facts.2.1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ite_le_ite (fun due => ?_) _
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at due ⊢
    exact ⟨due.1, lt_of_lt_of_le due.2 facts.2.2.2.2.2.1⟩
  · simp only [facts.1, ↓reduceIte]
    split <;> omega

/-- The upgrade to PQ grows the count of exited, slashable validators by at most the moved count. -/
theorem exitedSlashableCount_upgradeToPq_le (computed : upgradeToPq config pre = .ok after) :
    exitedSlashableCount (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      exitedSlashableCount (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        upgradeMovedCount pre := by
  have size := upgradeToPq_validators_size computed
  unfold exitedSlashableCount upgradeMovedCount
  dsimp only
  rw [countP_eq_sum, countP_eq_sum, countP_eq_sum, getCurrentEpoch_upgradeToPq computed]
  refine sum_map_le_add _ _ _ _ _ (by simp [size]) fun i h₁ h₂ => ?_
  have inside : i < pre.validators.data.size := by simpa using h₂
  have inside' : i < after.validators.data.size := by simpa using h₁
  have holds := migrated_getElem computed i inside inside'
  have facts := migrated_facts holds
  simp only [Array.getElem_toList]
  by_cases moves : upgradeMovesExit pre i pre.validators.data[i] = true
  · simp only [moves, ↓reduceIte]
    split <;> omega
  · -- An unmoved exit stays, and the withdrawable epoch does not move later.
    simp only [migrated_exit holds (Bool.eq_false_iff.mpr moves), facts.2.1, moves]
    refine ite_le_ite (fun due => ?_) _
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at due ⊢
    exact ⟨due.1, lt_of_lt_of_le due.2 facts.2.2.2.2.2.1⟩

/-- After the upgrade to PQ, the due consolidation credits are at most all credits before it.

A window of `2 ^ 64` epochs holds every withdrawable epoch, so it counts every credit. -/
theorem dueConsolidationCredits_upgradeToPq_le (computed : upgradeToPq config pre = .ok after)
    (horizon : Nat) :
    dueConsolidationCredits (⟨.pq, after⟩ : ForkedBeaconState preset) horizon ≤
      dueConsolidationCredits (⟨.hegota, pre⟩ : ForkedBeaconState preset) (2 ^ 64) := by
  have size := upgradeToPq_validators_size computed
  have late : Fork.pectra ≤ Fork.pq := by decide
  have early : Fork.pectra ≤ Fork.hegota := by decide
  unfold dueConsolidationCredits
  dsimp only
  simp only [late, early, dite_true, pendingConsolidations_upgradeToPq computed late early,
    actualBalanceAt_upgradeToPq computed]
  refine sum_map_le _ _ _ _ rfl fun i h₁ h₂ => ?_
  generalize (pre.pendingConsolidations early).data.toList[i] = c
  by_cases inside : c.sourceIndex.toNat < pre.validators.data.size
  · rw [Array.getElem?_eq_getElem (size ▸ inside), Array.getElem?_eq_getElem inside]
    have facts := migrated_facts (migrated_getElem computed _ inside (size ▸ inside))
    dsimp only
    -- Every withdrawable epoch fits 64 bits, so the window of `2 ^ 64` epochs holds it.
    have fits := UInt64.toNat_lt_size pre.validators.data[c.sourceIndex.toNat].withdrawableEpoch
    have due : pre.validators.data[c.sourceIndex.toNat].withdrawableEpoch.toNat ≤
        (getCurrentEpoch pre).toNat + 2 ^ 64 + 1 := by
      simp only [UInt64.size] at fits
      omega
    simp only [getCurrentEpoch_upgradeToPq computed, due, ↓reduceIte, facts.1]
    split <;> simp
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

end EthLib.Consensus.DirectSafety
