module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Churn
import Batteries.Data.UInt
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: the balance churn

The churn queue places an amount no earlier than its first open epoch.

It spends exactly that amount.

Its outcome is a success, a division by zero or an overflow, each under a stated condition.

A successful exit or consolidation has a named run, which gives its result.

Other theorems give the churn limits of Electra and Gloas, and the churn that pending deposits take.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The rest of an amount above the churn available, less one, read as a natural number. -/
private theorem toNat_sub_sub_one {amount available : UInt64}
    (over : available.toNat < amount.toNat) :
    (amount - available - 1).toNat = amount.toNat - available.toNat - 1 := by
  have difference : (amount - available).toNat = amount.toNat - available.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt over))
  have one : (1 : UInt64) ≤ amount - available := by
    rw [UInt64.le_iff_toNat_le, difference]
    show 1 ≤ _
    omega
  rw [UInt64.toNat_sub_of_le _ _ one, difference]
  rfl

/-- The closed-form epoch count covers the amount, and every smaller count falls short. -/
private theorem placeInChurnQueue_cover {x a C K : Nat}
    (count : K = if x ≤ a then 0 else (x - a - 1) / C + 1) (nonzero : C ≠ 0 ∨ x ≤ a) :
    x ≤ a + K * C ∧ (0 < K → a + K * C < x + C) ∧ (∀ j, j < K → a + j * C < x) := by
  by_cases fits : x ≤ a
  · simp only [fits, ↓reduceIte] at count
    subst count
    exact ⟨by omega, fun positive => by omega, fun _ earlier => by omega⟩
  · simp only [fits, ↓reduceIte] at count
    have positive : 0 < C := by
      rcases nonzero with h | h
      · omega
      · exact absurd h fits
    have below := Nat.div_mul_le_self (x - a - 1) C
    have above := Nat.lt_div_mul_add (a := x - a - 1) positive
    subst count
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, fun _ => by omega, fun j hj => ?_⟩
    have : j ≤ (x - a - 1) / C := by omega
    have := Nat.mul_le_mul_right C this
    omega

/-- The queue places an amount no earlier than its earliest open epoch and the first epoch.

The churn left plus the amount equals the churn available at the first open epoch.

Each epoch that the queue adds contributes one more full churn to that sum.

If the queue adds epochs, it takes the fewest, so less than one full churn is left in the last. -/
theorem placeInChurnQueue_spend
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount epoch left :
    UInt64}
    (computed :
      placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount = .ok
        (epoch, left)) :
    max earliestEpoch firstEpoch ≤ epoch ∧
      left.toNat + amount.toNat =
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft).toNat +
          (epoch.toNat - (max earliestEpoch firstEpoch).toNat) * perEpochChurn.toNat ∧
      (epoch = max earliestEpoch firstEpoch ∨ left.toNat < perEpochChurn.toNat) := by
  unfold placeInChurnQueue at computed
  dsimp only at computed
  generalize max earliestEpoch firstEpoch = first at computed ⊢
  generalize (if earliestEpoch < first then perEpochChurn else churnLeft) = available at computed ⊢
  split at computed
  · rename_i fits
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    have fits := UInt64.le_iff_toNat_le.mp fits
    refine ⟨UInt64.le_refl _, ?_, .inl rfl⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)]
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    omega
  · rename_i over
    have over : available.toNat < amount.toNat := by
      rw [UInt64.le_iff_toNat_le] at over
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨quotient, divided, later, added, product, multiplied, total, summed, rfl, rfl⟩ :=
      computed
    obtain ⟨nonzero, quotientValue⟩ := divChecked_ok_iff.mp divided
    have positive : 0 < perEpochChurn.toNat := by
      rcases Nat.eq_zero_or_pos perEpochChurn.toNat with zero | positive
      · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) nonzero
      · exact positive
    -- The rest of the amount, less one, on natural numbers.
    have rest := toNat_sub_sub_one over
    rw [rest] at quotientValue
    have quotientSmall : quotient.toNat < amount.toNat := by
      rw [quotientValue]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have additional : (quotient + 1).toNat = quotient.toNat + 1 := by
      have := amount.toNat_lt
      exact toNat_add_of_lt (by simp; omega)
    obtain ⟨_, laterValue⟩ := addChecked_ok_iff.mp added
    obtain ⟨_, productValue⟩ := mulChecked_ok_iff.mp multiplied
    obtain ⟨_, totalValue⟩ := addChecked_ok_iff.mp summed
    rw [additional] at laterValue productValue
    -- The added epochs cover the rest of the amount, with less than one churn to spare.
    have cover : amount.toNat - available.toNat ≤ (quotient.toNat + 1) * perEpochChurn.toNat ∧
        (quotient.toNat + 1) * perEpochChurn.toNat <
          amount.toNat - available.toNat + perEpochChurn.toNat := by
      have count : quotient.toNat + 1 = if amount.toNat ≤ available.toNat then 0
          else (amount.toNat - available.toNat - 1) / perEpochChurn.toNat + 1 := by
        simp only [Nat.not_le.mpr over, ↓reduceIte, quotientValue]
      obtain ⟨enough, spare, -⟩ := placeInChurnQueue_cover count (.inl (by omega))
      have spare := spare (Nat.succ_pos _)
      omega
    have enough : amount ≤ total := by
      rw [UInt64.le_iff_toNat_le, totalValue, productValue]
      omega
    rw [UInt64.toNat_sub_of_le _ _ enough, totalValue, productValue, laterValue]
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_, .inr ?_⟩
    · rw [Nat.add_sub_cancel_left]
      omega
    · omega

/-- An amount that fits the churn available takes the first open epoch, and leaves the rest. -/
theorem placeInChurnQueue_of_le {earliestEpoch firstEpoch perEpochChurn churnLeft amount : UInt64}
    (fits :
      amount ≤ if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) :
    placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount =
      .ok (max earliestEpoch firstEpoch,
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) -
          amount) := by
  simp only [placeInChurnQueue, fits, ↓reduceIte, pure, Except.pure]

/-- The exact outcomes for a queue with a named opening epoch and available churn. -/
private theorem placeInChurnQueue_exact_aux {earliest first C left x e0 a : UInt64} {K : Nat}
    (he : max earliest first = e0)
    (ha : (if earliest < max earliest first then C else left) = a)
    (hk : K = if x.toNat ≤ a.toNat then 0 else (x.toNat - a.toNat - 1) / C.toNat + 1) :
    (C = 0 → a.toNat < x.toNat →
        placeInChurnQueue earliest first C left x = .error .divisionByZero) ∧
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) →
      (2 ^ 64 ≤ e0.toNat + K ∨ 2 ^ 64 ≤ a.toNat + K * C.toNat) →
        placeInChurnQueue earliest first C left x = .error .overflow) ∧
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) → e0.toNat + K < 2 ^ 64 → a.toNat + K * C.toNat < 2 ^ 64 →
      ∃ epoch rest : UInt64, placeInChurnQueue earliest first C left x = .ok (epoch, rest) ∧
        epoch.toNat = e0.toNat + K ∧ rest.toNat + x.toNat = a.toNat + K * C.toNat ∧
        (0 < K → rest.toNat < C.toNat) ∧ (∀ j, j < K → a.toNat + j * C.toNat < x.toNat)) := by
  unfold placeInChurnQueue
  dsimp only
  rw [ha, he]
  have e0lt := e0.toNat_lt
  have alt := a.toNat_lt
  by_cases fits : x ≤ a
  · have fits' := UInt64.le_iff_toNat_le.mp fits
    have k0 : K = 0 := by simp only [hk, fits', ↓reduceIte]
    subst k0
    refine ⟨fun _ lt => by omega, fun _ over => by omega, fun _ _ _ => ?_⟩
    simp only [fits, ↓reduceIte]
    refine ⟨e0, a - x, rfl, by omega, ?_, fun added => by omega, fun _ earlier => by omega⟩
    rw [UInt64.toNat_sub_of_le _ _ fits]
    omega
  · have fits' : ¬ x.toNat ≤ a.toNat := fun h => fits (UInt64.le_iff_toNat_le.mpr h)
    have kv : K = (x.toNat - a.toNat - 1) / C.toNat + 1 := by
      simp only [hk, fits', ↓reduceIte]
    by_cases hC : C = 0
    · subst hC
      refine ⟨fun _ _ => ?_, fun h _ => ?_, fun h _ _ => ?_⟩
      · simp only [fits, ↓reduceIte]; rfl
      · exfalso
        rcases h with h | h
        · exact h rfl
        · exact fits' h
      · exfalso
        rcases h with h | h
        · exact h rfl
        · exact fits' h
    · have rest := toNat_sub_sub_one (Nat.lt_of_not_le fits')
      have hd : divChecked (x - a - 1) C = .ok ((x - a - 1) / C) := by
        simp only [divChecked, hC, ↓reduceIte]
      have qv : ((x - a - 1) / C).toNat = (x.toNat - a.toNat - 1) / C.toNat := by
        rw [UInt64.toNat_div, rest]
      have qlt : ((x - a - 1) / C).toNat < x.toNat := by
        rw [qv]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have xlt := x.toNat_lt
      have nv : ((x - a - 1) / C + 1).toNat = K := by
        have noWrap : ((x - a - 1) / C).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
          rw [UInt64.toNat_one]
          omega
        rw [toNat_add_of_lt noWrap, UInt64.toNat_one, qv, kv]
      have nonzero : C.toNat ≠ 0 := fun zero =>
        hC (UInt64.toNat_inj.mp (zero.trans UInt64.toNat_zero.symm))
      obtain ⟨cover, leftover, least⟩ := placeInChurnQueue_cover hk (Or.inl nonzero)
      simp only [fits, ↓reduceIte, hd, bind, Except.bind]
      generalize (x - a - 1) / C + 1 = n at nv ⊢
      subst nv
      refine ⟨fun h _ => absurd h hC, fun _ over => ?_, fun _ h1 h2 => ?_⟩
      · by_cases h1 : e0.toNat + n.toNat < 2 ^ 64
        · by_cases h3 : n.toNat * C.toNat < 2 ^ 64
          · have h2 : ¬ (a.toNat + (n * C).toNat < 2 ^ 64) := by
              rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h3]
              omega
            rw [addChecked_of_lt h1]
            dsimp only [bind, Except.bind]
            rw [mulChecked_of_lt h3]
            dsimp only [bind, Except.bind]
            unfold addChecked
            simp only [h2, ↓reduceIte]
          · have e2 : mulChecked n C = .error .overflow := by
              simp only [mulChecked, h3, ↓reduceIte]
            rw [addChecked_of_lt h1]
            dsimp only [bind, Except.bind]
            rw [e2]
        · have e1 : addChecked e0 n = .error .overflow := by
            simp only [addChecked, h1, ↓reduceIte]
          rw [e1]
      · have h3 : n.toNat * C.toNat < 2 ^ 64 := by omega
        have e3 : (n * C).toNat = n.toNat * C.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h3]
        have h2' : a.toNat + (n * C).toNat < 2 ^ 64 := by rw [e3]; omega
        rw [addChecked_of_lt h1]
        dsimp only [bind, Except.bind]
        rw [mulChecked_of_lt h3]
        dsimp only [bind, Except.bind]
        rw [addChecked_of_lt h2']
        dsimp only [bind, Except.bind, pure, Except.pure]
        have fits2 : x ≤ a + n * C := by
          rw [UInt64.le_iff_toNat_le, toNat_add_of_lt h2', e3]
          omega
        refine ⟨e0 + n, a + n * C - x, rfl, toNat_add_of_lt h1, ?_, ?_, least⟩
        · rw [UInt64.toNat_sub_of_le _ _ fits2, toNat_add_of_lt h2', e3]
          omega
        · rw [UInt64.toNat_sub_of_le _ _ fits2, toNat_add_of_lt h2', e3]
          intro added
          have := leftover added
          omega

/-- With no churn, an amount above the churn available fails with division by zero. -/
theorem placeInChurnQueue_eq_divisionByZero {earliest first churn left amount : UInt64} :
    let available := if earliest < max earliest first then churn else left
    churn = 0 → available.toNat < amount.toNat →
      placeInChurnQueue earliest first churn left amount = .error .divisionByZero :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).1

/-- The queue fails with overflow if the new epoch or the churn up to it reaches `2^64`.

The new epoch adds the fewest epochs that hold the amount, each with one full churn.

The churn must be nonzero, or the amount must fit the churn available. -/
theorem placeInChurnQueue_eq_overflow {earliest first churn left amount : UInt64} :
    let epoch := max earliest first
    let available := if earliest < epoch then churn else left
    let added := if amount.toNat ≤ available.toNat then 0
      else (amount.toNat - available.toNat - 1) / churn.toNat + 1
    (churn ≠ 0 ∨ amount.toNat ≤ available.toNat) →
      (2 ^ 64 ≤ epoch.toNat + added ∨ 2 ^ 64 ≤ available.toNat + added * churn.toNat) →
      placeInChurnQueue earliest first churn left amount = .error .overflow :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).2.1

/-- Without either error, the queue adds the fewest epochs that hold the amount, with its churn.

The churn left plus the amount is the churn up to the new epoch.

Less than one full churn is left in the last added epoch. -/
theorem placeInChurnQueue_eq_ok {earliest first churn left amount : UInt64} :
    let epoch := max earliest first
    let available := if earliest < epoch then churn else left
    let added := if amount.toNat ≤ available.toNat then 0
      else (amount.toNat - available.toNat - 1) / churn.toNat + 1
    let capacity := available.toNat + added * churn.toNat
    (churn ≠ 0 ∨ amount.toNat ≤ available.toNat) →
      epoch.toNat + added < 2 ^ 64 → capacity < 2 ^ 64 →
      ∃ out rest : UInt64, placeInChurnQueue earliest first churn left amount = .ok (out, rest) ∧
        out.toNat = epoch.toNat + added ∧ rest.toNat + amount.toNat = capacity ∧
        (0 < added → rest.toNat < churn.toNat) ∧
        ∀ j, j < added → available.toNat + j * churn.toNat < amount.toNat :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).2.2

/-- The queue reads its state only through the first open epoch and the churn available there.

So it places an amount as it would from that epoch, with that churn left. -/
theorem placeInChurnQueue_normalize
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount : UInt64} :
    placeInChurnQueue earliestEpoch firstEpoch perEpochChurn churnLeft amount =
      placeInChurnQueue (max earliestEpoch firstEpoch) firstEpoch perEpochChurn
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft)
        amount := by
  have same : max (max earliestEpoch firstEpoch) firstEpoch = max earliestEpoch firstEpoch := by
    by_cases order : earliestEpoch ≤ firstEpoch
    · simp only [UInt64.max_def, order, ↓reduceIte, UInt64.le_refl]
    · simp only [UInt64.max_def, order, ↓reduceIte]
  simp only [placeInChurnQueue, same, UInt64.lt_irrefl, ↓reduceIte]

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The queue never moves back, and it spends exactly the amounts, one full churn per added epoch. -/
private theorem placeInChurnQueue_foldlM {firstEpoch perEpochChurn : UInt64} :
    ∀ {amounts : List UInt64} {earliestEpoch churnLeft epoch left : UInt64},
      firstEpoch ≤ earliestEpoch →
      amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
          placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
        (earliestEpoch, churnLeft) = .ok (epoch, left) →
      earliestEpoch ≤ epoch ∧
        left.toNat + (amounts.map UInt64.toNat).sum =
          churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat
  | [], earliestEpoch, churnLeft, epoch, left, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    simp
  | amount :: rest, earliestEpoch, churnLeft, epoch, left, first, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, middleLeft⟩, step, folded⟩ := computed
    have open_ : max earliestEpoch firstEpoch = earliestEpoch := by
      rw [UInt64.max_def]
      split
      · exact UInt64.le_antisymm first ‹_›
      · rfl
    obtain ⟨placed, spent, -⟩ := placeInChurnQueue_spend step
    rw [open_] at placed spent
    simp only [UInt64.lt_irrefl, ↓reduceIte] at spent
    obtain ⟨later, total⟩ := placeInChurnQueue_foldlM (UInt64.le_trans first placed) folded
    refine ⟨UInt64.le_trans placed later, ?_⟩
    have placed := UInt64.le_iff_toNat_le.mp placed
    have later := UInt64.le_iff_toNat_le.mp later
    have epochs : (middle.toNat - earliestEpoch.toNat) * perEpochChurn.toNat +
        (epoch.toNat - middle.toNat) * perEpochChurn.toNat =
          (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat := by
      rw [← Nat.add_mul]
      congr 1
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The last amount takes an epoch no earlier than the open epoch at the start. -/
theorem placeInChurnQueue_foldlM_epoch
    {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64} (first : firstEpoch ≤ earliestEpoch)
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    earliestEpoch ≤ epoch :=
  (placeInChurnQueue_foldlM first computed).1

/-- Amounts queued in turn, from an open epoch no earlier than the first epoch allowed.

The churn left at the end plus the amounts equals the churn left at the start.

Each epoch that the queue moves past adds one full churn to that sum. -/
theorem placeInChurnQueue_foldlM_spend
    {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64} (first : firstEpoch ≤ earliestEpoch)
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    left.toNat + (amounts.map UInt64.toNat).sum =
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat :=
  (placeInChurnQueue_foldlM first computed).2

/-- Calls at varying rates spend at most the starting capacity plus a cap per epoch advanced.

The queue epoch never moves back.

A call whose first epoch is later resets the queue and drops the unspent capacity. -/
theorem placeInChurnQueue_window_le (cap : Nat) :
    ∀ (calls : List (UInt64 × UInt64 × UInt64)) (earliest available epoch left : UInt64),
      (∀ call ∈ calls, call.2.1.toNat ≤ cap) →
      calls.foldlM (fun (queue : UInt64 × UInt64) call =>
        placeInChurnQueue queue.1 call.1 call.2.1 queue.2 call.2.2) (earliest, available) =
          .ok (epoch, left) →
      earliest.toNat ≤ epoch.toNat ∧
        left.toNat + (calls.map fun c => c.2.2.toNat).sum ≤
          available.toNat + (epoch.toNat - earliest.toNat) * cap := by
  intro calls
  induction calls with
  | nil =>
    intro earliest available epoch left _ computed
    cases Except.ok.inj computed
    simp
  | cons call rest ih =>
    intro earliest available epoch left rates computed
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, remaining⟩, queued, restOk⟩ := computed
    obtain ⟨placed, spent, _⟩ := placeInChurnQueue_spend queued
    have rate := rates call (by simp)
    have later := UInt64.le_iff_toNat_le.mp placed
    rw [UInt64.toNat_max] at later
    have firstLe : earliest.toNat ≤ middle.toNat := Nat.le_trans (Nat.le_max_left _ _) later
    obtain ⟨lastLe, tailBound⟩ := ih middle remaining epoch left
      (fun c hc => rates c (List.mem_cons_of_mem _ hc)) restOk
    have oneBound : remaining.toNat + call.2.2.toNat ≤
        available.toNat + (middle.toNat - earliest.toNat) * cap := by
      split at spent
      · rename_i reset
        have reset := UInt64.lt_iff_toNat_lt.mp reset
        rw [UInt64.toNat_max] at reset
        have distance : middle.toNat - max earliest.toNat call.1.toNat + 1 ≤
            middle.toNat - earliest.toNat := by omega
        rw [UInt64.toNat_max] at spent
        have product := Nat.mul_le_mul distance rate
        rw [Nat.add_mul, Nat.one_mul] at product
        omega
      · rw [UInt64.toNat_max] at spent
        have distance : middle.toNat - max earliest.toNat call.1.toNat ≤
            middle.toNat - earliest.toNat := by omega
        have product := Nat.mul_le_mul distance rate
        omega
    refine ⟨Nat.le_trans firstLe lastLe, ?_⟩
    have distance : epoch.toNat - earliest.toNat =
        (epoch.toNat - middle.toNat) + (middle.toNat - earliest.toNat) := by omega
    simp only [List.map_cons, List.sum_cons]
    rw [distance, Nat.add_mul]
    omega

/-- Amounts queued in turn take at most the churn left at the start of the queue.

Each epoch that the queue moves past allows one more full churn.

The epochs never move back, so the amounts placed up to an epoch are the first ones queued.

So the balance placed up to an epoch is at most the churn left, plus a full churn per later epoch.
-/
theorem placeInChurnQueue_foldlM_le {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64}
    (computed : amounts.foldlM (fun (queue : UInt64 × UInt64) amount =>
        placeInChurnQueue queue.1 firstEpoch perEpochChurn queue.2 amount)
      (earliestEpoch, churnLeft) = .ok (epoch, left)) :
    (amounts.map UInt64.toNat).sum ≤
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat := by
  have calls := placeInChurnQueue_window_le perEpochChurn.toNat
    (amounts.map fun amount => (firstEpoch, perEpochChurn, amount)) earliestEpoch churnLeft
    epoch left (by simp) (by rw [List.foldlM_map]; exact computed)
  simp only [List.map_map, Function.comp_def] at calls
  have same : (amounts.map fun amount => amount.toNat) = amounts.map UInt64.toNat := rfl
  have spent := calls.2
  rw [same] at spent
  omega

private theorem churnQueue_cover {x a C K : Nat}
    (hK : K = if x ≤ a then 0 else (x - a - 1) / C + 1) (hC : C ≠ 0 ∨ x ≤ a) :
    x ≤ a + K * C ∧ (0 < K → a + K * C < x + C) ∧ (∀ j, j < K → a + j * C < x) := by
  by_cases fits : x ≤ a
  · simp only [fits, ↓reduceIte] at hK
    subst hK
    exact ⟨(by omega), (fun h => by omega), fun j h => by omega⟩
  · simp only [fits, ↓reduceIte] at hK
    have positive : 0 < C := by
      rcases hC with h | h
      · omega
      · exact (fits h).elim
    have below := Nat.div_mul_le_self (x - a - 1) C
    have above := Nat.lt_div_mul_add (a := x - a - 1) positive
    subst hK
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨(by omega), (fun _ => by omega), fun j hj => ?_⟩
    have : j ≤ (x - a - 1) / C := by omega
    have := Nat.mul_le_mul_right C this
    omega

/-- The added epochs give the queue result when the checked arithmetic succeeds.

The queue fails on division by zero or on overflow of the epoch or total churn. -/
theorem churnQueue_exact {earliest first C left x e0 a : UInt64} {K : Nat}
    (he : max earliest first = e0)
    (ha : (if earliest < max earliest first then C else left) = a)
    (hk : K = if x.toNat ≤ a.toNat then 0 else (x.toNat - a.toNat - 1) / C.toNat + 1) :
    (C = 0 → a.toNat < x.toNat →
        churnQueue earliest first C left x = .error .divisionByZero) ∧
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) →
      (2 ^ 64 ≤ e0.toNat + K ∨ 2 ^ 64 ≤ a.toNat + K * C.toNat) →
        churnQueue earliest first C left x = .error .overflow) ∧
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) → e0.toNat + K < 2 ^ 64 →
      a.toNat + K * C.toNat < 2 ^ 64 →
      ∃ epoch rest : UInt64, churnQueue earliest first C left x = .ok (epoch, rest) ∧
        epoch.toNat = e0.toNat + K ∧ rest.toNat = a.toNat + K * C.toNat - x.toNat) := by
  unfold churnQueue
  dsimp only
  rw [ha, he]
  have e0lt := e0.toNat_lt
  have alt := a.toNat_lt
  by_cases fits : x ≤ a
  · have fits' := UInt64.le_iff_toNat_le.mp fits
    have k0 : K = 0 := by simp only [hk, fits', ↓reduceIte]
    subst k0
    refine ⟨(fun _ lt => by omega), (fun _ over => by omega), fun _ _ _ => ?_⟩
    simp only [fits, ↓reduceIte]
    refine ⟨e0, a - x, rfl, (by omega), ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ fits]
    omega
  · have fits' : ¬ x.toNat ≤ a.toNat := fun h => fits (UInt64.le_iff_toNat_le.mpr h)
    have kv : K = (x.toNat - a.toNat - 1) / C.toNat + 1 := by simp only [hk, fits', ↓reduceIte]
    by_cases hC : C = 0
    · subst hC
      refine ⟨fun _ _ => ?_, fun h _ => ?_, fun h _ _ => ?_⟩
      · simp only [fits, divChecked, eq_self, ↓reduceIte, bind, Except.bind]
      · exact (h.elim (fun nonzero => nonzero rfl) fits').elim
      · exact (h.elim (fun nonzero => nonzero rfl) fits').elim
    · have rest : (x - a - 1).toNat = x.toNat - a.toNat - 1 := by
        have difference : (x - a).toNat = x.toNat - a.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have one : (1 : UInt64) ≤ x - a := by
          rw [UInt64.le_iff_toNat_le, difference]
          show 1 ≤ _
          omega
        rw [UInt64.toNat_sub_of_le _ _ one, difference]
        rfl
      have hd : divChecked (x - a - 1) C = .ok ((x - a - 1) / C) := by
        simp only [divChecked, hC, ↓reduceIte]
      have qv : ((x - a - 1) / C).toNat = (x.toNat - a.toNat - 1) / C.toNat := by
        rw [UInt64.toNat_div, rest]
      have qlt : ((x - a - 1) / C).toNat < x.toNat := by
        rw [qv]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have xlt := x.toNat_lt
      have room : ((x - a - 1) / C).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        change ((x - a - 1) / C).toNat + 1 < 2 ^ 64
        omega
      have nv : ((x - a - 1) / C + 1).toNat = K := by
        rw [toNat_add_of_lt room, qv, kv]; rfl
      have cover := churnQueue_cover (x := x.toNat) (a := a.toNat) (C := C.toNat) (K := K) hk
        (Or.inl (fun h => hC (UInt64.toNat_inj.mp (by simp only [h, UInt64.toNat_zero]))))
      simp only [fits, ↓reduceIte, hd]
      dsimp only [bind, Except.bind]
      generalize (x - a - 1) / C + 1 = n at nv ⊢
      subst nv
      refine ⟨fun h _ => (hC h).elim, fun _ over => ?_, fun _ h1 h2 => ?_⟩
      · by_cases h1 : e0.toNat + n.toNat < 2 ^ 64
        · by_cases h3 : n.toNat * C.toNat < 2 ^ 64
          · have h2 : ¬ (a.toNat + (n * C).toNat < 2 ^ 64) := by
              rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h3]
              omega
            rw [addChecked_of_lt h1]
            dsimp only [bind, Except.bind]
            rw [mulChecked_of_lt h3]
            dsimp only [bind, Except.bind]
            have totalOverflow : addChecked a (n * C) = .error .overflow := by
              unfold addChecked
              split
              · omega
              · rfl
            rw [totalOverflow]
          · have e2 : mulChecked n C = .error .overflow := by
              unfold mulChecked
              split
              · omega
              · rfl
            rw [addChecked_of_lt h1]
            dsimp only [bind, Except.bind]
            rw [e2]
        · have e1 : addChecked e0 n = .error .overflow := by
            unfold addChecked
            split
            · omega
            · rfl
          rw [e1]
      · have h3 : n.toNat * C.toNat < 2 ^ 64 := by omega
        have e3 : (n * C).toNat = n.toNat * C.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h3]
        have h2' : a.toNat + (n * C).toNat < 2 ^ 64 := by
          rw [e3]
          omega
        rw [addChecked_of_lt h1]
        dsimp only [bind, Except.bind]
        rw [mulChecked_of_lt h3]
        dsimp only [bind, Except.bind]
        rw [addChecked_of_lt h2']
        dsimp only [bind, Except.bind, pure, Except.pure]
        have fits2 : x ≤ a + n * C := by
          rw [UInt64.le_iff_toNat_le, toNat_add_of_lt h2', e3]
          omega
        refine ⟨e0 + n, a + n * C - x, rfl, toNat_add_of_lt h1, ?_⟩
        rw [UInt64.toNat_sub_of_le _ _ fits2, toNat_add_of_lt h2', e3]

private theorem churnQueue_step_eq {E A S b KS KSb k2 C qe ql ep rest : Nat} (hqe : qe = E + KS)
    (hql : ql = A + KS * C - S) (cov : S ≤ A + KS * C) (hadd : KSb = KS + k2) (hep : ep = qe + k2)
    (hrest : rest = ql + k2 * C - b) (d1 : b ≤ ql + k2 * C) :
    ep = E + KSb ∧ rest = A + KSb * C - (S + b) ∧ S + b ≤ A + KSb * C := by
  subst hadd
  rw [Nat.add_mul]
  omega

private theorem churnQueue_step_bounds {E A S KS KSb KM k2 C qe ql : Nat} (hqe : qe = E + KS)
    (hql : ql = A + KS * C - S) (cov : S ≤ A + KS * C) (hadd : KSb = KS + k2) (mono : KSb ≤ KM)
    (mul : KSb * C ≤ KM * C) (hM2 : E + KM < 2 ^ 64) (hM3 : A + KM * C < 2 ^ 64) :
    qe + k2 < 2 ^ 64 ∧ ql + k2 * C < 2 ^ 64 := by
  subst hadd
  rw [Nat.add_mul] at mul
  omega

private theorem churnQueue_count_unique {x a C k k' : Nat}
    (hk : x ≤ a + k * C) (mk : ∀ j, j < k → a + j * C < x)
    (hk' : x ≤ a + k' * C) (mk' : ∀ j, j < k' → a + j * C < x) : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mk' k h
    omega
  · exact h
  · have := mk k' h
    omega

private theorem churnQueue_count_mono {A C : Nat} {K : Nat → Nat}
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C + 1) {x y : Nat} (le : x ≤ y) :
    K x ≤ K y := by
  rw [hK x, hK y]
  by_cases hx : x ≤ A
  · simp only [hx, ↓reduceIte]
    omega
  · have hy : ¬ y ≤ A := by omega
    simp only [hx, hy, ↓reduceIte]
    have := Nat.div_le_div_right (c := C) (show x - A - 1 ≤ y - A - 1 by omega)
    omega

private theorem churnQueue_count_add {A C S b : Nat} {K : Nat → Nat}
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C + 1)
    (cov : S ≤ A + K S * C) (hb : C ≠ 0 ∨ b ≤ A + K S * C - S) :
    K (S + b) =
      K S + (if b ≤ A + K S * C - S then 0 else (b - (A + K S * C - S) - 1) / C + 1) := by
  generalize hL : A + K S * C - S = L at hb ⊢
  generalize hk2 : (if b ≤ L then 0 else (b - L - 1) / C + 1) = k2
  by_cases hC : C = 0
  · subst hC
    have hS : S ≤ A := by simpa using cov
    have hS0 : K S = 0 := by simp only [hK S, hS, ↓reduceIte]
    have hb' : b ≤ L := by
      rcases hb with h | h
      · exact (h rfl).elim
      · exact h
    have hk20 : k2 = 0 := by simp only [← hk2, hb', ↓reduceIte]
    have hSb : S + b ≤ A := by
      rw [hS0] at hL
      omega
    simp only [hK (S + b), hSb, ↓reduceIte, hS0, hk20, Nat.add_zero]
  · obtain ⟨c1, -, c3⟩ := churnQueue_cover (hK S) (Or.inl hC)
    obtain ⟨d1, -, d3⟩ := churnQueue_cover hk2.symm (Or.inl hC)
    obtain ⟨e1, -, e3⟩ := churnQueue_cover (hK (S + b)) (Or.inl hC)
    apply churnQueue_count_unique e1 e3
    · rw [Nat.add_mul]
      omega
    · intro j hj
      -- A smaller count fails either the first amount or the amount added after it.
      by_cases hj1 : j < K S
      · have := c3 j hj1
        omega
      · have hi := d3 (j - K S) (by omega)
        have split : j * C = K S * C + (j - K S) * C := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega

private theorem churnQueue_prefix_step {first C qe ql b e' l' : UInt64}
    {E A S : Nat} {K : Nat → Nat}
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (hqe : qe.toNat = E + K S) (hql : ql.toNat = A + K S * C.toNat - S)
    (cov : S ≤ A + K S * C.toNat) (hfirst : first.toNat ≤ qe.toNat)
    (computed : churnQueue qe first C ql b = .ok (e', l')) :
    e'.toNat = E + K (S + b.toNat) ∧ l'.toNat = A + K (S + b.toNat) * C.toNat - (S + b.toNat) ∧
      S + b.toNat ≤ A + K (S + b.toNat) * C.toNat := by
  have hmax : max qe first = qe := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  have hav : (if qe < max qe first then C else ql) = ql := by
    simp only [hmax, UInt64.lt_irrefl, ↓reduceIte]
  obtain ⟨Hdiv, Hover, Hok⟩ := churnQueue_exact (first := first) (C := C) (left := ql)
    (x := b)
    (K := if b.toNat ≤ ql.toNat then 0 else (b.toNat - ql.toNat - 1) / C.toNat + 1) hmax hav rfl
  generalize hk2 : (if b.toNat ≤ ql.toNat then 0 else (b.toNat - ql.toNat - 1) / C.toNat + 1) = k2
    at Hdiv Hover Hok
  have hcond : C ≠ 0 ∨ b.toNat ≤ ql.toNat := by
    by_cases hC : C = 0
    · by_cases hb : b.toNat ≤ ql.toNat
      · exact Or.inr hb
      · rw [Hdiv hC (by omega)] at computed
        cases computed
    · exact Or.inl hC
  have hcond' : C.toNat ≠ 0 ∨ b.toNat ≤ ql.toNat := by
    rcases hcond with h | h
    · exact Or.inl (fun z => h (UInt64.toNat_inj.mp (by rw [z]; rfl)))
    · exact Or.inr h
  have hfit : qe.toNat + k2 < 2 ^ 64 ∧ ql.toNat + k2 * C.toNat < 2 ^ 64 := by
    by_cases h : 2 ^ 64 ≤ qe.toNat + k2 ∨ 2 ^ 64 ≤ ql.toNat + k2 * C.toNat
    · rw [Hover hcond h] at computed
      cases computed
    · omega
  obtain ⟨epoch, rest, hq, hep, hrest⟩ := Hok hcond hfit.1 hfit.2
  have heq : (epoch, rest) = (e', l') := Except.ok.inj (hq.symm.trans computed)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨d1, -, -⟩ := churnQueue_cover hk2.symm hcond'
  have hadd := churnQueue_count_add hK cov (by
    rw [← hql]
    exact hcond')
  rw [← hql, hk2] at hadd
  exact churnQueue_step_eq hqe hql cov hadd hep hrest d1

private theorem churnQueue_open_toNat (earliest first C left : UInt64) :
    (max earliest first).toNat = max earliest.toNat first.toNat ∧
    (if earliest < max earliest first then C else left).toNat =
      (if earliest.toNat < first.toNat then C.toNat else left.toNat) := by
  refine ⟨(by rw [UInt64.toNat_max]), ?_⟩
  have hlt : earliest < max earliest first ↔ earliest.toNat < first.toNat := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_max]
    omega
  by_cases h : earliest.toNat < first.toNat
  · simp only [hlt.mpr h, h, ↓reduceIte]
  · have notOpen : ¬ earliest < max earliest first := fun g => h (hlt.mp g)
    simp only [notOpen, h, ↓reduceIte]

private theorem churnQueue_reverse_induction {α : Type} {motive : List α → Prop}
    (nil : motive [])
    (append_singleton : ∀ (l : List α) (x : α), motive l → motive (l ++ [x]))
    (l : List α) : motive l := by
  have reversed : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons x rest ih =>
      rw [List.reverse_cons]
      exact append_singleton _ x ih
  simpa only [List.reverse_reverse] using reversed l.reverse

private theorem churnQueue_prefix_fold {earliest left first C : UInt64}
    {E A : Nat} {K : Nat → Nat}
    (hE : E = max earliest.toNat first.toNat)
    (hA : A = if earliest.toNat < first.toNat then C.toNat else left.toNat)
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1) :
    ∀ (pre : List UInt64) (q : UInt64 × UInt64),
      pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b) (earliest, left) =
        .ok q →
      ∃ qe ql : UInt64, (∀ b, churnQueue q.1 first C q.2 b = churnQueue qe first C ql b) ∧
        qe.toNat = E + K (pre.map UInt64.toNat).sum ∧
        ql.toNat = A + K (pre.map UInt64.toNat).sum * C.toNat - (pre.map UInt64.toNat).sum ∧
        (pre.map UInt64.toNat).sum ≤ A + K (pre.map UInt64.toNat).sum * C.toNat ∧
        first.toNat ≤ qe.toNat := by
  intro pre
  induction pre using churnQueue_reverse_induction with
  | nil =>
    intro q computed
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    have hK0 : K 0 = 0 := by simp only [hK 0, Nat.zero_le, ↓reduceIte]
    have hmax : (max earliest first).toNat = E := by rw [UInt64.toNat_max, hE]
    refine ⟨max earliest first, if earliest < max earliest first then C else left,
      fun _ => churnQueue_normalize, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil, hK0, hmax, Nat.add_zero]
    · simpa only [List.map_nil, List.sum_nil, hK0, Nat.zero_mul, Nat.add_zero, Nat.sub_zero, hA]
        using (churnQueue_open_toNat earliest first C left).2
    · simp
    · rw [hmax, hE]
      omega
  | append_singleton init x ih =>
    intro q computed
    rw [List.foldlM_append, bind_ok_iff] at computed
    obtain ⟨q0, h0, h1⟩ := computed
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at h1
    obtain ⟨q1, h1, rfl⟩ := h1
    obtain ⟨qe, ql, same, hqe, hql, cov, hfirst⟩ := ih q0 h0
    rw [same] at h1
    obtain ⟨e1, e2, e3⟩ := churnQueue_prefix_step hK hqe hql cov hfirst h1
    have sum : ((init ++ [x]).map UInt64.toNat).sum = (init.map UInt64.toNat).sum + x.toNat := by
      simp [List.map_append, List.sum_append]
    refine ⟨q1.1, q1.2, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · rw [sum, e1]
    · rw [sum, e2]
    · rw [sum]
      exact e3
    · rw [e1]
      omega

private theorem churnQueue_prefix_step_ok {first C qe ql b : UInt64}
    {E A S M : Nat} {K : Nat → Nat}
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (hqe : qe.toNat = E + K S) (hql : ql.toNat = A + K S * C.toNat - S)
    (cov : S ≤ A + K S * C.toNat) (hfirst : first.toNat ≤ qe.toNat)
    (hSb : S + b.toNat ≤ M) (hM1 : C.toNat ≠ 0 ∨ M ≤ A) (hM2 : E + K M < 2 ^ 64)
    (hM3 : A + K M * C.toNat < 2 ^ 64) :
    ∃ r, churnQueue qe first C ql b = .ok r := by
  have hmax : max qe first = qe := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  have hav : (if qe < max qe first then C else ql) = ql := by
    simp only [hmax, UInt64.lt_irrefl, ↓reduceIte]
  obtain ⟨-, -, Hok⟩ := churnQueue_exact (earliest := qe) (first := first) (C := C) (left := ql)
    (x := b) (e0 := qe) (a := ql)
    (K := if b.toNat ≤ ql.toNat then 0 else (b.toNat - ql.toNat - 1) / C.toNat + 1) hmax hav rfl
  generalize hk2 : (if b.toNat ≤ ql.toNat then 0 else (b.toNat - ql.toNat - 1) / C.toNat + 1) = k2
    at Hok
  have hcond' : C.toNat ≠ 0 ∨ b.toNat ≤ ql.toNat := by
    rcases hM1 with h | h
    · exact Or.inl h
    · by_cases hC : C.toNat = 0
      · have hS : S ≤ A := by
          rw [hC, Nat.mul_zero, Nat.add_zero] at cov
          exact cov
        have hS0 : K S = 0 := by simp only [hK S, hS, ↓reduceIte]
        right
        rw [hql, hS0]
        omega
      · exact Or.inl hC
  have hcond : C ≠ 0 ∨ b.toNat ≤ ql.toNat := by
    rcases hcond' with h | h
    · exact Or.inl (fun z => h (by rw [z]; rfl))
    · exact Or.inr h
  have hadd := churnQueue_count_add hK cov (by
    rw [← hql]
    exact hcond')
  rw [← hql, hk2] at hadd
  have mono := churnQueue_count_mono hK hSb
  have mul := Nat.mul_le_mul_right C.toNat mono
  have fit := churnQueue_step_bounds hqe hql cov hadd mono mul hM2 hM3
  obtain ⟨epoch, rest, hq, -, -⟩ := Hok hcond fit.1 fit.2
  exact ⟨_, hq⟩

private theorem churnQueue_prefix_fold_ok {earliest left first C : UInt64}
    {E A M : Nat} {K : Nat → Nat}
    (hE : E = max earliest.toNat first.toNat)
    (hA : A = if earliest.toNat < first.toNat then C.toNat else left.toNat)
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (hM1 : C.toNat ≠ 0 ∨ M ≤ A) (hM2 : E + K M < 2 ^ 64) (hM3 : A + K M * C.toNat < 2 ^ 64) :
    ∀ pre : List UInt64, (pre.map UInt64.toNat).sum ≤ M →
      ∃ q, pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b)
        (earliest, left) = .ok q := by
  intro pre
  induction pre using churnQueue_reverse_induction with
  | nil =>
    intro _
    exact ⟨_, rfl⟩
  | append_singleton init x ih =>
    intro le
    have sum : ((init ++ [x]).map UInt64.toNat).sum = (init.map UInt64.toNat).sum + x.toNat := by
      simp [List.map_append, List.sum_append]
    rw [sum] at le
    obtain ⟨q0, h0⟩ := ih (by omega)
    obtain ⟨qe, ql, same, hqe, hql, cov, hfirst⟩ := churnQueue_prefix_fold hE hA hK init q0 h0
    obtain ⟨r, hr⟩ := churnQueue_prefix_step_ok hK hqe hql cov hfirst le hM1 hM2 hM3
    refine ⟨r, ?_⟩
    rw [List.foldlM_append, h0]
    simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, same, hr, pure, Except.pure]

/-- From Electra, the churn of the epoch succeeds exactly with a total and a nonzero quotient.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getBalanceChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getBalanceChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT ≠ 0 ∧
        churn = roundToIncrement preset
          (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA (total / config.CHURN_LIMIT_QUOTIENT)) := by
  simp only [getBalanceChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff, divChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, totalOk, share, ⟨quotient, value⟩, rfl⟩
    exact ⟨total, totalOk, quotient, by rw [UInt64.toNat_inj.mp (value.trans
      (UInt64.toNat_div _ _).symm)]⟩
  · rintro ⟨total, totalOk, quotient, rfl⟩
    exact ⟨total, totalOk, _, ⟨quotient, UInt64.toNat_div _ _⟩, rfl⟩

/-- From Electra, with the total computed, the churn of the epoch fails on a zero quotient alone.

It then fails with a division by zero. -/
theorem getBalanceChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork}
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total) :
    getBalanceChurnLimit config state = .error (.arith .divisionByZero) ↔
      config.CHURN_LIMIT_QUOTIENT = 0 := by
  unfold getBalanceChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
    simp [totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- From Gloas, the churn of exits succeeds exactly with a total and a nonzero quotient.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getExitChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getExitChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0 ∧
        churn = roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / config.CHURN_LIMIT_QUOTIENT_GLOAS)) := by
  simp only [getExitChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff, divChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨total, totalOk, share, ⟨quotient, value⟩, rfl⟩
    exact ⟨total, totalOk, quotient, by rw [UInt64.toNat_inj.mp (value.trans
      (UInt64.toNat_div _ _).symm)]⟩
  · rintro ⟨total, totalOk, quotient, rfl⟩
    exact ⟨total, totalOk, _, ⟨quotient, UInt64.toNat_div _ _⟩, rfl⟩

/-- From Gloas, with the total computed, the churn of exits fails on a zero quotient alone.

It then fails with a division by zero. -/
theorem getExitChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork}
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total) :
    getExitChurnLimit config state = .error (.arith .divisionByZero) ↔
      config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 := by
  unfold getExitChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 <;>
    simp [totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- From Electra, with the total computed, the churn of consolidations fails on a zero quotient.

From Gloas the quotient is that of consolidations, and in Electra that of the whole churn.

It then fails with a division by zero. -/
theorem getConsolidationChurnLimit_eq_error_iff {config : Config}
    {state : BeaconState preset fork} {total : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total) :
    getConsolidationChurnLimit config state = .error (.arith .divisionByZero) ↔
      (if .glamsterdam ≤ fork then config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT
        else config.CHURN_LIMIT_QUOTIENT) = 0 := by
  unfold getConsolidationChurnLimit getActivationExitChurnLimit getBalanceChurnLimit liftArith
    divChecked
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases zero : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 0 <;>
      simp [gloas, totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]
  · by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
      simp [gloas, totalOk, zero, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- In Electra, the churns of consolidations and of activations and exits add up to the whole churn.
-/
theorem getConsolidationChurnLimit_add {config : Config} {state : BeaconState preset fork}
    {consolidation activationExit whole : Gwei} (before : fork < .glamsterdam)
    (consolidationOk : getConsolidationChurnLimit config state = .ok consolidation)
    (activationExitOk : getActivationExitChurnLimit config state = .ok activationExit)
    (wholeOk : getBalanceChurnLimit config state = .ok whole) :
    consolidation.toNat + activationExit.toNat = whole.toNat := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getConsolidationChurnLimit, notGloas, ↓reduceIte, bind_ok_iff, wholeOk,
    activationExitOk, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at consolidationOk
  simp only [getActivationExitChurnLimit, bind_ok_iff, wholeOk, pure, Except.pure,
    Except.ok.injEq, exists_eq_left'] at activationExitOk
  subst consolidationOk activationExitOk
  -- The churn of activations and exits is at most the whole churn.
  --
  -- So the consolidation churn, their difference, does not wrap.
  have le : min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT whole ≤ whole := by
    rw [UInt64.min_def]
    split
    · assumption
    · exact UInt64.le_refl _
  rw [UInt64.toNat_sub_of_le _ _ le]
  have := UInt64.le_iff_toNat_le.mp le
  omega

/-- A balance rounded down to an increment is a whole number of increments. -/
theorem sub_mod_mod_self (balance increment : Gwei) :
    (balance - balance % increment) % increment = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, Base.Uint64.toNat_sub_mod]
  simpa using Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm

/-- A balance rounded down to an increment and capped is whole, when the cap is whole. -/
theorem min_sub_mod_mod_self {cap increment : Gwei} (balance : Gwei)
    (capAligned : cap % increment = 0) :
    min (balance - balance % increment) cap % increment = 0 := by
  rw [UInt64.min_def]
  split
  · exact sub_mod_mod_self _ _
  · exact capAligned

/-- From Gloas, the churn of exits is a whole number of effective balance increments. -/
theorem getExitChurnLimit_mod {config : Config} {state : BeaconState preset fork} {exit : Gwei}
    (computed : getExitChurnLimit config state = .ok exit) :
    exit % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  obtain ⟨_, _, _, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  exact sub_mod_mod_self _ _

/-- From Gloas, the churn of activations is the churn of exits up to its maximum. -/
theorem getActivationChurnLimit_of_exit {config : Config} {state : BeaconState preset fork}
    {exit : Gwei} (exitOk : getExitChurnLimit config state = .ok exit) :
    getActivationChurnLimit config state =
      .ok (min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS exit) := by
  simp only [getActivationChurnLimit, exitOk, bind, Except.bind, pure, Except.pure]

/-- From Gloas, the pending deposits take the churn of activations. -/
theorem depositChurnLimitAtFork_of_gloas {config : Config} {state : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) :
    depositChurnLimitAtFork config state = getActivationChurnLimit config state := by
  simp only [depositChurnLimitAtFork, gloas, ↓reduceIte]

/-- Before Gloas, the pending deposits take the churn that activations and exits share. -/
theorem depositChurnLimitAtFork_of_lt {config : Config} {state : BeaconState preset fork}
    (before : fork < .glamsterdam) :
    depositChurnLimitAtFork config state = getActivationExitChurnLimit config state := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [depositChurnLimitAtFork, notGloas, ↓reduceIte]

/-- From Electra, a churn of deposits that succeeds divides by a quotient that is not 0.

From Gloas it is the quotient of exits, and before it the quotient of the whole churn. -/
theorem churnQuotient_ne_zero_of_depositChurnLimitAtFork {config : Config}
    {state : BeaconState preset fork} {churn : Gwei}
    (computed : depositChurnLimitAtFork config state = .ok churn) :
    (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
  unfold depositChurnLimitAtFork at computed
  split at computed <;> rename_i gloas <;> simp only [gloas, ↓reduceIte]
  · simp only [getActivationChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, exitOk, -⟩ := computed
    obtain ⟨_, -, quotient, -⟩ := getExitChurnLimit_ok_iff.mp exitOk
    exact quotient
  · simp only [getActivationExitChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    obtain ⟨_, -, quotient, -⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    exact quotient

/-- From Electra: the values of an exit placed in the queue of exits. -/
structure ExitChurnRun (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (exitBalance : Gwei) where
  /-- The first epoch at which an exit may leave. -/
  firstEpoch : Epoch
  /-- The first epoch is the current epoch plus one plus the seed lookahead. -/
  firstEpochOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch
  /-- The churn of one epoch that exits take. -/
  perEpochChurn : Gwei
  /-- The churn is the exit churn limit of the state.

  From Gloas it is the churn of exits alone.

  Before Gloas exits share it with activations. -/
  perEpochChurnOk : exitChurnLimitAtFork config state = .ok perEpochChurn
  /-- The epoch at which the exit leaves.

  The result also records it as the earliest exit epoch of the state. -/
  epoch : Epoch
  /-- The churn left in that epoch. -/
  left : Gwei
  /-- The queue of exits places the balance at the epoch, with the churn left. -/
  placed : placeInChurnQueue (state.earliestExitEpoch electra) firstEpoch perEpochChurn
    (state.exitBalanceToConsume electra) exitBalance = .ok (epoch, left)

/-- From Electra: the state with the churn of an exit spent, and the epoch of the exit. -/
abbrev ExitChurnRun.result {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {exitBalance : Gwei}
    (run : ExitChurnRun config state electra exitBalance) : BeaconState preset fork × Epoch :=
  ({ state with
    exitBalanceToConsume := fun _ => run.left
    earliestExitEpoch := fun _ => run.epoch }, run.epoch)

/-- From Electra: an exit that succeeds returns the result of a run through the queue of exits.

The run takes the first epoch and the churn of exits, and the queue places the exit. -/
theorem computeExitEpochAndUpdateChurn_steps {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {out : BeaconState preset fork × Epoch}
    (computed : computeExitEpochAndUpdateChurn config state electra exitBalance = .ok out) :
    ∃ run : ExitChurnRun config state electra exitBalance, out = run.result := by
  simp only [computeExitEpochAndUpdateChurn, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, ⟨epoch, left⟩, placed,
    rfl⟩ := computed
  exact ⟨⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, epoch, left, placed⟩, rfl⟩

/-- From Electra: once the first epoch and the churn are read, an exit follows its queue.

A success of the queue records its epoch and the churn left; its error becomes an arithmetic one. -/
theorem computeExitEpochAndUpdateChurn_eq_queue {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {amount churn : Gwei} {first : Epoch}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn) :
    computeExitEpochAndUpdateChurn config state electra amount =
      liftArith ((placeInChurnQueue (state.earliestExitEpoch electra) first churn
        (state.exitBalanceToConsume electra) amount).map fun (epoch, left) =>
          ({ state with exitBalanceToConsume := fun _ => left
                        earliestExitEpoch := fun _ => epoch }, epoch)) := by
  cases placed : placeInChurnQueue (state.earliestExitEpoch electra) first churn
      (state.exitBalanceToConsume electra) amount with
  | error error =>
    simp only [computeExitEpochAndUpdateChurn, liftArith, firstOk, churnOk, placed,
      Except.map, Except.mapError, bind, Except.bind]
  | ok pair =>
    obtain ⟨epoch, left⟩ := pair
    simp only [computeExitEpochAndUpdateChurn, liftArith, firstOk, churnOk, placed,
      Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- From Electra: given a run through the queue, an exit succeeds and returns its result. -/
theorem computeExitEpochAndUpdateChurn_eq_result {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    (run : ExitChurnRun config state electra exitBalance) :
    computeExitEpochAndUpdateChurn config state electra exitBalance = .ok run.result := by
  rw [computeExitEpochAndUpdateChurn_eq_queue run.firstEpochOk run.perEpochChurnOk, run.placed]
  rfl

private theorem exitQueue_step_eq {config : Config}
    {s : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first)
    (churnOk : exitChurnLimit config s = .ok C) (b : UInt64) :
    computeExitEpochAndUpdateChurn config s electra b =
      (liftArith (churnQueue (s.earliestExitEpoch electra) first C
        (s.exitBalanceToConsume electra) b) >>= fun r : UInt64 × UInt64 =>
          pure (({ s with
            exitBalanceToConsume := fun _ => r.2
            earliestExitEpoch := fun _ => r.1 } :
            BeaconState preset fork), r.1)) := by
  have h1 : liftArith (computeActivationExitEpoch preset (getCurrentEpoch s)) = .ok first := by
    rw [firstOk]; rfl
  unfold computeExitEpochAndUpdateChurn
  rw [h1, churnOk]; rfl

private theorem exitQueue_fold_eq {config : Config}
    {electra : .pectra ≤ fork} {first C : UInt64} :
    ∀ (pre : List UInt64) (s : BeaconState preset fork),
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first →
      exitChurnLimit config s = .ok C →
      pre.foldlM (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b) s =
        (liftArith (pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b)
            (s.earliestExitEpoch electra, s.exitBalanceToConsume electra)) >>=
          fun q : UInt64 × UInt64 =>
            pure ({ s with
              exitBalanceToConsume := fun _ => q.2
              earliestExitEpoch := fun _ => q.1 } :
              BeaconState preset fork)) := by
  intro pre
  induction pre with
  | nil =>
    intro s _ _
    rfl
  | cons x rest ih =>
    intro s firstOk churnOk
    rw [List.foldlM_cons, List.foldlM_cons, exitQueue_step_eq firstOk churnOk]
    dsimp only
    cases churnQueue (s.earliestExitEpoch electra) first C (s.exitBalanceToConsume electra) x with
    | error err => rfl
    | ok r =>
      exact ih ({ s with
        exitBalanceToConsume := fun _ => r.2
        earliestExitEpoch := fun _ => r.1 } :
        BeaconState preset fork) firstOk churnOk

private theorem exitQueue_last_eq {config : Config}
    {s : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first)
    (churnOk : exitChurnLimit config s = .ok C) (pre : List UInt64) (b : UInt64) :
    (pre.foldlM (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b) s >>=
        fun s => computeExitEpochAndUpdateChurn config s electra b) =
      (liftArith (pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b)
          (s.earliestExitEpoch electra, s.exitBalanceToConsume electra) >>=
            fun q : UInt64 × UInt64 => churnQueue q.1 first C q.2 b) >>=
        fun r : UInt64 × UInt64 =>
          pure (({ s with
            exitBalanceToConsume := fun _ => r.2
            earliestExitEpoch := fun _ => r.1 } :
            BeaconState preset fork), r.1)) := by
  rw [exitQueue_fold_eq pre s firstOk churnOk]
  cases pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b)
    (s.earliestExitEpoch electra, s.exitBalanceToConsume electra) with
  | error err => rfl
  | ok q =>
    exact exitQueue_step_eq (electra := electra)
      (s := ({ s with
        exitBalanceToConsume := fun _ => q.2
        earliestExitEpoch := fun _ => q.1 } :
        BeaconState preset fork)) firstOk churnOk b

/-- A successful exit lands at the first epoch that covers its prefix sum. -/
theorem exitQueue_prefix_sum {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimit config state = .ok C) {E A : Nat} {K : Nat → Nat}
    (hE : E = max (state.earliestExitEpoch electra).toNat first.toNat)
    (hA : A = if (state.earliestExitEpoch electra).toNat < first.toNat then C.toNat
      else (state.exitBalanceToConsume electra).toNat)
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (pre : List UInt64) (b : UInt64) (after : BeaconState preset fork) (epoch : UInt64)
    (h : (pre.foldlM
        (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b) state >>=
        fun s => computeExitEpochAndUpdateChurn config s electra b) = .ok (after, epoch)) :
    epoch.toNat = E + K ((pre.map UInt64.toNat).sum + b.toNat) ∧
    (pre.map UInt64.toNat).sum + b.toNat ≤
      A + K ((pre.map UInt64.toNat).sum + b.toNat) * C.toNat ∧
    (∀ j, j < K ((pre.map UInt64.toNat).sum + b.toNat) →
      A + j * C.toNat < (pre.map UInt64.toNat).sum + b.toNat) ∧
    after = { state with
      exitBalanceToConsume := fun _ => UInt64.ofNat
        (A + K ((pre.map UInt64.toNat).sum + b.toNat) * C.toNat -
          ((pre.map UInt64.toNat).sum + b.toNat))
      earliestExitEpoch := fun _ => epoch } := by
  rw [exitQueue_last_eq firstOk churnOk] at h
  cases hq : pre.foldlM (fun (q : UInt64 × UInt64) b => churnQueue q.1 first C q.2 b)
    (state.earliestExitEpoch electra, state.exitBalanceToConsume electra) with
  | error err =>
    rw [hq] at h
    cases h
  | ok q =>
    rw [hq] at h
    obtain ⟨qe, ql, same, hqe, hql, cov, hfirst⟩ := churnQueue_prefix_fold hE hA hK pre q hq
    generalize (pre.map UInt64.toNat).sum = S at hqe hql cov ⊢
    have h' : (liftArith (churnQueue qe first C ql b) >>= fun r : UInt64 × UInt64 =>
        pure (({ state with
          exitBalanceToConsume := fun _ => r.2
          earliestExitEpoch := fun _ => r.1 } :
          BeaconState preset fork), r.1)) = .ok (after, epoch) := by
      rw [← same b]
      exact h
    cases hc : churnQueue qe first C ql b with
    | error err =>
      rw [hc] at h'
      cases h'
    | ok r =>
      rw [hc] at h'
      obtain ⟨e', l'⟩ := r
      have inj : ((({ state with
          exitBalanceToConsume := fun _ => l'
          earliestExitEpoch := fun _ => e' } : BeaconState preset fork), e') :
          BeaconState preset fork × UInt64) = (after, epoch) := Except.ok.inj h'
      obtain ⟨hafter, hepoch⟩ := Prod.mk.inj inj
      subst hepoch
      subst hafter
      obtain ⟨ep, lp, cv⟩ := churnQueue_prefix_step hK hqe hql cov hfirst hc
      have hC : C.toNat ≠ 0 ∨ S + b.toNat ≤ A := by
        by_cases hC : C.toNat = 0
        · right
          rw [hC, Nat.mul_zero, Nat.add_zero] at cv
          exact cv
        · exact Or.inl hC
      refine ⟨ep, cv, (churnQueue_cover (hK _) hC).2.2, ?_⟩
      rw [← lp, UInt64.ofNat_toNat]

/-- If one exit of the sum succeeds, queuing the parts gives the same result. -/
theorem exitQueue_prefix_sum_ok {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimit config state = .ok C) {E A : Nat} {K : Nat → Nat}
    (hE : E = max (state.earliestExitEpoch electra).toNat first.toNat)
    (hA : A = if (state.earliestExitEpoch electra).toNat < first.toNat then C.toNat
      else (state.exitBalanceToConsume electra).toNat)
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (pre : List UInt64) (b : UInt64) (out : BeaconState preset fork × UInt64)
    (hlt : (pre.map UInt64.toNat).sum + b.toNat < 2 ^ 64)
    (hone : computeExitEpochAndUpdateChurn config state electra
      (UInt64.ofNat ((pre.map UInt64.toNat).sum + b.toNat)) = .ok out) :
    (pre.foldlM (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b) state
        >>= fun s => computeExitEpochAndUpdateChurn config s electra b) = .ok out := by
  generalize hM : (pre.map UInt64.toNat).sum + b.toNat = M at hlt hone
  have hMv : (UInt64.ofNat M).toNat = M := UInt64.toNat_ofNat_of_lt' hlt
  obtain ⟨e0, he⟩ : ∃ e0, max (state.earliestExitEpoch electra) first = e0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a,
      (if state.earliestExitEpoch electra < max (state.earliestExitEpoch electra) first
        then C else state.exitBalanceToConsume electra) = a := ⟨_, rfl⟩
  obtain ⟨o1, o2⟩ := churnQueue_open_toNat (state.earliestExitEpoch electra)
    first C (state.exitBalanceToConsume electra)
  rw [he, ← hE] at o1
  rw [ha, ← hA] at o2
  rw [exitQueue_step_eq firstOk churnOk] at hone
  obtain ⟨Hdiv, Hover, Hok⟩ := churnQueue_exact (x := UInt64.ofNat M) (K := K M) he ha
    (by rw [hK M, hMv, o2])
  have hcond : C ≠ 0 ∨ (UInt64.ofNat M).toNat ≤ a.toNat := by
    by_cases hC : C = 0
    · by_cases hx : (UInt64.ofNat M).toNat ≤ a.toNat
      · exact Or.inr hx
      · rw [Hdiv hC (by omega)] at hone
        cases hone
    · exact Or.inl hC
  have hfit : e0.toNat + K M < 2 ^ 64 ∧ a.toNat + K M * C.toNat < 2 ^ 64 := by
    by_cases over : 2 ^ 64 ≤ e0.toNat + K M ∨ 2 ^ 64 ≤ a.toNat + K M * C.toNat
    · rw [Hover hcond over] at hone
      cases hone
    · omega
  obtain ⟨epoch, rest, hq, hep, hrest⟩ := Hok hcond hfit.1 hfit.2
  rw [hq] at hone
  have hout : ((({ state with
    exitBalanceToConsume := fun _ => rest
    earliestExitEpoch := fun _ => epoch } :
      BeaconState preset fork), epoch) : BeaconState preset fork × UInt64) = out :=
    Except.ok.inj hone
  subst hout
  have hM1 : C.toNat ≠ 0 ∨ M ≤ A := by
    rcases hcond with h | h
    · exact Or.inl (fun z => h (UInt64.toNat_inj.mp (by rw [z]; rfl)))
    · right
      rw [hMv, o2] at h
      exact h
  have hM2 : E + K M < 2 ^ 64 := by
    rw [← o1]
    exact hfit.1
  have hM3 : A + K M * C.toNat < 2 ^ 64 := by
    rw [← o2]
    exact hfit.2
  obtain ⟨q, hq'⟩ := churnQueue_prefix_fold_ok hE hA hK hM1 hM2 hM3 pre (by omega)
  obtain ⟨qe, ql, same, hqe, hql, cov, hfirst⟩ := churnQueue_prefix_fold hE hA hK pre q hq'
  have prefixLe : (pre.map UInt64.toNat).sum + b.toNat ≤ M := by omega
  obtain ⟨r, hr⟩ := churnQueue_prefix_step_ok hK hqe hql cov hfirst prefixLe hM1 hM2 hM3
  obtain ⟨e', l'⟩ := r
  obtain ⟨ep, lp, -⟩ := churnQueue_prefix_step hK hqe hql cov hfirst hr
  rw [hM] at ep lp
  have he' : e' = epoch := UInt64.toNat_inj.mp (by rw [ep, hep, o1])
  have hl' : l' = rest := UInt64.toNat_inj.mp (by rw [lp, hrest, hMv, o2])
  subst he'
  subst hl'
  rw [exitQueue_last_eq firstOk churnOk, hq']
  show (liftArith (churnQueue q.1 first C q.2 b) >>= _) = _
  rw [same b, hr]; rfl

/-- Repeated exits meet an epoch bound exactly when their sum fits its churn. -/
theorem exitQueue_replicate_le_iff {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimit config state = .ok C) {E A : Nat} {K : Nat → Nat}
    (hE : E = max (state.earliestExitEpoch electra).toNat first.toNat)
    (hA : A = if (state.earliestExitEpoch electra).toNat < first.toNat then C.toNat
      else (state.exitBalanceToConsume electra).toNat)
    (hK : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C.toNat + 1)
    (b : UInt64) (j m : Nat) (after : BeaconState preset fork) (epoch : UInt64)
    (h : ((List.replicate j b).foldlM
        (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b) state >>=
        fun s => computeExitEpochAndUpdateChurn config s electra b) = .ok (after, epoch)) :
    epoch.toNat ≤ E + m ↔ (j + 1) * b.toNat ≤ A + m * C.toNat := by
  obtain ⟨ep, cv, least, -⟩ :=
    exitQueue_prefix_sum firstOk churnOk hE hA hK (List.replicate j b) b after epoch h
  have hx : ((List.replicate j b).map UInt64.toNat).sum + b.toNat = (j + 1) * b.toNat := by
    rw [List.map_replicate, List.sum_replicate_nat, Nat.add_mul, Nat.one_mul]
  rw [hx] at ep cv least
  constructor
  · intro le
    have hk : K ((j + 1) * b.toNat) ≤ m := by omega
    have := Nat.mul_le_mul_right C.toNat hk
    omega
  · intro le
    by_cases hk : m < K ((j + 1) * b.toNat)
    · have := least m hk
      omega
    · omega

/-- At an idle queue, splitting the largest balance can avoid churn overflow.

The first exit spends one full churn, and the second spends the rest of the balance. -/
theorem exitQueue_split_overflow {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimit config state = .ok C)
    (pos : 0 < C.toNat) (nd : ¬ C.toNat ∣ 2 ^ 64 - 1)
    (idle : (state.earliestExitEpoch electra).toNat < first.toNat)
    (room : first.toNat + (2 ^ 64 - 1) / C.toNat < 2 ^ 64) :
    computeExitEpochAndUpdateChurn config state electra (UInt64.ofNat (2 ^ 64 - 1)) =
        .error (.arith .overflow) ∧
      ∃ out, ([C].foldlM (fun s b => Prod.fst <$> computeExitEpochAndUpdateChurn config s electra b)
        state >>= fun s => computeExitEpochAndUpdateChurn config s electra
          (UInt64.ofNat (2 ^ 64 - 1 - C.toNat))) = .ok out := by
  have Clt := C.toNat_lt
  have Cne0 : C ≠ 0 := fun z => by
    rw [z] at pos
    exact (Nat.lt_irrefl 0 pos).elim
  have Cne : C.toNat ≠ 2 ^ 64 - 1 := fun h => nd (h ▸ Nat.dvd_refl _)
  have firstFits := first.toNat_lt
  have hn : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 :=
    UInt64.toNat_ofNat_of_lt' (show 2 ^ 64 - 1 < 2 ^ 64 by omega)
  have hnc : (UInt64.ofNat (2 ^ 64 - 1 - C.toNat)).toNat = 2 ^ 64 - 1 - C.toNat :=
    UInt64.toNat_ofNat_of_lt' (show 2 ^ 64 - 1 - C.toNat < 2 ^ 64 by omega)
  obtain ⟨e0, he⟩ : ∃ e0, max (state.earliestExitEpoch electra) first = e0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a,
      (if state.earliestExitEpoch electra < max (state.earliestExitEpoch electra) first
        then C else state.exitBalanceToConsume electra) = a := ⟨_, rfl⟩
  obtain ⟨o1, o2⟩ := churnQueue_open_toNat (state.earliestExitEpoch electra)
    first C (state.exitBalanceToConsume electra)
  rw [he, Nat.max_eq_right (Nat.le_of_lt idle)] at o1
  simp only [ha, idle, ↓reduceIte] at o2
  have above : ¬ 2 ^ 64 - 1 ≤ C.toNat := by omega
  constructor
  · obtain ⟨-, Hover, -⟩ := churnQueue_exact (x := UInt64.ofNat (2 ^ 64 - 1))
      (K := (2 ^ 64 - 1 - C.toNat - 1) / C.toNat + 1) he ha
      (by simp only [hn, o2, above, ↓reduceIte])
    obtain ⟨c1, -, -⟩ := churnQueue_cover (x := 2 ^ 64 - 1) (a := C.toNat) (C := C.toNat)
      (K := (2 ^ 64 - 1 - C.toNat - 1) / C.toNat + 1)
      (by simp only [above, ↓reduceIte]) (Or.inl (by omega))
    generalize (2 ^ 64 - 1 - C.toNat - 1) / C.toNat + 1 = k at Hover c1
    -- The total churn is a multiple of the rate, so it must round up past the largest balance.
    have ne : C.toNat + k * C.toNat ≠ 2 ^ 64 - 1 := fun h =>
      nd ⟨k + 1, by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm C.toNat k]
        omega⟩
    have overflow : 2 ^ 64 ≤ a.toNat + k * C.toNat := by
      rw [o2]
      omega
    rw [exitQueue_step_eq firstOk churnOk, Hover (Or.inl Cne0) (Or.inr overflow)]; rfl
  · obtain ⟨-, -, Hok⟩ := churnQueue_exact (x := C) (K := 0) he ha
      (by simp only [o2, Nat.le_refl, ↓reduceIte])
    obtain ⟨e1, l1, hq1, he1, hl1⟩ := Hok (Or.inl Cne0)
      (by rw [o1, Nat.add_zero]; exact firstFits) (by omega)
    rw [o1, Nat.add_zero] at he1
    rw [o2, Nat.zero_mul, Nat.add_zero, Nat.sub_self] at hl1
    have hmax : max e1 first = e1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_max]
      omega
    have hav : (if e1 < max e1 first then C else l1) = l1 := by
      simp only [hmax, UInt64.lt_irrefl, ↓reduceIte]
    obtain ⟨-, -, Hok2⟩ := churnQueue_exact (x := UInt64.ofNat (2 ^ 64 - 1 - C.toNat))
      (K := (2 ^ 64 - 1 - 1) / C.toNat) hmax hav (by
        have remaining : ¬ 2 ^ 64 - 1 - C.toNat ≤ 0 := by omega
        simp only [hnc, hl1, remaining, ↓reduceIte]
        let remainingMinusOne := 2 ^ 64 - 1 - C.toNat - 0 - 1
        change (2 ^ 64 - 1 - 1) / C.toNat = remainingMinusOne / C.toNat + 1
        have split : 2 ^ 64 - 1 - 1 = remainingMinusOne + C.toNat := by
          dsimp only [remainingMinusOne]
          omega
        calc
          _ = (remainingMinusOne + C.toNat) / C.toNat := congrArg (· / C.toNat) split
          _ = remainingMinusOne / C.toNat + 1 := Nat.add_div_right _ pos)
    have k1 := Nat.div_mul_le_self (2 ^ 64 - 1 - 1) C.toNat
    have k2 := Nat.div_le_div_right (c := C.toNat) (show 2 ^ 64 - 1 - 1 ≤ 2 ^ 64 - 1 by omega)
    obtain ⟨e2, l2, hq2, -, -⟩ := Hok2 (Or.inl Cne0) (by rw [he1]; omega) (by rw [hl1]; omega)
    refine ⟨(({ state with
      exitBalanceToConsume := fun _ => l2
      earliestExitEpoch := fun _ => e2 } :
      BeaconState preset fork), e2), ?_⟩
    rw [exitQueue_last_eq firstOk churnOk]
    show (liftArith ((churnQueue (state.earliestExitEpoch electra) first C
      (state.exitBalanceToConsume electra) C >>= fun q => pure q) >>= fun q : UInt64 × UInt64 =>
        churnQueue q.1 first C q.2 (UInt64.ofNat (2 ^ 64 - 1 - C.toNat))) >>= _) = _
    rw [hq1]
    show (liftArith (churnQueue e1 first C l1 (UInt64.ofNat (2 ^ 64 - 1 - C.toNat))) >>= _) = _
    rw [hq2]; rfl

/-- At PQ, prefix sums give exit epochs, and a split can avoid churn overflow. -/
theorem exitQueue_prefix_law {config : Config}
    {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {first C : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimit config state = .ok C) :
    let electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    let E := max (state.earliestExitEpoch electra).toNat first.toNat
    let A := if (state.earliestExitEpoch electra).toNat < first.toNat then C.toNat
      else (state.exitBalanceToConsume electra).toNat
    let K := fun S : Nat => if S ≤ A then 0 else (S - A - 1) / C.toNat + 1
    let exit := fun (s : BeaconState preset fork) (b : Gwei) =>
      computeExitEpochAndUpdateChurn config s electra b
    let run := fun bs : List Gwei => bs.foldlM (fun s b => Prod.fst <$> exit s b) state
    (∀ (pre : List Gwei) (b : Gwei) (after : BeaconState preset fork) (epoch : Epoch),
      (run pre >>= fun s => exit s b) = .ok (after, epoch) →
        epoch.toNat = E + K ((pre.map UInt64.toNat).sum + b.toNat) ∧
        (pre.map UInt64.toNat).sum + b.toNat ≤
          A + K ((pre.map UInt64.toNat).sum + b.toNat) * C.toNat ∧
        (∀ j, j < K ((pre.map UInt64.toNat).sum + b.toNat) →
          A + j * C.toNat < (pre.map UInt64.toNat).sum + b.toNat) ∧
        after = { state with
          exitBalanceToConsume := fun _ => UInt64.ofNat
            (A + K ((pre.map UInt64.toNat).sum + b.toNat) * C.toNat -
              ((pre.map UInt64.toNat).sum + b.toNat))
          earliestExitEpoch := fun _ => epoch }) ∧
    (∀ (pre : List Gwei) (b : Gwei) (out : BeaconState preset fork × Epoch),
      (pre.map UInt64.toNat).sum + b.toNat < 2 ^ 64 →
      exit state (UInt64.ofNat ((pre.map UInt64.toNat).sum + b.toNat)) = .ok out →
        (run pre >>= fun s => exit s b) = .ok out) ∧
    (∀ (b : Gwei) (j m : Nat) (after : BeaconState preset fork) (epoch : Epoch),
      (run (List.replicate j b) >>= fun s => exit s b) = .ok (after, epoch) →
        (epoch.toNat ≤ E + m ↔ (j + 1) * b.toNat ≤ A + m * C.toNat)) ∧
    (0 < C.toNat → ¬ C.toNat ∣ 2 ^ 64 - 1 →
      (state.earliestExitEpoch electra).toNat < first.toNat →
      first.toNat + (2 ^ 64 - 1) / C.toNat < 2 ^ 64 →
        exit state (UInt64.ofNat (2 ^ 64 - 1)) = .error (.arith .overflow) ∧
        ∃ out, (run [C] >>= fun s => exit s (UInt64.ofNat (2 ^ 64 - 1 - C.toNat))) = .ok out) := by
  intro electra E A K exit run
  refine ⟨?_, ?_, ?_, exitQueue_split_overflow (electra := electra) firstOk churnOk⟩
  · intro pre b after epoch computed
    exact exitQueue_prefix_sum (electra := electra) firstOk churnOk
      rfl rfl (fun _ => rfl) pre b after epoch computed
  · intro pre b out fits computed
    exact exitQueue_prefix_sum_ok (electra := electra) firstOk churnOk
      rfl rfl (fun _ => rfl) pre b out fits computed
  · intro b j m after epoch computed
    exact exitQueue_replicate_le_iff (electra := electra) firstOk churnOk
      rfl rfl (fun _ => rfl) b j m after epoch computed

/-- From Electra: the values of a consolidation placed in the queue of consolidations. -/
structure ConsolidationChurnRun (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (consolidationBalance : Gwei) where
  /-- The first epoch at which a consolidation may take effect. -/
  firstEpoch : Epoch
  /-- The first epoch is the current epoch plus one plus the seed lookahead. -/
  firstEpochOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch
  /-- The churn of consolidations of one epoch. -/
  perEpochChurn : Gwei
  /-- The churn of consolidations is the consolidation churn limit of the state. -/
  perEpochChurnOk : getConsolidationChurnLimit config state = .ok perEpochChurn
  /-- The epoch at which the consolidation takes effect.

  The result also records it as the earliest consolidation epoch of the state. -/
  epoch : Epoch
  /-- The churn left in that epoch. -/
  left : Gwei
  /-- The queue of consolidations places the balance at the epoch, with the churn left. -/
  placed : placeInChurnQueue (state.earliestConsolidationEpoch electra) firstEpoch perEpochChurn
    (state.consolidationBalanceToConsume electra) consolidationBalance = .ok (epoch, left)

/-- From Electra: the state with the churn of a consolidation spent, and its epoch. -/
abbrev ConsolidationChurnRun.result {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    (run : ConsolidationChurnRun config state electra consolidationBalance) :
    BeaconState preset fork × Epoch :=
  ({ state with
    consolidationBalanceToConsume := fun _ => run.left
    earliestConsolidationEpoch := fun _ => run.epoch }, run.epoch)

/-- From Electra: a consolidation that succeeds returns the result of a run through its queue.

The run takes the first epoch and the churn of consolidations, and the queue places the balance. -/
theorem computeConsolidationEpochAndUpdateChurn_steps {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    {out : BeaconState preset fork × Epoch}
    (computed : computeConsolidationEpochAndUpdateChurn config state electra
      consolidationBalance = .ok out) :
    ∃ run : ConsolidationChurnRun config state electra consolidationBalance,
      out = run.result := by
  simp only [computeConsolidationEpochAndUpdateChurn, bind_ok_iff, liftArith, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, ⟨epoch, left⟩, placed,
    rfl⟩ := computed
  exact ⟨⟨firstEpoch, firstEpochOk, perEpochChurn, perEpochChurnOk, epoch, left, placed⟩, rfl⟩

/-- From Electra: once the first epoch and the churn are read, a consolidation follows its queue.

A success of the queue records its epoch and the churn left; its error becomes an arithmetic one. -/
theorem computeConsolidationEpochAndUpdateChurn_eq_queue {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {amount churn : Gwei} {first : Epoch}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : getConsolidationChurnLimit config state = .ok churn) :
    computeConsolidationEpochAndUpdateChurn config state electra amount =
      liftArith ((placeInChurnQueue (state.earliestConsolidationEpoch electra) first churn
        (state.consolidationBalanceToConsume electra) amount).map fun (epoch, left) =>
          ({ state with consolidationBalanceToConsume := fun _ => left
                        earliestConsolidationEpoch := fun _ => epoch }, epoch)) := by
  cases placed : placeInChurnQueue (state.earliestConsolidationEpoch electra) first churn
      (state.consolidationBalanceToConsume electra) amount with
  | error error =>
    simp only [computeConsolidationEpochAndUpdateChurn, liftArith, firstOk, churnOk, placed,
      Except.map, Except.mapError, bind, Except.bind]
  | ok pair =>
    obtain ⟨epoch, left⟩ := pair
    simp only [computeConsolidationEpochAndUpdateChurn, liftArith, firstOk, churnOk, placed,
      Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- From Electra: given a run through its queue, a consolidation succeeds and returns its result. -/
theorem computeConsolidationEpochAndUpdateChurn_eq_result {config : Config}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {consolidationBalance : Gwei}
    (run : ConsolidationChurnRun config state electra consolidationBalance) :
    computeConsolidationEpochAndUpdateChurn config state electra consolidationBalance =
      .ok run.result := by
  rw [computeConsolidationEpochAndUpdateChurn_eq_queue run.firstEpochOk run.perEpochChurnOk,
    run.placed]
  rfl

/-- The churn update of an exit records its epoch as the earliest open one. -/
theorem computeExitEpochAndUpdateChurn_earliest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    after.earliestExitEpoch electra = epoch ∧ after.validators = state.validators ∧
      after.balances = state.balances := by
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- The churn update of a consolidation records its epoch as the earliest open one. -/
theorem computeConsolidationEpochAndUpdateChurn_earliest {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {balance : Gwei}
    {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    after.earliestConsolidationEpoch electra = epoch ∧ after.validators = state.validators ∧
      after.balances = state.balances := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact ⟨rfl, rfl, rfl⟩

/-- An exit from Electra leaves no earlier than the first epoch an exit may take.

That epoch is the current epoch plus one plus the seed lookahead.

The exit also leaves no earlier than the earliest exit epoch of the state. -/
theorem computeExitEpochAndUpdateChurn_first {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {exitBalance : Gwei}
    {epoch : Epoch}
    (computed :
      computeExitEpochAndUpdateChurn config state electra exitBalance = .ok (after, epoch)) :
    (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      state.earliestExitEpoch electra ≤ epoch := by
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
  -- The first epoch of the run is the current epoch plus one plus the seed lookahead.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend run.placed).1
  rw [UInt64.max_def] at placed
  split at placed <;> rename_i order <;> simp only [UInt64.le_iff_toNat_le] at order ⊢ <;>
    omega

/-- A consolidation from Electra lands no earlier than the first epoch an exit may take.

That epoch is the current epoch plus one plus the seed lookahead.

It also lands no earlier than the earliest consolidation epoch of the state. -/
theorem computeConsolidationEpochAndUpdateChurn_first {config : Config}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {balance : Gwei}
    {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      state.earliestConsolidationEpoch electra ≤ epoch := by
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  -- The first epoch of the run is the current epoch plus one plus the seed lookahead.
  have first := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have placed := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_spend run.placed).1
  rw [UInt64.max_def] at placed
  split at placed <;> rename_i order <;> simp only [UInt64.le_iff_toNat_le] at order ⊢ <;>
    omega

/-- An amount rounded down to whole increments has the value of the rounded amount. -/
theorem toNat_roundToIncrement (preset : Preset) (amount : Gwei) :
    (roundToIncrement preset amount).toNat =
      amount.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  unfold roundToIncrement
  rw [Base.Uint64.toNat_sub_mod]

/-- From Gloas, a ceiling `wide` on the total active balance bounds the exit churn of a state.

The bound is the exit churn of EIP-8061 at `wide`, rounded down to an increment.

It rounds after the least churn, so it is at most the Gloas envelope at `wide`.

The pin needs that tighter form. -/
theorem exitChurnLimitAtFork_le_of_total {config : Config} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {rate : Gwei} (wide : Nat)
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) -
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  simp only [exitChurnLimitAtFork, gloas, ↓reduceIte] at computed
  obtain ⟨total, read, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have share :=
    Nat.div_le_div_right (c := config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) (band total read)
  exact Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat (by omega)

/-- A share of a total, raised to the least churn and rounded down to an increment, is bounded.

When the least churn is at least one increment, so is the share.

The share is at most the least churn plus the total. -/
theorem roundToIncrement_share_bounds {config : Config} (total quotient : Gwei)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / quotient))).toNat ∧
      (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / quotient))).toNat ≤
        config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + total.toNat := by
  rw [toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_div]
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp increment
  have minimum := UInt64.le_iff_toNat_le.mp minimum
  have share := Nat.div_le_self total.toNat quotient.toNat
  have amountLower : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat (total.toNat / quotient.toNat) := by
    omega
  have amountUpper : max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (total.toNat / quotient.toNat) ≤
        config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + total.toNat := by
    omega
  generalize max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat (total.toNat / quotient.toNat) =
    amount at *
  have split := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have whole : 1 ≤ amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    (Nat.le_div_iff_mul_le positive).mpr (by omega)
  have lower : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := Nat.le_mul_of_pos_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat whole
    omega
  exact ⟨lower, Nat.le_trans (Nat.sub_le _ _) amountUpper⟩

/-- Epochs of a churn of at least one increment hold an amount plus less than one churn.

Then there are at most the amount in increments, plus one. -/
theorem epochs_le_div_add_one {epochs churn increment left amount : Nat}
    (positive : 0 < increment) (least : increment ≤ churn)
    (spent : epochs * churn ≤ left + amount) (below : left < churn) :
    epochs ≤ amount / increment + 1 := by
  cases epochs with
  | zero => exact Nat.zero_le _
  | succ epochs =>
    rw [Nat.add_mul, Nat.one_mul] at spent
    have scaled := Nat.mul_le_mul_left epochs least
    have bounded : epochs * increment ≤ amount := by omega
    have := (Nat.le_div_iff_mul_le positive).mpr bounded
    omega

end EthLib.Consensus
