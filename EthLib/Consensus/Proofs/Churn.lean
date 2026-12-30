module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Churn
import Batteries.Data.UInt
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Accessors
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

/-- The queue places an amount no earlier than its earliest open epoch and the first epoch. -/
theorem placeInChurnQueue_spend
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount epoch left :
    UInt64}
    -- The queue places the amount at `epoch` and leaves the churn `left`.
    (computed :
      placeInChurnQueue { epoch := earliestEpoch, churnLeft } firstEpoch perEpochChurn amount =
        .ok { epoch := epoch, churnLeft := left }) :
    -- The epoch is no earlier than the earliest open epoch and the first epoch.
    max earliestEpoch firstEpoch ≤ epoch ∧
      -- The churn left plus the amount is the sum of the two terms below.
      left.toNat + amount.toNat =
        -- One term is the churn available at the first open epoch.
        (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft).toNat +
          -- The other is one full churn for each epoch that the queue adds.
          (epoch.toNat - (max earliestEpoch firstEpoch).toNat) * perEpochChurn.toNat ∧
      -- If it adds epochs, the queue takes the fewest, so under one full churn is left in the last.
      (epoch = max earliestEpoch firstEpoch ∨ left.toNat < perEpochChurn.toNat) := by
  unfold placeInChurnQueue at computed
  dsimp only at computed
  generalize max earliestEpoch firstEpoch = first at computed ⊢
  generalize (if earliestEpoch < first then perEpochChurn else churnLeft) = available at computed ⊢
  split at computed
  · rename_i fits
    simp only [pure, Except.pure, Except.ok.injEq, ChurnQueue.mk.injEq] at computed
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
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, ChurnQueue.mk.injEq] at computed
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
    -- The amount fits the churn available at the first open epoch.
    (fits :
      amount ≤ if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) :
    -- The queue, open at `earliestEpoch` with `churnLeft` left, places the amount as follows.
    placeInChurnQueue { epoch := earliestEpoch, churnLeft } firstEpoch perEpochChurn amount =
      .ok
        -- The queue places it at the first open epoch.
        { epoch := max earliestEpoch firstEpoch
          -- The churn left is the churn available minus the amount.
          churnLeft :=
            (if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft) -
              amount } := by
  simp only [placeInChurnQueue, fits, ↓reduceIte, pure, Except.pure]

/-- The exact outcomes for a queue with a named opening epoch and available churn. -/
private theorem placeInChurnQueue_exact_aux {earliest first C left x e0 a : UInt64} {K : Nat}
    -- The first open epoch `e0` is the later of the earliest open epoch and the first epoch.
    (he : max earliest first = e0)
    -- The churn `a` available there is the full churn `C` in a new epoch, and else the churn left.
    (ha : (if earliest < max earliest first then C else left) = a)
    -- The queue adds `K` epochs: none if `x` fits `a`, and else `floor((x - a - 1) / C) + 1`.
    (hk : K = if x.toNat ≤ a.toNat then 0 else (x.toNat - a.toNat - 1) / C.toNat + 1) :
    -- An amount above `a` with no churn per epoch fails with a division by zero.
    (C = 0 → a.toNat < x.toNat →
        placeInChurnQueue { epoch := earliest, churnLeft := left } first C x =
          .error .divisionByZero) ∧
    -- Otherwise, when the epoch or the churn reaches `2 ^ 64`, the queue fails with an overflow.
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) →
      (2 ^ 64 ≤ e0.toNat + K ∨ 2 ^ 64 ≤ a.toNat + K * C.toNat) →
        placeInChurnQueue { epoch := earliest, churnLeft := left } first C x = .error .overflow) ∧
    -- Otherwise, when both fit, the queue gives an epoch and a churn `rest` left.
    ((C ≠ 0 ∨ x.toNat ≤ a.toNat) → e0.toNat + K < 2 ^ 64 → a.toNat + K * C.toNat < 2 ^ 64 →
      ∃ epoch rest : UInt64, placeInChurnQueue { epoch := earliest, churnLeft := left } first C x =
          .ok { epoch := epoch, churnLeft := rest } ∧
        -- The epoch is `e0 + K`.
        epoch.toNat = e0.toNat + K ∧
        -- The churn left plus the amount is the churn available after the `K` added epochs.
        rest.toNat + x.toNat = a.toNat + K * C.toNat ∧
        -- When the queue adds epochs, less than one full churn is left in the last.
        (0 < K → rest.toNat < C.toNat) ∧
        -- Fewer than `K` added epochs would not cover the amount.
        (∀ j, j < K → a.toNat + j * C.toNat < x.toNat)) := by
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
      placeInChurnQueue { epoch := earliest, churnLeft := left } first churn amount =
        .error .divisionByZero :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).1

/-- The queue fails with overflow if the new epoch or the churn up to it reaches `2^64`. -/
theorem placeInChurnQueue_eq_overflow {earliest first churn left amount : UInt64} :
    -- The first open epoch is the later of the earliest open epoch and the first epoch.
    let epoch := max earliest first
    -- The churn available there is the full churn in a new epoch, and else the churn left.
    let available := if earliest < epoch then churn else left
    -- The new epoch adds the fewest epochs that hold the amount, each with one full churn.
    let added := if amount.toNat ≤ available.toNat then 0
      else (amount.toNat - available.toNat - 1) / churn.toNat + 1
    -- The churn must be nonzero, or the amount must fit the churn available.
    (churn ≠ 0 ∨ amount.toNat ≤ available.toNat) →
      -- The new epoch, or the churn available plus one full churn per added epoch, reaches `2^64`.
      (2 ^ 64 ≤ epoch.toNat + added ∨ 2 ^ 64 ≤ available.toNat + added * churn.toNat) →
      -- The queue then fails with an overflow.
      placeInChurnQueue { epoch := earliest, churnLeft := left } first churn amount =
        .error .overflow :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).2.1

/-- Without either error, the queue adds the fewest epochs that hold the amount, with its churn. -/
theorem placeInChurnQueue_eq_ok {earliest first churn left amount : UInt64} :
    -- The first open epoch is the later of the earliest open epoch and the first epoch.
    let epoch := max earliest first
    -- The churn available there is the full churn in a new epoch, and else the churn left.
    let available := if earliest < epoch then churn else left
    -- The queue adds the fewest epochs that hold the amount, each with one full churn.
    let added := if amount.toNat ≤ available.toNat then 0
      else (amount.toNat - available.toNat - 1) / churn.toNat + 1
    -- The churn up to the new epoch: the churn available plus one full churn per added epoch.
    let capacity := available.toNat + added * churn.toNat
    -- The churn is nonzero, or the amount fits the churn available.
    (churn ≠ 0 ∨ amount.toNat ≤ available.toNat) →
      -- The new epoch stays below `2 ^ 64`.
      epoch.toNat + added < 2 ^ 64 →
      -- The churn up to the new epoch stays below `2 ^ 64`.
      capacity < 2 ^ 64 →
      -- The queue then places the amount at an epoch `out` and leaves the churn `rest`.
      ∃ out rest : UInt64,
        placeInChurnQueue { epoch := earliest, churnLeft := left } first churn amount =
          .ok { epoch := out, churnLeft := rest } ∧
        -- The epoch is the first open epoch plus the added epochs.
        out.toNat = epoch.toNat + added ∧
        -- The churn left plus the amount is the churn up to the new epoch.
        rest.toNat + amount.toNat = capacity ∧
        -- Less than one full churn is left in the last added epoch.
        (0 < added → rest.toNat < churn.toNat) ∧
        -- Fewer added epochs would not cover the amount.
        ∀ j, j < added → available.toNat + j * churn.toNat < amount.toNat :=
  (placeInChurnQueue_exact_aux rfl rfl rfl).2.2

/-- The queue reads its state only through the first open epoch and the churn available there.

So it places an amount as it would from that epoch, with that churn left. -/
theorem placeInChurnQueue_normalize
    {earliestEpoch firstEpoch perEpochChurn churnLeft amount : UInt64} :
    -- A queue open at `earliestEpoch` with `churnLeft` left places the amount the same way as
    placeInChurnQueue { epoch := earliestEpoch, churnLeft } firstEpoch perEpochChurn amount =
      -- a queue open at the first open epoch, with the churn available in that epoch.
      placeInChurnQueue
          { epoch := max earliestEpoch firstEpoch
            churnLeft :=
              if earliestEpoch < max earliestEpoch firstEpoch then perEpochChurn else churnLeft }
          firstEpoch perEpochChurn amount := by
  have same : max (max earliestEpoch firstEpoch) firstEpoch = max earliestEpoch firstEpoch := by
    by_cases order : earliestEpoch ≤ firstEpoch
    · simp only [UInt64.max_def, order, ↓reduceIte, UInt64.le_refl]
    · simp only [UInt64.max_def, order, ↓reduceIte]
  simp only [placeInChurnQueue, same, UInt64.lt_irrefl, ↓reduceIte]

/-- Amounts queued in turn never move the queue back and spend one full churn per added epoch. -/
private theorem placeInChurnQueue_foldlM {firstEpoch perEpochChurn : UInt64} :
    -- The claim holds for any amounts, any start of the queue and any end of it.
    ∀ {amounts : List UInt64} {earliestEpoch churnLeft epoch left : UInt64},
      -- The open epoch at the start is no earlier than the first epoch allowed.
      firstEpoch ≤ earliestEpoch →
      -- The amounts, queued in turn, end at `epoch` with the churn `left`.
      amounts.foldlM (fun (queue : ChurnQueue) amount =>
          placeInChurnQueue queue firstEpoch perEpochChurn amount)
        { epoch := earliestEpoch, churnLeft := churnLeft } =
          .ok { epoch := epoch, churnLeft := left } →
      -- The queue never moves back.
      earliestEpoch ≤ epoch ∧
        -- The churn left plus the amounts is the start churn plus a full churn per added epoch.
        left.toNat + (amounts.map UInt64.toNat).sum =
          churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat
  | [], earliestEpoch, churnLeft, epoch, left, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, ChurnQueue.mk.injEq] at computed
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
    UInt64} {amounts : List UInt64}
    -- The queue is open no earlier than the first epoch.
    (first : firstEpoch ≤ earliestEpoch)
    -- The amounts, queued in turn, end at the epoch `epoch` with the churn `left` left.
    (computed : amounts.foldlM (fun (queue : ChurnQueue) amount =>
        placeInChurnQueue queue firstEpoch perEpochChurn amount)
      { epoch := earliestEpoch, churnLeft := churnLeft } =
        .ok { epoch := epoch, churnLeft := left }) :
    -- That epoch is no earlier than the open epoch at the start.
    earliestEpoch ≤ epoch :=
  (placeInChurnQueue_foldlM first computed).1

/-- Amounts queued in turn spend the churn left at the start and a full churn per epoch passed. -/
theorem placeInChurnQueue_foldlM_spend
    {firstEpoch perEpochChurn earliestEpoch churnLeft epoch left :
    UInt64} {amounts : List UInt64}
    -- The open epoch at the start is no earlier than the first epoch allowed.
    (first : firstEpoch ≤ earliestEpoch)
    -- The amounts, queued in turn, end at `epoch` with the churn `left`.
    (computed : amounts.foldlM (fun (queue : ChurnQueue) amount =>
        placeInChurnQueue queue firstEpoch perEpochChurn amount)
      { epoch := earliestEpoch, churnLeft := churnLeft } =
        .ok { epoch := epoch, churnLeft := left }) :
    -- The churn left plus the amounts is the churn at the start plus a full churn per epoch passed.
    left.toNat + (amounts.map UInt64.toNat).sum =
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat :=
  (placeInChurnQueue_foldlM first computed).2

/-- One call that places an amount in a churn queue, with its own first epoch and churn. -/
structure ChurnCall where
  /-- The first epoch that the amount may take. -/
  firstEpoch : Epoch
  /-- The churn of each epoch for this call. -/
  perEpochChurn : Gwei
  /-- The amount that the call places. -/
  amount : Gwei

/-- Calls at varying rates spend at most the starting capacity plus a cap per epoch advanced. -/
theorem placeInChurnQueue_window_le (cap : Nat) :
    -- The calls, each with its own first epoch and churn per epoch.
    ∀ (calls : List ChurnCall) (earliest available epoch left : UInt64),
      -- The churn per epoch of each call is at most `cap`.
      (∀ call ∈ calls, call.perEpochChurn.toNat ≤ cap) →
      -- The calls, queued in turn from `earliest` with `available` left, end at `epoch` and `left`.
      calls.foldlM (fun (queue : ChurnQueue) call =>
        placeInChurnQueue queue call.firstEpoch call.perEpochChurn call.amount)
          { epoch := earliest, churnLeft := available } =
          .ok { epoch := epoch, churnLeft := left } →
      -- The queue epoch never moves back.
      earliest.toNat ≤ epoch.toNat ∧
        -- The churn left plus the amounts is bounded; a later first epoch resets the queue.
        left.toNat + (calls.map fun call => call.amount.toNat).sum ≤
          -- The bound is `available` plus `cap` per epoch advanced; a reset drops unspent churn.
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
    have oneBound : remaining.toNat + call.amount.toNat ≤
        available.toNat + (middle.toNat - earliest.toNat) * cap := by
      split at spent
      · rename_i reset
        have reset := UInt64.lt_iff_toNat_lt.mp reset
        rw [UInt64.toNat_max] at reset
        have distance : middle.toNat - max earliest.toNat call.firstEpoch.toNat + 1 ≤
            middle.toNat - earliest.toNat := by omega
        rw [UInt64.toNat_max] at spent
        have product := Nat.mul_le_mul distance rate
        rw [Nat.add_mul, Nat.one_mul] at product
        omega
      · rw [UInt64.toNat_max] at spent
        have distance : middle.toNat - max earliest.toNat call.firstEpoch.toNat ≤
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
    -- The amounts, queued in turn, end at the epoch `epoch` with the churn `left` left.
    (computed : amounts.foldlM (fun (queue : ChurnQueue) amount =>
        placeInChurnQueue queue firstEpoch perEpochChurn amount)
      { epoch := earliestEpoch, churnLeft := churnLeft } =
        .ok { epoch := epoch, churnLeft := left }) :
    -- Their sum is at most the churn left at the start, plus a full churn per added epoch.
    (amounts.map UInt64.toNat).sum ≤
      churnLeft.toNat + (epoch.toNat - earliestEpoch.toNat) * perEpochChurn.toNat := by
  have calls := placeInChurnQueue_window_le perEpochChurn.toNat
    (amounts.map fun amount => { firstEpoch, perEpochChurn, amount }) earliestEpoch churnLeft
    epoch left (by simp) (by rw [List.foldlM_map]; exact computed)
  simp only [List.map_map, Function.comp_def] at calls
  have same : (amounts.map fun amount => amount.toNat) = amounts.map UInt64.toNat := rfl
  have spent := calls.2
  rw [same] at spent
  omega

/-- Two epoch counts that each hold an amount, and are each the fewest to do so, are equal. -/
private theorem placeInChurnQueue_count_unique {x a C k k' : Nat}
    (covers : x ≤ a + k * C) (least : ∀ j, j < k → a + j * C < x)
    (covers' : x ≤ a + k' * C) (least' : ∀ j, j < k' → a + j * C < x) : k = k' := by
  rcases Nat.lt_trichotomy k k' with fewer | same | more
  · have := least' k fewer
    omega
  · exact same
  · have := least k' more
    omega

/-- A larger amount needs at least as many added epochs. -/
private theorem placeInChurnQueue_count_mono {A C : Nat} {K : Nat → Nat}
    (count : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C + 1) {x y : Nat} (le : x ≤ y) :
    K x ≤ K y := by
  rw [count x, count y]
  by_cases fits : x ≤ A
  · simp only [fits, ↓reduceIte]
    omega
  · have fits' : ¬ y ≤ A := by omega
    simp only [fits, fits', ↓reduceIte]
    have := Nat.div_le_div_right (c := C) (show x - A - 1 ≤ y - A - 1 by omega)
    omega

/-- The epochs added for a sum are those for its first part, then those for the second.

The second part starts from the churn that the first leaves. -/
private theorem placeInChurnQueue_count_add {A C S b : Nat} {K : Nat → Nat}
    (count : ∀ x, K x = if x ≤ A then 0 else (x - A - 1) / C + 1)
    (cov : S ≤ A + K S * C) (nonzero : C ≠ 0 ∨ b ≤ A + K S * C - S) :
    K (S + b) =
      K S + (if b ≤ A + K S * C - S then 0 else (b - (A + K S * C - S) - 1) / C + 1) := by
  generalize leftEq : A + K S * C - S = L at nonzero ⊢
  generalize secondEq : (if b ≤ L then 0 else (b - L - 1) / C + 1) = k2
  by_cases zero : C = 0
  · subst zero
    have small : S ≤ A := by simpa using cov
    have none : K S = 0 := by simp only [count S, small, ↓reduceIte]
    have fits : b ≤ L := by
      rcases nonzero with h | h
      · exact absurd rfl h
      · exact h
    have none2 : k2 = 0 := by simp only [← secondEq, fits, ↓reduceIte]
    have sumFits : S + b ≤ A := by
      rw [none] at leftEq
      omega
    simp only [count (S + b), sumFits, ↓reduceIte, none, none2, Nat.add_zero]
  · obtain ⟨c1, -, c3⟩ := placeInChurnQueue_cover (count S) (Or.inl zero)
    obtain ⟨d1, -, d3⟩ := placeInChurnQueue_cover secondEq.symm (Or.inl zero)
    obtain ⟨e1, -, e3⟩ := placeInChurnQueue_cover (count (S + b)) (Or.inl zero)
    apply placeInChurnQueue_count_unique e1 e3
    · rw [Nat.add_mul]
      omega
    · intro j hj
      -- A smaller count fails either the first amount or the amount added after it.
      by_cases early : j < K S
      · have := c3 j early
        omega
      · have hi := d3 (j - K S) (by omega)
        have split : j * C = K S * C + (j - K S) * C := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega

/-- A churn of 64 bits is zero exactly when its value is. -/
private theorem toNat_ne_zero_iff {churn : UInt64} : churn.toNat ≠ 0 ↔ churn ≠ 0 :=
  ⟨fun nonzero zero => nonzero (by rw [zero]; rfl),
    fun nonzero zero => nonzero (UInt64.toNat_inj.mp (zero.trans UInt64.toNat_zero.symm))⟩

/-- If the queue places a sum, it places the first part, then the second where the first left.

Both ways end at the same epoch, with the same churn left.

The sum must stay below `2^64`. -/
theorem placeInChurnQueue_split_of_add {earliest first churn left x y out rest : UInt64}
    -- The sum of the two amounts is below `2^64`.
    (small : x.toNat + y.toNat < 2 ^ 64)
    -- The queue places the sum at the epoch `out` and leaves the churn `rest`.
    (placed : placeInChurnQueue { epoch := earliest, churnLeft := left } first churn (x + y) =
        .ok { epoch := out, churnLeft := rest }) :
    -- The queue places `x` at some epoch, with some churn left.
    ∃ epoch remaining : UInt64,
      placeInChurnQueue { epoch := earliest, churnLeft := left } first churn x =
          .ok { epoch := epoch, churnLeft := remaining } ∧
        -- From there it places `y` at the same epoch `out`, with the same churn `rest` left.
        placeInChurnQueue { epoch := epoch, churnLeft := remaining } first churn y =
            .ok { epoch := out, churnLeft := rest } := by
  have sum : (x + y).toNat = x.toNat + y.toNat := toNat_add_of_lt small
  obtain ⟨e0, openEq⟩ : ∃ e0, max earliest first = e0 := ⟨_, rfl⟩
  obtain ⟨a, availableEq⟩ : ∃ a,
      (if earliest < max earliest first then churn else left) = a := ⟨_, rfl⟩
  -- The epochs that the queue adds above the churn available, for each amount.
  obtain ⟨K, count⟩ : ∃ K : Nat → Nat, ∀ v,
      K v = if v ≤ a.toNat then 0 else (v - a.toNat - 1) / churn.toNat + 1 := ⟨_, fun _ => rfl⟩
  -- The sum is placed without error, so its conditions hold.
  obtain ⟨sumZero, sumOver, sumOk⟩ := placeInChurnQueue_exact_aux (x := x + y)
    (K := K (x + y).toNat) openEq availableEq (count _)
  rw [sum] at sumZero sumOver sumOk
  have sumNonzero : churn ≠ 0 ∨ x.toNat + y.toNat ≤ a.toNat := by
    by_cases zero : churn = 0
    · by_cases fits : x.toNat + y.toNat ≤ a.toNat
      · exact .inr fits
      · rw [sumZero zero (by omega)] at placed
        cases placed
    · exact .inl zero
  have sumFits : e0.toNat + K (x.toNat + y.toNat) < 2 ^ 64 ∧
      a.toNat + K (x.toNat + y.toNat) * churn.toNat < 2 ^ 64 := by
    by_cases over : 2 ^ 64 ≤ e0.toNat + K (x.toNat + y.toNat) ∨
        2 ^ 64 ≤ a.toNat + K (x.toNat + y.toNat) * churn.toNat
    · rw [sumOver sumNonzero over] at placed
      cases placed
    · omega
  obtain ⟨out', rest', sumPlaced, outValue, restValue, -, -⟩ :=
    sumOk sumNonzero sumFits.1 sumFits.2
  obtain ⟨rfl, rfl⟩ := ChurnQueue.mk.inj (Except.ok.inj (sumPlaced.symm.trans placed))
  -- The first part needs no more epochs than the sum, so it is placed too.
  have fewer := placeInChurnQueue_count_mono count (Nat.le_add_right x.toNat y.toNat)
  have fewerChurn := Nat.mul_le_mul_right churn.toNat fewer
  have firstNonzero : churn ≠ 0 ∨ x.toNat ≤ a.toNat := by
    rcases sumNonzero with h | h
    · exact .inl h
    · exact .inr (by omega)
  obtain ⟨-, -, firstOk⟩ := placeInChurnQueue_exact_aux (x := x) (K := K x.toNat)
    openEq availableEq (count _)
  obtain ⟨e1, l1, firstPlaced, e1Value, l1Value, -, -⟩ :=
    firstOk firstNonzero (by omega) (by omega)
  refine ⟨e1, l1, firstPlaced, ?_⟩
  -- The second part starts at the epoch of the first, which is already open.
  have later : first.toNat ≤ e1.toNat := by
    rw [e1Value, ← openEq, UInt64.toNat_max]
    omega
  have secondOpen : max e1 first = e1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  have secondAvailable : (if e1 < max e1 first then churn else l1) = l1 := by
    simp only [secondOpen, UInt64.lt_irrefl, ↓reduceIte]
  obtain ⟨-, -, secondOk⟩ := placeInChurnQueue_exact_aux (x := y) secondOpen secondAvailable rfl
  generalize secondCount :
    (if y.toNat ≤ l1.toNat then 0 else (y.toNat - l1.toNat - 1) / churn.toNat + 1) = k2
    at secondOk
  -- The churn that the first part leaves.
  have leftValue : l1.toNat = a.toNat + K x.toNat * churn.toNat - x.toNat := by omega
  have covers : x.toNat ≤ a.toNat + K x.toNat * churn.toNat := by omega
  have secondNonzero : churn.toNat ≠ 0 ∨ y.toNat ≤ l1.toNat := by
    by_cases zero : churn = 0
    · right
      have fits : x.toNat + y.toNat ≤ a.toNat := by
        rcases sumNonzero with h | h
        · exact absurd zero h
        · exact h
      have none : K x.toNat = 0 := by simp only [count, show x.toNat ≤ a.toNat by omega,
        ↓reduceIte]
      rw [leftValue, none]
      omega
    · exact .inl (toNat_ne_zero_iff.mpr zero)
  have added := placeInChurnQueue_count_add count covers (by rw [← leftValue]; exact secondNonzero)
  rw [← leftValue, secondCount] at added
  rw [added] at sumFits outValue restValue
  rw [Nat.add_mul] at sumFits restValue
  obtain ⟨e2, l2, secondPlaced, e2Value, l2Value, -, -⟩ := secondOk
    (secondNonzero.imp toNat_ne_zero_iff.mp id) (by omega) (by omega)
  rw [secondPlaced]
  have sameEpoch : e2 = out' := UInt64.toNat_inj.mp (by omega)
  have sameLeft : l2 = rest' := UInt64.toNat_inj.mp (by omega)
  rw [sameEpoch, sameLeft]

/-- If the queue places a sum of amounts and one more, placing them in turn gives that result. -/
theorem placeInChurnQueue_foldlM_of_add {first churn : UInt64} :
    -- The claim holds for any amounts, any start of the queue and any result `placed`.
    ∀ {amounts : List UInt64} {earliest left amount : UInt64} {placed : ChurnQueue},
      -- The sum of the amounts and `amount` is less than `2^64`.
      (amounts.map UInt64.toNat).sum + amount.toNat < 2 ^ 64 →
      -- Placing that sum at once, from `earliest` with the churn `left`, gives `placed`.
      placeInChurnQueue { epoch := earliest, churnLeft := left } first churn
          (UInt64.ofNat ((amounts.map UInt64.toNat).sum + amount.toNat)) = .ok placed →
      -- Placing the amounts in turn from the same start, then `amount`, also gives `placed`.
      (amounts.foldlM (fun (queue : ChurnQueue) amount =>
          placeInChurnQueue queue first churn amount)
          { epoch := earliest, churnLeft := left } >>= fun queue =>
        placeInChurnQueue queue first churn amount) = .ok placed
  | [], earliest, left, amount, placed, _, computed => by
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, UInt64.ofNat_toNat] at computed
    exact computed
  | x :: rest, earliest, left, amount, ⟨out, remaining⟩, small, computed => by
    simp only [List.map_cons, List.sum_cons] at small computed
    have restSmall : (rest.map UInt64.toNat).sum + amount.toNat < 2 ^ 64 := by omega
    have restValue := UInt64.toNat_ofNat_of_lt' restSmall
    -- One amount of the sum is the first amount plus one amount of the rest.
    have split : UInt64.ofNat (x.toNat + (rest.map UInt64.toNat).sum + amount.toNat) =
        x + UInt64.ofNat ((rest.map UInt64.toNat).sum + amount.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat_of_lt' (by omega), toNat_add_of_lt (by omega), restValue]
      omega
    rw [split] at computed
    obtain ⟨epoch, churnLeft, firstPlaced, restPlaced⟩ :=
      placeInChurnQueue_split_of_add (by rw [restValue]; omega) computed
    rw [List.foldlM_cons, firstPlaced]
    exact placeInChurnQueue_foldlM_of_add restSmall restPlaced

/-- Amounts queued from an open epoch leave less than one churn once the epoch has moved.

It needs the same at the start: the epoch is the starting one, or less than one churn is left. -/
private theorem placeInChurnQueue_foldlM_moved {first churn start : UInt64} :
    -- The queue is open no earlier than the first epoch.
    ∀ {amounts : List UInt64} {earliest left epoch rest : UInt64}, first ≤ earliest →
      -- It is at the starting epoch, or less than one churn is left.
      (earliest = start ∨ left.toNat < churn.toNat) →
      -- The amounts, queued in turn, end at the epoch `epoch` with the churn `rest` left.
      amounts.foldlM (fun (queue : ChurnQueue) amount =>
          placeInChurnQueue queue first churn amount)
        { epoch := earliest, churnLeft := left } =
        .ok { epoch := epoch, churnLeft := rest } →
      -- That end is at the starting epoch, or less than one churn is left.
      epoch = start ∨ rest.toNat < churn.toNat
  | [], earliest, left, epoch, rest, _, before, computed => by
    obtain ⟨rfl, rfl⟩ := ChurnQueue.mk.inj (Except.ok.inj computed)
    exact before
  | amount :: amounts, earliest, left, epoch, rest, opened, before, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, middleLeft⟩, step, folded⟩ := computed
    have openEq : max earliest first = earliest := by
      rw [UInt64.max_def]
      split
      · exact UInt64.le_antisymm opened ‹_›
      · rfl
    obtain ⟨placed, spent, moved⟩ := placeInChurnQueue_spend step
    rw [openEq] at placed spent moved
    simp only [UInt64.lt_irrefl, ↓reduceIte] at spent
    apply placeInChurnQueue_foldlM_moved (UInt64.le_trans opened placed) ?_ folded
    rcases moved with same | below
    · subst same
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
      rcases before with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr below

/-- Amounts queued in turn end where one amount of their sum would, in unbounded arithmetic. -/
theorem placeInChurnQueue_foldlM_eq_count {earliest first churn left epoch rest : UInt64}
    {amounts : List UInt64}
    -- At least one amount is queued.
    (nonempty : amounts ≠ [])
    -- The amounts, queued in turn, end at `epoch` with the churn `rest`.
    (computed : amounts.foldlM (fun (queue : ChurnQueue) amount =>
        placeInChurnQueue queue first churn amount)
      { epoch := earliest, churnLeft := left } =
      .ok { epoch := epoch, churnLeft := rest }) :
    -- The first open epoch is the later of the earliest open epoch and the first epoch.
    let start := max earliest first
    -- The churn available there is the full churn in a new epoch, and else the churn left.
    let available := if earliest < start then churn else left
    -- The sum of the amounts.
    let total := (amounts.map UInt64.toNat).sum
    -- The queue adds the fewest epochs that hold the sum, each with one full churn.
    let added := if total ≤ available.toNat then 0
      else (total - available.toNat - 1) / churn.toNat + 1
    -- The last epoch is the first open epoch plus the added epochs.
    epoch.toNat = start.toNat + added ∧
      -- The churn left plus the sum is the churn up to the last epoch.
      rest.toNat + total = available.toNat + added * churn.toNat := by
  intro start available total added
  -- The first amount reads the queue only through its open epoch and the churn available there.
  have normalized : amounts.foldlM (fun (queue : ChurnQueue) amount =>
      placeInChurnQueue queue first churn amount)
      { epoch := start, churnLeft := available } =
        .ok { epoch := epoch, churnLeft := rest } := by
    obtain ⟨amount, amounts, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    rw [List.foldlM_cons] at computed ⊢
    rw [placeInChurnQueue_normalize] at computed
    exact computed
  have opened : first ≤ start := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    omega
  have later := UInt64.le_iff_toNat_le.mp (placeInChurnQueue_foldlM_epoch opened normalized)
  have spent : rest.toNat + total =
      available.toNat + (epoch.toNat - start.toNat) * churn.toNat :=
    placeInChurnQueue_foldlM_spend opened normalized
  have moved := placeInChurnQueue_foldlM_moved opened (.inl rfl) normalized
  generalize epochsEq : epoch.toNat - start.toNat = epochs at spent
  have nonzero : churn.toNat ≠ 0 ∨ total ≤ available.toNat := by
    by_cases zero : churn.toNat = 0
    · right
      rw [zero, Nat.mul_zero, Nat.add_zero] at spent
      omega
    · exact .inl zero
  obtain ⟨covers, -, least⟩ := placeInChurnQueue_cover (x := total) (a := available.toNat)
    (C := churn.toNat) (K := added) rfl nonzero
  -- The queue moved past exactly the fewest epochs that hold the sum.
  have sameCount : epochs = added := by
    apply placeInChurnQueue_count_unique (x := total) (a := available.toNat) (C := churn.toNat)
      (by omega) ?_ covers least
    intro j fewer
    rcases moved with same | below
    · rw [same] at epochsEq
      omega
    · have scaled := Nat.mul_le_mul_right churn.toNat (show j + 1 ≤ epochs by omega)
      rw [Nat.add_mul, Nat.one_mul] at scaled
      omega
  subst sameCount
  exact ⟨by omega, spent⟩

/-- Rounding down to whole increments succeeds exactly when the increment is not zero.

It then takes off the remainder by the increment. -/
theorem roundToIncrement_ok_iff {amount rounded : Gwei} :
    roundToIncrement preset amount = .ok rounded ↔
      preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
        amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT = rounded := by
  simp only [roundToIncrement, bind_ok_iff, modChecked_ok_iff_mod_eq, pure, Except.pure,
    Except.ok.injEq, and_assoc, exists_eq_left', exists_and_left]

/-- Rounding down to whole increments fails exactly when the increment is zero.

Its only error is division by zero. -/
theorem roundToIncrement_error_iff {amount : Gwei} {fault : ArithError} :
    roundToIncrement preset amount = .error fault ↔
      fault = .divisionByZero ∧ preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  simp only [roundToIncrement, bind_eq_error_iff, modChecked_error_iff, pure, Except.pure,
    reduceCtorEq, and_false, exists_false, or_false]

/-- A step that starts with the total active balance divides by zero exactly when the rest does.

The total itself never divides by zero. -/
private theorem bind_total_eq_divisionByZero_iff {α : Type} {state : BeaconState preset fork}
    {step : Gwei → Except AccessorError α} :
    getTotalActiveBalance state >>= step = .error (.arith .divisionByZero) ↔
      ∃ total, getTotalActiveBalance state = .ok total ∧
        step total = .error (.arith .divisionByZero) := by
  refine bind_eq_error_iff.trans (or_iff_right fun failed => ?_)
  rcases getTotalActiveBalance_eq_error_iff.mp failed with ⟨-, other⟩ | ⟨-, -, other⟩ <;>
    cases other

/-- A rounded share of a total divides by zero exactly at a zero quotient or increment. -/
private theorem share_eq_divisionByZero_iff {total quotient : Gwei} {raise : Gwei → Gwei} :
    liftArith (do roundToIncrement preset (raise (← divChecked total quotient))) =
        .error (.arith .divisionByZero) ↔
      quotient = 0 ∨ preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  by_cases zero : quotient = 0 <;> by_cases increment : preset.EFFECTIVE_BALANCE_INCREMENT = 0 <;>
    simp [zero, increment, roundToIncrement, divChecked, modChecked, liftArith, bind, Except.bind,
      Except.mapError, pure, Except.pure]

/-- From Electra, the epoch churn succeeds exactly with a total, a nonzero quotient and a rounding.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getBalanceChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getBalanceChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT ≠ 0 ∧
        roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / config.CHURN_LIMIT_QUOTIENT)) = .ok churn := by
  simp only [getBalanceChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff,
    divChecked_ok_iff_div_eq, and_assoc, exists_and_left, exists_eq_left']

/-- From Electra, the churn of the epoch divides by zero exactly at a zero quotient or increment.

The total active balance must compute first, since a total that fails gives its own error. -/
theorem getBalanceChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork} :
    getBalanceChurnLimit config state = .error (.arith .divisionByZero) ↔
      (∃ total, getTotalActiveBalance state = .ok total) ∧
        (config.CHURN_LIMIT_QUOTIENT = 0 ∨ preset.EFFECTIVE_BALANCE_INCREMENT = 0) := by
  rw [getBalanceChurnLimit, bind_total_eq_divisionByZero_iff]
  simp only [share_eq_divisionByZero_iff, exists_and_right]

/-- From Gloas, the churn of exits succeeds exactly with a total, a nonzero quotient and a rounding.

It is then the share of the total, raised to the least churn and rounded down to an increment. -/
theorem getExitChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getExitChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0 ∧
        roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / config.CHURN_LIMIT_QUOTIENT_GLOAS)) = .ok churn := by
  simp only [getExitChurnLimit, liftArith, bind_ok_iff, mapError_ok_iff, divChecked_ok_iff_div_eq,
    and_assoc, exists_and_left, exists_eq_left']

/-- From Gloas, the churn of exits divides by zero exactly at a zero quotient or increment.

The total active balance must compute first, since a total that fails gives its own error. -/
theorem getExitChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork} :
    getExitChurnLimit config state = .error (.arith .divisionByZero) ↔
      (∃ total, getTotalActiveBalance state = .ok total) ∧
        (config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 ∨ preset.EFFECTIVE_BALANCE_INCREMENT = 0) := by
  rw [getExitChurnLimit, bind_total_eq_divisionByZero_iff]
  simp only [share_eq_divisionByZero_iff, exists_and_right]

/-- From Gloas, consolidation churn succeeds exactly with a total, a nonzero quotient, a rounding.

It is then the share of the total, rounded down to an increment. -/
theorem getConsolidationChurnLimit_ok_iff_of_gloas {config : Config}
    {state : BeaconState preset fork} {churn : Gwei} (gloas : .glamsterdam ≤ fork) :
    getConsolidationChurnLimit config state = .ok churn ↔ ∃ total,
      getTotalActiveBalance state = .ok total ∧ config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0 ∧
        roundToIncrement preset (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT) =
          .ok churn := by
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, liftArith, bind_ok_iff, mapError_ok_iff,
    divChecked_ok_iff_div_eq, and_assoc, exists_and_left, exists_eq_left']

/-- The churn of consolidations divides by zero exactly at a zero quotient or increment.

From Gloas the quotient is that of consolidations, and in Electra that of the whole churn.

The total active balance must compute first, since a total that fails gives its own error. -/
theorem getConsolidationChurnLimit_eq_error_iff {config : Config}
    {state : BeaconState preset fork} :
    getConsolidationChurnLimit config state = .error (.arith .divisionByZero) ↔
      (∃ total, getTotalActiveBalance state = .ok total) ∧
        ((if .glamsterdam ≤ fork then config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT
          else config.CHURN_LIMIT_QUOTIENT) = 0 ∨ preset.EFFECTIVE_BALANCE_INCREMENT = 0) := by
  unfold getConsolidationChurnLimit
  split
  · -- From Gloas the share is rounded as it is, with no least churn.
    rw [bind_total_eq_divisionByZero_iff, ← exists_and_right]
    exact exists_congr fun _ => and_congr_right fun _ => share_eq_divisionByZero_iff (raise := id)
  · -- In Electra the first step is the whole churn, and the second reads it again.
    rw [← getBalanceChurnLimit_eq_error_iff]
    unfold getActivationExitChurnLimit
    cases getBalanceChurnLimit config state <;> simp [bind, Except.bind, pure, Except.pure]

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
  obtain ⟨_, _, _, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
  obtain ⟨-, rfl⟩ := roundToIncrement_ok_iff.mp rounded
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

/-- A churn of deposits that succeeds rounds down to an increment that is not 0. -/
theorem increment_ne_zero_of_depositChurnLimitAtFork {config : Config}
    {state : BeaconState preset fork} {churn : Gwei}
    (computed : depositChurnLimitAtFork config state = .ok churn) :
    preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
  unfold depositChurnLimitAtFork at computed
  split at computed
  · simp only [getActivationChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, exitOk, -⟩ := computed
    obtain ⟨_, -, -, rounded⟩ := getExitChurnLimit_ok_iff.mp exitOk
    exact (roundToIncrement_ok_iff.mp rounded).1
  · simp only [getActivationExitChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    obtain ⟨_, -, -, rounded⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    exact (roundToIncrement_ok_iff.mp rounded).1

/-- A churn of consolidations that succeeds rounds down to an increment that is not 0. -/
theorem increment_ne_zero_of_getConsolidationChurnLimit {config : Config}
    {state : BeaconState preset fork} {churn : Gwei}
    (computed : getConsolidationChurnLimit config state = .ok churn) :
    preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨_, -, -, rounded⟩ := (getConsolidationChurnLimit_ok_iff_of_gloas gloas).mp computed
    exact (roundToIncrement_ok_iff.mp rounded).1
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    obtain ⟨_, -, -, rounded⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    exact (roundToIncrement_ok_iff.mp rounded).1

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
  placed : placeInChurnQueue
      { epoch := state.earliestExitEpoch electra
        churnLeft := state.exitBalanceToConsume electra }
      firstEpoch perEpochChurn exitBalance = .ok { epoch := epoch, churnLeft := left }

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

/-- From Electra: once the first epoch and the churn are read, an exit follows its queue. -/
theorem computeExitEpochAndUpdateChurn_eq_queue {config : Config}
    {state : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {amount churn : Gwei} {first : Epoch}
    -- The first epoch `first` is the current epoch plus one plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn) :
    -- The exit gives what its queue gives, and an error of the queue becomes an arithmetic one.
    computeExitEpochAndUpdateChurn config state electra amount =
      -- The queue starts from its earliest epoch and its churn left, with `first` and `churn`.
      liftArith ((placeInChurnQueue
          { epoch := state.earliestExitEpoch electra
            churnLeft := state.exitBalanceToConsume electra }
          first churn amount).map fun queue =>
          -- A success records the epoch and the churn left in the state, and returns the epoch.
          ({ state with exitBalanceToConsume := fun _ => queue.churnLeft
                        earliestExitEpoch := fun _ => queue.epoch }, queue.epoch)) := by
  cases placed : placeInChurnQueue
      { epoch := state.earliestExitEpoch electra
        churnLeft := state.exitBalanceToConsume electra }
      first churn amount with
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
  placed : placeInChurnQueue
      { epoch := state.earliestConsolidationEpoch electra
        churnLeft := state.consolidationBalanceToConsume electra }
      firstEpoch perEpochChurn consolidationBalance =
        .ok { epoch := epoch, churnLeft := left }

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

/-- From Electra: once the first epoch and the churn are read, a consolidation follows its queue. -/
theorem computeConsolidationEpochAndUpdateChurn_eq_queue {config : Config}
    {state : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {amount churn : Gwei} {first : Epoch}
    -- The first epoch `first` is the current epoch plus one plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of consolidations per epoch is `churn`.
    (churnOk : getConsolidationChurnLimit config state = .ok churn) :
    -- The consolidation gives what its queue gives, and an error becomes an arithmetic one.
    computeConsolidationEpochAndUpdateChurn config state electra amount =
      -- The queue starts from its earliest epoch and its churn left, with `first` and `churn`.
      liftArith ((placeInChurnQueue
          { epoch := state.earliestConsolidationEpoch electra
            churnLeft := state.consolidationBalanceToConsume electra }
          first churn amount).map fun queue =>
          -- A success records the epoch and the churn left in the state, and returns the epoch.
          ({ state with consolidationBalanceToConsume := fun _ => queue.churnLeft
                        earliestConsolidationEpoch := fun _ => queue.epoch }, queue.epoch)) := by
  cases placed : placeInChurnQueue
      { epoch := state.earliestConsolidationEpoch electra
        churnLeft := state.consolidationBalanceToConsume electra }
      first churn amount with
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
theorem toNat_roundToIncrement {amount value : Gwei}
    (rounded : roundToIncrement preset amount = .ok value) :
    value.toNat = amount.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  rw [← (roundToIncrement_ok_iff.mp rounded).2, Base.Uint64.toNat_sub_mod]

/-- The exit churn reads the state only through its total active balance. -/
theorem exitChurnLimitAtFork_congr {config : Config} {state other : BeaconState preset fork}
    (total : getTotalActiveBalance other = getTotalActiveBalance state) :
    exitChurnLimitAtFork config other = exitChurnLimitAtFork config state := by
  simp only [exitChurnLimitAtFork, getExitChurnLimit, getActivationExitChurnLimit,
    getBalanceChurnLimit, total]

/-- The deposit churn reads the state only through its total active balance. -/
theorem depositChurnLimitAtFork_congr {config : Config} {state other : BeaconState preset fork}
    (total : getTotalActiveBalance other = getTotalActiveBalance state) :
    depositChurnLimitAtFork config other = depositChurnLimitAtFork config state := by
  simp only [depositChurnLimitAtFork, getActivationChurnLimit, getExitChurnLimit,
    getActivationExitChurnLimit, getBalanceChurnLimit, total]

/-- The consolidation churn reads the state only through its total active balance. -/
theorem getConsolidationChurnLimit_congr {config : Config} {state other : BeaconState preset fork}
    (total : getTotalActiveBalance other = getTotalActiveBalance state) :
    getConsolidationChurnLimit config other = getConsolidationChurnLimit config state := by
  simp only [getConsolidationChurnLimit, getActivationExitChurnLimit, getBalanceChurnLimit, total]

/-- From Gloas, a ceiling on the total active balance bounds the exit churn of a state. -/
theorem exitChurnLimitAtFork_le_of_total {config : Config} {s : BeaconState preset fork}
    -- The fork is Gloas or later, so exits have their own churn (EIP-8061).
    (gloas : .glamsterdam ≤ fork)
    -- The churn `rate` and the ceiling `wide`.
    {rate : Gwei} (wide : Nat)
    -- Each total active balance of the state is at most `wide`.
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    -- The exit churn of the state is `rate`.
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    -- The rate is at most the exit churn of EIP-8061 at `wide`, first raised to the least churn.
    rate.toNat ≤ max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) -
      -- The bound is that churn less its remainder modulo the increment, so within the envelope.
      max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (wide / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  simp only [exitChurnLimitAtFork, gloas, ↓reduceIte] at computed
  obtain ⟨total, read, -, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [toNat_roundToIncrement rounded, UInt64.toNat_max, UInt64.toNat_div]
  have share :=
    Nat.div_le_div_right (c := config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) (band total read)
  exact Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat (by omega)

/-- A share of a total, raised to the least churn and rounded down to an increment, is bounded. -/
theorem roundToIncrement_share_bounds {config : Config} {total quotient churn : Gwei}
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The rounded share is `churn`, so the increment is not zero.
    (rounded : roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (total / quotient)) = .ok churn) :
    -- It is then at least one increment.
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ churn.toNat ∧
      -- It is at most the least churn plus the total.
      churn.toNat ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + total.toNat := by
  rw [toNat_roundToIncrement rounded, UInt64.toNat_max, UInt64.toNat_div]
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => (roundToIncrement_ok_iff.mp rounded).1
      (UInt64.toNat_inj.mp zero)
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


/-- When the open epoch is at least the floor, `max` keeps the open epoch. -/
private theorem max_eq_left_of_le {earliest first : UInt64} (hfirst : first ≤ earliest) :
    max earliest first = earliest := by
  rw [UInt64.max_def]
  split
  · rename_i hle
    exact UInt64.le_antisymm hfirst hle
  · rfl

/-- One successful reservation advances the epoch by at most `(2^64 - 1 - left) / churn`. -/
private theorem placeInChurnQueue_advance_bound
    {earliest left first churn amount nextEpoch nextLeft : UInt64}
    (hfirst : first ≤ earliest) (hchurn : 0 < churn.toNat)
    (run : placeInChurnQueue { epoch := earliest, churnLeft := left } first churn amount =
      .ok { epoch := nextEpoch, churnLeft := nextLeft }) :
    earliest ≤ nextEpoch ∧
      nextEpoch.toNat - earliest.toNat ≤ (2 ^ 64 - 1 - left.toNat) / churn.toNat := by
  have pos : churn ≠ 0 := by intro h; subst churn; contradiction
  have good := placeInChurnQueue_eq_ok (earliest := earliest) (first := first) (left := left)
    (amount := amount) (churn := churn)
  have bad := placeInChurnQueue_eq_overflow (earliest := earliest) (first := first) (left := left)
    (amount := amount) (churn := churn)
  simp only [max_eq_left_of_le hfirst, UInt64.lt_irrefl, ↓reduceIte] at good bad
  let k :=
    if amount.toNat ≤ left.toNat then 0 else (amount.toNat - left.toNat - 1) / churn.toNat + 1
  have safe : ¬ (2 ^ 64 ≤ earliest.toNat + k ∨ 2 ^ 64 ≤ left.toNat + k * churn.toNat) := by
    intro h
    have fail := bad (.inl pos) h
    rw [run] at fail
    contradiction
  obtain ⟨u, v, hu, he, _⟩ := good (.inl pos) (by change earliest.toNat + k < _; omega)
    (by change left.toNat + k * churn.toNat < _; omega)
  rw [run] at hu
  cases hu
  change nextEpoch.toNat = earliest.toNat + k at he
  have le : k ≤ (2 ^ 64 - 1 - left.toNat) / churn.toNat :=
    (Nat.le_div_iff_mul_le hchurn).2 (by omega)
  exact ⟨UInt64.le_iff_toNat_le.mpr (he.symm ▸ Nat.le_add_right _ _),
    by rw [he, Nat.add_sub_cancel_left]; exact le⟩

/-- A batch of reservations advances the epoch by at most `xs.length * ((2^64 - 1) / churn)`. -/
private theorem placeInChurnQueue_batch_advance_bound
    {earliest left first churn nextEpoch nextLeft : UInt64}
    (hfirst : first ≤ earliest) (hchurn : 0 < churn.toNat) (xs : List UInt64)
    (run : xs.foldlM (fun q x => placeInChurnQueue q first churn x)
      { epoch := earliest, churnLeft := left } =
        .ok { epoch := nextEpoch, churnLeft := nextLeft }) :
    nextEpoch.toNat ≤ earliest.toNat + xs.length * ((2 ^ 64 - 1) / churn.toNat) := by
  induction xs generalizing earliest left with
  | nil =>
    change Except.ok _ = _ at run
    cases run
    simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    cases h : placeInChurnQueue { epoch := earliest, churnLeft := left } first churn x with
    | error err => rw [h] at run; contradiction
    | ok q =>
      obtain ⟨u, v⟩ := q
      rw [h] at run
      obtain ⟨he, hk⟩ := placeInChurnQueue_advance_bound hfirst hchurn h
      have tail := ih (UInt64.le_trans hfirst he) (left := v) run
      have mono : (2 ^ 64 - 1 - left.toNat) / churn.toNat ≤ (2 ^ 64 - 1) / churn.toNat :=
        Nat.div_le_div_right (Nat.sub_le _ _)
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Reserve a single chunk fitting within `k` epochs without 64-bit overflow. -/
private theorem placeInChurnQueue_take_chunk {earliest left first churn : UInt64}
    -- The open epoch is at least the floor and churn is positive.
    (hfirst : first ≤ earliest) (hchurn : 0 < churn.toNat) {k total : Nat}
    -- Adding `k` epochs and `k` churn steps stays within 64 bits.
    (limit : earliest.toNat + k < 2 ^ 64) (word : left.toNat + k * churn.toNat < 2 ^ 64)
    -- The chunk fits in the remaining churn plus `k` full epochs.
    (fits : total ≤ left.toNat + k * churn.toNat) :
    -- A single reservation places `total` within `k` epochs and preserves the remaining budget.
    ∃ x nextEpoch nextLeft : UInt64, x.toNat = total ∧
      placeInChurnQueue { epoch := earliest, churnLeft := left } first churn x =
        .ok { epoch := nextEpoch, churnLeft := nextLeft } ∧
      nextEpoch.toNat ≤ earliest.toNat + k ∧
      nextLeft.toNat + total ≤ left.toNat + k * churn.toNat := by
  let x := UInt64.ofNat total
  have hx : x.toNat = total := UInt64.toNat_ofNat_of_lt' (by change total < 2 ^ 64; omega)
  let j := if x.toNat ≤ left.toNat then 0 else (x.toNat - left.toNat - 1) / churn.toNat + 1
  have small : j ≤ k := by
    unfold j
    split
    · exact Nat.zero_le _
    · exact (Nat.div_lt_iff_lt_mul hchurn).2 (by omega)
  have cost := Nat.mul_le_mul_right churn.toNat small
  have good := placeInChurnQueue_eq_ok (earliest := earliest) (first := first) (left := left)
    (amount := x) (churn := churn)
  simp only [max_eq_left_of_le hfirst, UInt64.lt_irrefl, ↓reduceIte] at good
  obtain ⟨r, b, run, he, hb, _⟩ := good (.inl (by intro h; subst churn; contradiction))
    (by change earliest.toNat + j < _; omega) (by change left.toNat + j * churn.toNat < _; omega)
  change r.toNat = earliest.toNat + j at he
  change b.toNat + x.toNat = left.toNat + j * churn.toNat at hb
  exact ⟨x, r, b, hx, run, by omega, by omega⟩

/-- Partition a feasible total demand into at most `n + 1` reservations finishing by `deadline`. -/
private theorem placeInChurnQueue_allocate {earliest left first churn deadline : UInt64}
    -- The open epoch is at least the floor and churn is positive.
    (hfirst : first ≤ earliest) (hchurn : 0 < churn.toNat) {n total k : Nat}
    -- Advancing `k` epochs stays within `deadline`.
    (hdeadline : earliest.toNat + k ≤ deadline.toNat)
    -- `k` epochs fit within the 64-bit step capacity of `n + 1` reservations.
    (budget : k ≤ (2 ^ 64 - 1 - left.toNat) / churn.toNat + n * ((2 ^ 64 - 1) / churn.toNat))
    -- The total fits in the remaining churn plus `k` full epochs.
    (fits : total ≤ left.toNat + k * churn.toNat) :
    -- Some batch of at most `n + 1` reservations sums to `total` and finishes by `deadline`.
    ∃ (xs : List UInt64) (q : ChurnQueue), xs.length ≤ n + 1 ∧
      (xs.map UInt64.toNat).sum = total ∧
      xs.foldlM (fun s x => placeInChurnQueue s first churn x)
        { epoch := earliest, churnLeft := left } = .ok q ∧ q.epoch ≤ deadline := by
  induction n generalizing earliest left total k with
  | zero =>
    let m := (2 ^ 64 - 1 - left.toNat) / churn.toNat
    have mw : left.toNat + m * churn.toNat < 2 ^ 64 := by
      have h : m * churn.toNat ≤ 2 ^ 64 - 1 - left.toNat :=
        (Nat.le_div_iff_mul_le hchurn).1 (Nat.le_refl _)
      have := left.toNat_lt
      omega
    have dl := deadline.toNat_lt
    have km : k ≤ m := by simpa only [Nat.zero_mul, Nat.add_zero] using budget
    have small := Nat.mul_le_mul_right churn.toNat km
    obtain ⟨x, r, b, hx, run, he, _⟩ :=
      placeInChurnQueue_take_chunk hfirst hchurn (by omega) (by omega) fits
    refine ⟨[x], { epoch := r, churnLeft := b }, by simp, by simp [hx], ?_,
      UInt64.le_iff_toNat_le.mpr (by change r.toNat ≤ deadline.toNat; omega)⟩
    rw [List.foldlM_cons, run]
    rfl
  | succ n ih =>
    let m := (2 ^ 64 - 1 - left.toNat) / churn.toNat
    have mw : left.toNat + m * churn.toNat < 2 ^ 64 := by
      have h : m * churn.toNat ≤ 2 ^ 64 - 1 - left.toNat :=
        (Nat.le_div_iff_mul_le hchurn).1 (Nat.le_refl _)
      have := left.toNat_lt
      omega
    have dl := deadline.toNat_lt
    by_cases h : total ≤ left.toNat + m * churn.toNat
    · have small := Nat.mul_le_mul_right churn.toNat (Nat.min_le_left k m)
      have tiny := Nat.mul_le_mul_right churn.toNat (Nat.min_le_right k m)
      have covers : total ≤ left.toNat + min k m * churn.toNat := by
        cases Nat.le_total k m with
        | inl l => rw [Nat.min_eq_left l]; exact fits
        | inr l => rw [Nat.min_eq_right l]; exact h
      obtain ⟨x, r, b, hx, run, he, _⟩ :=
        placeInChurnQueue_take_chunk hfirst hchurn (by omega) (by omega) covers
      refine ⟨[x], { epoch := r, churnLeft := b }, by simp, by simp [hx], ?_,
        UInt64.le_iff_toNat_le.mpr (by change r.toNat ≤ deadline.toNat; omega)⟩
      rw [List.foldlM_cons, run]
      rfl
    have km : m < k := by
      apply Nat.lt_of_not_le
      intro l
      exact h (Nat.le_trans fits (Nat.add_le_add_left (Nat.mul_le_mul_right churn.toNat l) _))
    let w := left.toNat + m * churn.toNat
    obtain ⟨x, r, b, hx, run, he, hb⟩ :=
      placeInChurnQueue_take_chunk hfirst hchurn (by omega) mw (Nat.le_refl w)
    have hr := (placeInChurnQueue_advance_bound hfirst hchurn run).1
    have zero : b.toNat = 0 := by omega
    have tail :
        k - m ≤ (2 ^ 64 - 1 - b.toNat) / churn.toNat + n * ((2 ^ 64 - 1) / churn.toNat) := by
      rw [zero, Nat.sub_zero]
      rw [Nat.succ_mul] at budget
      omega
    have rest : total - w ≤ b.toNat + (k - m) * churn.toNat := by
      rw [Nat.sub_mul]
      unfold w
      omega
    obtain ⟨xs, q, len, hsum, ok, last⟩ := ih (UInt64.le_trans hfirst hr) (by omega) tail rest
    refine ⟨x :: xs, q, by rw [List.length_cons]; omega, ?_, ?_, last⟩
    · rw [List.map_cons, List.sum_cons, hsum, hx]
      unfold w
      omega
    · rw [List.foldlM_cons, run]
      exact ok

/-- Characterize the total demand feasible by a deadline with at most `n + 1` reservations. -/
theorem placeInChurnQueue_batch_capacity (earliest left first churn deadline : UInt64)
    (n total : Nat)
    -- The open epoch is at least the minimum epoch floor.
    (hfirst : first ≤ earliest)
    -- The open epoch is at most the deadline.
    (hdeadline : earliest ≤ deadline)
    -- The per-epoch churn limit is positive.
    (hchurn : 0 < churn.toNat) :
    -- Some batch of at most `n + 1` reservations sums to `total` and finishes by `deadline`,
    (∃ (xs : List UInt64) (q : ChurnQueue), xs.length ≤ n + 1 ∧
      (xs.map UInt64.toNat).sum = total ∧
      xs.foldlM (fun s x => placeInChurnQueue s first churn x)
        { epoch := earliest, churnLeft := left } = .ok q ∧ q.epoch ≤ deadline) ↔
    -- exactly when `total` fits in the remaining churn plus the bounded epoch span.
    total ≤ left.toNat + min (deadline.toNat - earliest.toNat)
      ((2 ^ 64 - 1 - left.toNat) / churn.toNat + n * ((2 ^ 64 - 1) / churn.toNat)) *
        churn.toNat := by
  constructor
  · rintro ⟨xs, ⟨r, b⟩, len, hsum, run, last⟩
    change r ≤ deadline at last
    have spent := placeInChurnQueue_foldlM_spend hfirst run
    rw [hsum] at spent
    have bound : r.toNat - earliest.toNat ≤
        (2 ^ 64 - 1 - left.toNat) / churn.toNat + n * ((2 ^ 64 - 1) / churn.toNat) := by
      cases xs with
      | nil => change Except.ok _ = _ at run; cases run; simp
      | cons x xs =>
        rw [List.foldlM_cons] at run
        cases h : placeInChurnQueue { epoch := earliest, churnLeft := left } first churn x with
        | error err => rw [h] at run; contradiction
        | ok q =>
          obtain ⟨u, v⟩ := q
          rw [h] at run
          obtain ⟨he, hk⟩ := placeInChurnQueue_advance_bound hfirst hchurn h
          have tail := placeInChurnQueue_batch_advance_bound (UInt64.le_trans hfirst he) hchurn xs
            (left := v) (nextEpoch := r) (nextLeft := b) run
          rw [List.length_cons] at len
          have le := Nat.mul_le_mul_right ((2 ^ 64 - 1) / churn.toNat) (show xs.length ≤ n by omega)
          omega
    have le := Nat.mul_le_mul_right churn.toNat (Nat.le_min.mpr ⟨(Nat.sub_le_sub_right
      (UInt64.le_iff_toNat_le.mp last) earliest.toNat), bound⟩)
    omega
  · intro fits
    exact placeInChurnQueue_allocate hfirst hchurn
      (by have := UInt64.le_iff_toNat_le.mp hdeadline; omega) (Nat.min_le_right _ _) fits

end EthLib.Consensus
