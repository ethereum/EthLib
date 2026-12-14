module

public import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# Proofs: the balance spent by exit and consolidation reservations

The churn updates of exits or consolidations run in turn on one state, from Electra.

Their reservations fit the churn left at the start, plus one full churn per later epoch.

Exits end where one exit of their sum would, in unbounded arithmetic.

In a block, other writes to the registry and the pending queues come between these updates.

These theorems do not cover that interleaving, nor the change of the active set between epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

-- Project the successful state steps to the existing arithmetic queue fold.
private theorem foldlM_queue {σ : Type} {step : σ → Gwei → Except AccessorError σ}
    (queue : σ → Epoch × Gwei) (ready : σ → Prop) {first churn : UInt64}
    (projects : ∀ before amount after, ready before → step before amount = .ok after →
      ready after ∧ placeInChurnQueue (queue before).1 first churn (queue before).2 amount =
        .ok (queue after))
    {amounts : List Gwei} {before after : σ} (initial : ready before)
    (computed : amounts.foldlM step before = .ok after) :
    amounts.foldlM (fun q amount => placeInChurnQueue q.1 first churn q.2 amount) (queue before) =
      .ok (queue after) := by
  induction amounts generalizing before with
  | nil =>
    simpa only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] using
      congrArg queue (Except.ok.inj computed)
  | cons amount rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepOk, restOk⟩ := computed
    obtain ⟨kept, queueOk⟩ := projects before amount middle initial stepOk
    rw [List.foldlM_cons, queueOk]
    exact ih kept restOk

private theorem exitReservations_queue {config : Config} {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork} {amounts : List Gwei} {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    amounts.foldlM (fun q amount => placeInChurnQueue q.1 first churn q.2 amount)
      (state.earliestExitEpoch electra, state.exitBalanceToConsume electra) =
        .ok (after.earliestExitEpoch electra, after.exitBalanceToConsume electra) := by
  apply foldlM_queue (fun s => (s.earliestExitEpoch electra, s.exitBalanceToConsume electra))
    (fun s => computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first ∧
      exitChurnLimitAtFork config s = .ok churn) ?_ ⟨firstOk, churnOk⟩ computed
  intro before amount later ready stepped
  obtain ⟨⟨reserved, epoch⟩, reserveOk, rfl⟩ := map_ok_iff.mp stepped
  -- The result is a pair, so the equation is taken apart by its components.
  obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps reserveOk
  -- The run reads the first epoch and the churn of the state before, which are the ones given.
  have firstSame := Except.ok.inj (ready.1.symm.trans run.firstEpochOk)
  have churnSame := Except.ok.inj (ready.2.symm.trans run.perEpochChurnOk)
  -- The update keeps the slot and the validators of the state.
  --
  -- So the first permitted epoch and the churn stay fixed.
  exact ⟨ready, by rw [firstSame, churnSame]; exact run.placed⟩

/-- Exit reservations spend their sum, with one full churn for each later epoch of the queue.

The reserved balance plus the churn left equals the churn left at the start plus those churns.

The earliest open epoch at the start must be no earlier than the first permitted epoch. -/
theorem computeExitEpochAndUpdateChurn_foldlM_spend {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (open_ : first ≤ state.earliestExitEpoch electra)
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    (after.exitBalanceToConsume electra).toNat + (amounts.map UInt64.toNat).sum =
      (state.exitBalanceToConsume electra).toNat +
        ((after.earliestExitEpoch electra).toNat - (state.earliestExitEpoch electra).toNat) *
          churn.toNat :=
  placeInChurnQueue_foldlM_spend open_ (exitReservations_queue firstOk churnOk computed)

/-- Exits placed up to an epoch fit the churn left at the start, plus a churn per later epoch.

This also holds for an idle queue, whose earliest open epoch is before the first permitted one. -/
theorem computeExitEpochAndUpdateChurn_foldlM_le {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn horizon : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after)
    (placed : after.earliestExitEpoch electra ≤ horizon) :
    (amounts.map UInt64.toNat).sum ≤ (state.exitBalanceToConsume electra).toNat +
      (horizon.toNat - (state.earliestExitEpoch electra).toNat) * churn.toNat := by
  have budget := placeInChurnQueue_foldlM_le (exitReservations_queue firstOk churnOk computed)
  have epochs := Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp placed)
    (state.earliestExitEpoch electra).toNat
  have allowance := Nat.mul_le_mul_right churn.toNat epochs
  omega

-- Exits in turn whose queue succeeds end with the state that records the queue.
private theorem exitReservations_foldlM_of_queue {config : Config} {electra : .pectra ≤ fork}
    {first churn : UInt64} :
    ∀ {amounts : List Gwei} {state : BeaconState preset fork} {queue : Epoch × Gwei},
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first →
      exitChurnLimitAtFork config state = .ok churn →
      amounts.foldlM (fun q amount => placeInChurnQueue q.1 first churn q.2 amount)
          (state.earliestExitEpoch electra, state.exitBalanceToConsume electra) = .ok queue →
      amounts.foldlM (fun s amount =>
          Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state =
        .ok { state with exitBalanceToConsume := fun _ => queue.2
                         earliestExitEpoch := fun _ => queue.1 }
  | [], state, queue, _, _, computed => by
    cases Except.ok.inj computed
    rfl
  | amount :: amounts, state, queue, firstOk, churnOk, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨epoch, left⟩, placed, folded⟩ := computed
    rw [List.foldlM_cons, computeExitEpochAndUpdateChurn_eq_queue firstOk churnOk, placed]
    -- The update keeps the slot and the validators, so the first epoch and the churn stay fixed.
    exact exitReservations_foldlM_of_queue (state := { state with
      exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch })
      firstOk churnOk folded

/-- From Electra: exits run in turn on one state end where one exit of their sum would.

The arithmetic is unbounded, so this holds even where one exit of the sum overflows.

The queue adds the fewest epochs that hold the sum, each with one full churn.

At least one exit runs, and the queue may start idle. -/
theorem computeExitEpochAndUpdateChurn_foldlM_eq_count {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn) (nonempty : amounts ≠ [])
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    let start := max (state.earliestExitEpoch electra) first
    let available := if state.earliestExitEpoch electra < start then churn
      else state.exitBalanceToConsume electra
    let total := (amounts.map UInt64.toNat).sum
    let added := if total ≤ available.toNat then 0
      else (total - available.toNat - 1) / churn.toNat + 1
    (after.earliestExitEpoch electra).toNat = start.toNat + added ∧
      (after.exitBalanceToConsume electra).toNat + total =
        available.toNat + added * churn.toNat :=
  placeInChurnQueue_foldlM_eq_count nonempty (exitReservations_queue firstOk churnOk computed)

/-- From Electra: exits run in turn on one state end by an epoch exactly when their sum fits.

It fits when it is at most the churn available, plus one full churn per later epoch. -/
theorem computeExitEpochAndUpdateChurn_foldlM_le_iff {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after)
    (epochs : Nat) :
    let start := max (state.earliestExitEpoch electra) first
    let available := if state.earliestExitEpoch electra < start then churn
      else state.exitBalanceToConsume electra
    (after.earliestExitEpoch electra).toNat ≤ start.toNat + epochs ↔
      (amounts.map UInt64.toNat).sum ≤ available.toNat + epochs * churn.toNat := by
  -- With no exit the state stays, and both sides hold.
  by_cases nonempty : amounts = []
  · subst nonempty
    cases Except.ok.inj computed
    dsimp only
    rw [UInt64.toNat_max, List.map_nil, List.sum_nil]
    exact ⟨fun _ => Nat.zero_le _, fun _ => by omega⟩
  obtain ⟨epoch, spent⟩ :=
    computeExitEpochAndUpdateChurn_foldlM_eq_count firstOk churnOk nonempty computed
  dsimp only at epoch spent ⊢
  generalize max (state.earliestExitEpoch electra) first = start at epoch spent ⊢
  generalize (if state.earliestExitEpoch electra < start then churn
    else state.exitBalanceToConsume electra) = available at epoch spent ⊢
  generalize addedEq : (if (amounts.map UInt64.toNat).sum ≤ available.toNat then 0
    else ((amounts.map UInt64.toNat).sum - available.toNat - 1) / churn.toNat + 1) = added
    at epoch spent
  constructor
  · intro bound
    have scaled := Nat.mul_le_mul_right churn.toNat (show added ≤ epochs by omega)
    omega
  · intro fits
    -- Fewer epochs than those added would not hold the sum.
    by_cases fewer : epochs < added
    · have positive : 0 < churn.toNat := by
        rcases Nat.eq_zero_or_pos churn.toNat with zero | positive
        · rw [zero, Nat.mul_zero, Nat.add_zero] at spent
          have none : added = 0 := by
            rw [← addedEq]
            simp only [show (amounts.map UInt64.toNat).sum ≤ available.toNat by omega,
              ↓reduceIte]
          omega
        · exact positive
      have over : ¬ (amounts.map UInt64.toNat).sum ≤ available.toNat := by
        intro le
        simp only [le, ↓reduceIte] at addedEq
        omega
      simp only [over, ↓reduceIte] at addedEq
      have quotient : epochs ≤ ((amounts.map UInt64.toNat).sum - available.toNat - 1) /
          churn.toNat := by omega
      have scaled := (Nat.le_div_iff_mul_le positive).mp quotient
      omega
    · omega

/-- From Electra: if one exit of a sum succeeds, exits of its parts in turn give the same result.

The parts are some amounts and one last amount, and their sum must stay below `2^64`.

The result is the state after the last exit, and the epoch of that exit. -/
theorem computeExitEpochAndUpdateChurn_foldlM_of_add {config : Config}
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {amounts : List Gwei}
    {amount : Gwei} {result : BeaconState preset fork × Epoch}
    (small : (amounts.map UInt64.toNat).sum + amount.toNat < 2 ^ 64)
    (computed : computeExitEpochAndUpdateChurn config state electra
      (UInt64.ofNat ((amounts.map UInt64.toNat).sum + amount.toNat)) = .ok result) :
    (amounts.foldlM (fun s amount =>
        Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state >>= fun s =>
      computeExitEpochAndUpdateChurn config s electra amount) = .ok result := by
  obtain ⟨run, rfl⟩ := computeExitEpochAndUpdateChurn_steps computed
  obtain ⟨queue, folded, last⟩ := bind_ok_iff.mp (placeInChurnQueue_foldlM_of_add small run.placed)
  rw [exitReservations_foldlM_of_queue run.firstEpochOk run.perEpochChurnOk folded]
  -- The exits before keep the slot and the validators, so the last reads the same epoch and churn.
  refine (computeExitEpochAndUpdateChurn_eq_queue (state := { state with
    exitBalanceToConsume := fun _ => queue.2, earliestExitEpoch := fun _ => queue.1 })
      run.firstEpochOk run.perEpochChurnOk).trans ?_
  show liftArith ((placeInChurnQueue queue.1 run.firstEpoch run.perEpochChurn queue.2
    amount).map _) = _
  rw [last]
  rfl

/-- From Electra: at an idle queue, one exit of `2^64 - 1` Gwei overflows.

The churn must be nonzero and must not divide `2^64 - 1`; an even churn never does.

That amount is the largest 64-bit value, so this is a limit of the arithmetic of the queue. -/
theorem computeExitEpochAndUpdateChurn_eq_overflow_of_not_dvd {config : Config}
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    (positive : 0 < churn.toNat) (uneven : ¬ churn.toNat ∣ 2 ^ 64 - 1)
    (idle : (state.earliestExitEpoch electra).toNat < first.toNat) :
    computeExitEpochAndUpdateChurn config state electra (UInt64.ofNat (2 ^ 64 - 1)) =
      .error (.arith .overflow) := by
  have small : churn.toNat < 2 ^ 64 := churn.toNat_lt
  have nonzero : churn ≠ 0 := fun zero => by
    rw [zero] at positive
    exact Nat.lt_irrefl 0 positive
  -- An idle queue opens at the first epoch, with one full churn available.
  have opened : max (state.earliestExitEpoch electra) first = first := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  have isIdle : state.earliestExitEpoch electra < first := UInt64.lt_iff_toNat_lt.mpr idle
  have whole : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 :=
    UInt64.toNat_ofNat_of_lt' (show 2 ^ 64 - 1 < 2 ^ 64 by omega)
  -- A churn that does not divide `2^64 - 1` is smaller than it.
  have above : ¬ 2 ^ 64 - 1 ≤ churn.toNat := by
    intro le
    exact uneven (by rw [show churn.toNat = 2 ^ 64 - 1 by omega]; exact Nat.dvd_refl _)
  have over := @placeInChurnQueue_eq_overflow (state.earliestExitEpoch electra) first churn
    (state.exitBalanceToConsume electra) (UInt64.ofNat (2 ^ 64 - 1))
  simp only [opened, isIdle, ↓reduceIte, whole] at over
  simp only [above, ↓reduceIte] at over
  generalize addedEq : (2 ^ 64 - 1 - churn.toNat - 1) / churn.toNat = q at over
  -- The added epochs hold the amount, with a multiple of the churn.
  --
  -- That multiple is not `2^64 - 1`, so it passes it.
  have covers := Nat.lt_div_mul_add (a := 2 ^ 64 - 1 - churn.toNat - 1) positive
  rw [addedEq] at covers
  have different : churn.toNat + (q + 1) * churn.toNat ≠ 2 ^ 64 - 1 := fun same =>
    uneven ⟨q + 2, by
      rw [Nat.add_mul, Nat.one_mul] at same
      rw [Nat.mul_add, Nat.mul_comm churn.toNat q]
      omega⟩
  rw [computeExitEpochAndUpdateChurn_eq_queue firstOk churnOk,
    over (.inl nonzero) (.inr (by rw [Nat.add_mul] at different ⊢; omega))]
  rfl

/-- From Electra: at an idle queue, one full churn and then the rest of `2^64 - 1` Gwei exit.

The churn must be nonzero, and the last epoch must fit in 64 bits. -/
theorem computeExitEpochAndUpdateChurn_split_ok {config : Config}
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : exitChurnLimitAtFork config state = .ok churn) (positive : 0 < churn.toNat)
    (idle : (state.earliestExitEpoch electra).toNat < first.toNat)
    (room : first.toNat + (2 ^ 64 - 2) / churn.toNat < 2 ^ 64) :
    ∃ result, ([churn].foldlM (fun s amount =>
        Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state >>= fun s =>
      computeExitEpochAndUpdateChurn config s electra (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat))) =
        .ok result := by
  have small : churn.toNat < 2 ^ 64 := churn.toNat_lt
  have nonzero : churn ≠ 0 := fun zero => by
    rw [zero] at positive
    exact Nat.lt_irrefl 0 positive
  -- An idle queue opens at the first epoch, with one full churn available.
  have opened : max (state.earliestExitEpoch electra) first = first := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  have isIdle : state.earliestExitEpoch electra < first := UInt64.lt_iff_toNat_lt.mpr idle
  have part : (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat)).toNat = 2 ^ 64 - 1 - churn.toNat :=
    UInt64.toNat_ofNat_of_lt' (show 2 ^ 64 - 1 - churn.toNat < 2 ^ 64 by omega)
  -- The first part takes exactly the churn available, at the first epoch.
  have firstPart : placeInChurnQueue (state.earliestExitEpoch electra) first churn
      (state.exitBalanceToConsume electra) churn = .ok (first, 0) := by
    rw [placeInChurnQueue_of_le (by simp only [opened, isIdle, ↓reduceIte, UInt64.le_refl])]
    simp only [opened, isIdle, ↓reduceIte, UInt64.sub_self]
  -- The second part opens at that epoch with no churn left, and adds epochs that fit.
  have selfOpen : max first first = first := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  obtain ⟨epoch, left, secondPart⟩ : ∃ epoch left, placeInChurnQueue first first churn 0
      (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat)) = .ok (epoch, left) := by
    by_cases more : 2 ^ 64 - 1 - churn.toNat ≤ 0
    · -- Nothing is left, so the second part fits the churn left.
      refine ⟨_, _, placeInChurnQueue_of_le ?_⟩
      simp only [selfOpen, UInt64.lt_irrefl, ↓reduceIte]
      exact UInt64.le_iff_toNat_le.mpr (by rw [part, UInt64.toNat_zero]; omega)
    have rest := @placeInChurnQueue_eq_ok first first churn 0
      (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat))
    simp only [selfOpen, UInt64.lt_irrefl, ↓reduceIte, part, UInt64.toNat_zero] at rest
    simp only [more, ↓reduceIte, Nat.sub_zero, Nat.zero_add] at rest
    have shift :
        (2 ^ 64 - 1 - churn.toNat - 1) / churn.toNat + 1 = (2 ^ 64 - 2) / churn.toNat := by
      rw [← Nat.add_div_right _ positive]
      congr 1
      omega
    rw [shift] at rest
    have below := Nat.div_mul_le_self (2 ^ 64 - 2) churn.toNat
    obtain ⟨epoch, left, secondPart, -, -, -, -⟩ := rest (.inl nonzero) (by omega) (by omega)
    exact ⟨epoch, left, secondPart⟩
  have folded := exitReservations_foldlM_of_queue (amounts := [churn]) (electra := electra)
    firstOk churnOk (by rw [List.foldlM_cons, firstPart]; rfl)
  refine ⟨({ state with
    exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch }, epoch), ?_⟩
  rw [folded]
  refine (computeExitEpochAndUpdateChurn_eq_queue (state := { state with
    exitBalanceToConsume := fun _ => 0, earliestExitEpoch := fun _ => first })
      firstOk churnOk).trans ?_
  show liftArith ((placeInChurnQueue first first churn 0
    (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat))).map _) = _
  rw [secondPart]
  rfl

private theorem consolidationReservations_queue {config : Config} {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork} {amounts : List Gwei} {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after) :
    amounts.foldlM (fun q amount => placeInChurnQueue q.1 first churn q.2 amount)
      (state.earliestConsolidationEpoch electra, state.consolidationBalanceToConsume electra) =
        .ok (after.earliestConsolidationEpoch electra,
          after.consolidationBalanceToConsume electra) := by
  apply foldlM_queue
    (fun s => (s.earliestConsolidationEpoch electra, s.consolidationBalanceToConsume electra))
    (fun s => computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first ∧
      getConsolidationChurnLimit config s = .ok churn) ?_ ⟨firstOk, churnOk⟩ computed
  intro before amount later ready stepped
  obtain ⟨⟨reserved, epoch⟩, reserveOk, rfl⟩ := map_ok_iff.mp stepped
  obtain ⟨run, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps reserveOk
  -- The run reads the first epoch and the churn of the state before, which are the ones given.
  have firstSame := Except.ok.inj (ready.1.symm.trans run.firstEpochOk)
  have churnSame := Except.ok.inj (ready.2.symm.trans run.perEpochChurnOk)
  -- The update keeps the slot and the validators of the state.
  --
  -- So the first permitted epoch and the churn stay fixed.
  exact ⟨ready, by rw [firstSame, churnSame]; exact run.placed⟩

/-- Consolidation reservations spend their sum, with one full churn per later queue epoch.

The reserved balance plus the churn left equals the churn left at the start plus those churns.

The earliest open epoch at the start must be no earlier than the first permitted epoch. -/
theorem computeConsolidationEpochAndUpdateChurn_foldlM_spend {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (open_ : first ≤ state.earliestConsolidationEpoch electra)
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after) :
    (after.consolidationBalanceToConsume electra).toNat + (amounts.map UInt64.toNat).sum =
      (state.consolidationBalanceToConsume electra).toNat +
        ((after.earliestConsolidationEpoch electra).toNat -
          (state.earliestConsolidationEpoch electra).toNat) * churn.toNat :=
  placeInChurnQueue_foldlM_spend open_ (consolidationReservations_queue firstOk churnOk computed)

/-- Consolidations up to an epoch fit the churn left at the start, plus a churn per later epoch.

This also holds for an idle queue, whose earliest open epoch is before the first permitted one. -/
theorem computeConsolidationEpochAndUpdateChurn_foldlM_le {config : Config}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    {first churn horizon : UInt64}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after)
    (placed : after.earliestConsolidationEpoch electra ≤ horizon) :
    (amounts.map UInt64.toNat).sum ≤ (state.consolidationBalanceToConsume electra).toNat +
      (horizon.toNat - (state.earliestConsolidationEpoch electra).toNat) * churn.toNat := by
  have budget := placeInChurnQueue_foldlM_le
    (consolidationReservations_queue firstOk churnOk computed)
  have epochs := Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp placed)
    (state.earliestConsolidationEpoch electra).toNat
  have allowance := Nat.mul_le_mul_right churn.toNat epochs
  omega

end EthLib.Consensus
