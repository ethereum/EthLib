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
    -- A state has a queue, an epoch and a churn left, and it may meet a condition `ready`.
    (queue : σ → ChurnQueue) (ready : σ → Prop)
    -- The queue fold uses one first permitted epoch and one churn per epoch.
    {first churn : UInt64}
    -- A step that succeeds from a ready state keeps it ready and places the amount in its queue.
    (projects : ∀ before amount after, ready before → step before amount = .ok after →
      ready after ∧
        placeInChurnQueue (queue before) first churn amount = .ok (queue after))
    -- The steps over the amounts start from a ready state `before`.
    {amounts : List Gwei} {before after : σ} (initial : ready before)
    -- The steps over the amounts succeed and end at `after`.
    (computed : amounts.foldlM step before = .ok after) :
    -- The queue fold over the amounts goes from the queue of `before` to that of `after`.
    amounts.foldlM (fun queue amount => placeInChurnQueue queue first churn amount)
      (queue before) = .ok (queue after) := by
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

-- When exits run in turn on a state, its exit queue moves as the arithmetic queue fold does.
private theorem exitReservations_queue {config : Config}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The states, the amounts, the first permitted epoch and the churn per epoch.
    {state after : BeaconState preset fork} {amounts : List Gwei} {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The exits of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    -- The queue fold over the amounts goes from the exit queue of `state` to that of `after`.
    amounts.foldlM (fun queue amount => placeInChurnQueue queue first churn amount)
      { epoch := state.earliestExitEpoch electra,
        churnLeft := state.exitBalanceToConsume electra } =
        .ok { epoch := after.earliestExitEpoch electra,
              churnLeft := after.exitBalanceToConsume electra } := by
  apply foldlM_queue (fun s => { epoch := s.earliestExitEpoch electra,
                                 churnLeft := s.exitBalanceToConsume electra })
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

/-- Exit reservations spend their sum, with one full churn for each later epoch of the queue. -/
theorem computeExitEpochAndUpdateChurn_foldlM_spend {config : Config}
    -- From Electra, the exits of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch and the churn of exits per epoch.
    {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The earliest open epoch at the start is no earlier than the first permitted epoch.
    (open_ : first ≤ state.earliestExitEpoch electra)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The exits of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    -- The churn left plus the sum is the churn left at the start plus a churn per epoch moved.
    (after.exitBalanceToConsume electra).toNat + (amounts.map UInt64.toNat).sum =
      (state.exitBalanceToConsume electra).toNat +
        ((after.earliestExitEpoch electra).toNat - (state.earliestExitEpoch electra).toNat) *
          churn.toNat :=
  placeInChurnQueue_foldlM_spend open_ (exitReservations_queue firstOk churnOk computed)

/-- Exits placed up to an epoch fit the churn left at the start, plus a churn per later epoch. -/
theorem computeExitEpochAndUpdateChurn_foldlM_le {config : Config}
    -- From Electra, the exits of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch, the churn of exits per epoch and a last epoch `horizon`.
    {first churn horizon : UInt64}
    -- The first permitted epoch is `first`; no hypothesis opens the queue there, so it may be idle.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The exits of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after)
    -- The earliest open epoch at the end is at most `horizon`.
    (placed : after.earliestExitEpoch electra ≤ horizon) :
    -- The sum is at most the churn left at the start plus a churn per epoch up to `horizon`.
    (amounts.map UInt64.toNat).sum ≤ (state.exitBalanceToConsume electra).toNat +
      (horizon.toNat - (state.earliestExitEpoch electra).toNat) * churn.toNat := by
  have budget := placeInChurnQueue_foldlM_le (exitReservations_queue firstOk churnOk computed)
  have epochs := Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp placed)
    (state.earliestExitEpoch electra).toNat
  have allowance := Nat.mul_le_mul_right churn.toNat epochs
  omega

-- Exits in turn whose queue succeeds end with the state that records the queue.
private theorem exitReservations_foldlM_of_queue {config : Config}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {first churn : UInt64} :
    -- The claim holds for any amounts, any state and any end `queue` of the queue.
    ∀ {amounts : List Gwei} {state : BeaconState preset fork} {queue : ChurnQueue},
      -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first →
      -- The churn of exits per epoch at this fork is `churn`.
      exitChurnLimitAtFork config state = .ok churn →
      -- The queue fold over the amounts goes from the exit queue of `state` to `queue`.
      amounts.foldlM (fun queue amount => placeInChurnQueue queue first churn amount)
          { epoch := state.earliestExitEpoch electra,
            churnLeft := state.exitBalanceToConsume electra } = .ok queue →
      -- The exits of the amounts, run in turn, end at `state` with its exit queue set to `queue`.
      amounts.foldlM (fun s amount =>
          Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state =
        .ok { state with exitBalanceToConsume := fun _ => queue.churnLeft
                         earliestExitEpoch := fun _ => queue.epoch }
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

/-- From Electra: exits run in turn on one state end where one exit of their sum would. -/
theorem computeExitEpochAndUpdateChurn_foldlM_eq_count {config : Config}
    -- From Electra, the exits of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch and the churn of exits per epoch.
    {first churn : UInt64}
    -- The first permitted epoch is `first`; no hypothesis opens the queue there, so it may be idle.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- At least one exit runs.
    (nonempty : amounts ≠ [])
    -- The exits of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after) :
    -- The queue opens at the later of its earliest open epoch and the first permitted epoch.
    let start := max (state.earliestExitEpoch electra) first
    -- A queue that opens a new epoch has a full churn there, and else the churn left.
    let available := if state.earliestExitEpoch electra < start then churn
      else state.exitBalanceToConsume electra
    -- The sum of the amounts is unbounded, so it may reach `2 ^ 64`.
    let total := (amounts.map UInt64.toNat).sum
    -- The queue adds the fewest epochs that hold the sum, each with one full churn.
    let added := if total ≤ available.toNat then 0
      else (total - available.toNat - 1) / churn.toNat + 1
    -- The exits end at the start plus those epochs, even where one exit of the sum overflows.
    (after.earliestExitEpoch electra).toNat = start.toNat + added ∧
      -- The churn left plus the sum is the churn available plus a churn per added epoch.
      (after.exitBalanceToConsume electra).toNat + total =
        available.toNat + added * churn.toNat :=
  placeInChurnQueue_foldlM_eq_count nonempty (exitReservations_queue firstOk churnOk computed)

/-- From Electra: exits run in turn on one state end by an epoch exactly when their sum fits. -/
theorem computeExitEpochAndUpdateChurn_foldlM_le_iff {config : Config}
    -- From Electra, the exits of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch and the churn of exits per epoch.
    {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The exits of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state = .ok after)
    -- The bound `epochs` counts epochs after the start.
    (epochs : Nat) :
    -- The queue opens at the later of its earliest open epoch and the first permitted epoch.
    let start := max (state.earliestExitEpoch electra) first
    -- A queue that opens a new epoch has a full churn there, and else the churn left.
    let available := if state.earliestExitEpoch electra < start then churn
      else state.exitBalanceToConsume electra
    -- The exits end at most `epochs` epochs after the start.
    (after.earliestExitEpoch electra).toNat ≤ start.toNat + epochs ↔
      -- That holds exactly when the sum is at most the churn available plus a full churn per epoch.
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

/-- From Electra: if one exit of a sum succeeds, exits of its parts in turn give the same result. -/
theorem computeExitEpochAndUpdateChurn_foldlM_of_add {config : Config}
    -- From Electra, the parts are some amounts, which exit from `state` first.
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {amounts : List Gwei}
    -- One last amount, and a result: the state after an exit and the epoch of that exit.
    {amount : Gwei} {result : BeaconState preset fork × Epoch}
    -- The sum of the amounts and the last amount stays below `2 ^ 64`.
    (small : (amounts.map UInt64.toNat).sum + amount.toNat < 2 ^ 64)
    -- One exit of that sum from `state` succeeds with `result`.
    (computed : computeExitEpochAndUpdateChurn config state electra
      (UInt64.ofNat ((amounts.map UInt64.toNat).sum + amount.toNat)) = .ok result) :
    -- The exits of the amounts in turn, then the exit of the last amount, give `result` too.
    (amounts.foldlM (fun s amount =>
        Prod.fst <$> computeExitEpochAndUpdateChurn config s electra amount) state >>= fun s =>
      computeExitEpochAndUpdateChurn config s electra amount) = .ok result := by
  obtain ⟨run, rfl⟩ := computeExitEpochAndUpdateChurn_steps computed
  obtain ⟨queue, folded, last⟩ := bind_ok_iff.mp (placeInChurnQueue_foldlM_of_add small run.placed)
  rw [exitReservations_foldlM_of_queue run.firstEpochOk run.perEpochChurnOk folded]
  -- The exits before keep the slot and the validators, so the last reads the same epoch and churn.
  refine (computeExitEpochAndUpdateChurn_eq_queue (state := { state with
    exitBalanceToConsume := fun _ => queue.churnLeft, earliestExitEpoch := fun _ => queue.epoch })
      run.firstEpochOk run.perEpochChurnOk).trans ?_
  show liftArith ((placeInChurnQueue queue run.firstEpoch run.perEpochChurn amount).map _) = _
  rw [last]
  rfl

/-- From Electra: at an idle queue, one exit of `2^64 - 1` Gwei overflows. -/
theorem computeExitEpochAndUpdateChurn_eq_overflow_of_not_dvd {config : Config}
    -- From Electra, a state, its first permitted epoch and its churn of exits per epoch.
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The churn is nonzero.
    (positive : 0 < churn.toNat)
    -- The churn does not divide `2 ^ 64 - 1`, and an even churn never does.
    (uneven : ¬ churn.toNat ∣ 2 ^ 64 - 1)
    -- The queue is idle: its earliest open epoch is before the first permitted epoch.
    (idle : (state.earliestExitEpoch electra).toNat < first.toNat) :
    -- One exit of the largest 64-bit value fails: the arithmetic of the queue overflows.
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

/-- From Electra: at an idle queue, one full churn and then the rest of `2^64 - 1` Gwei exit. -/
theorem computeExitEpochAndUpdateChurn_split_ok {config : Config}
    -- From Electra, a state, its first permitted epoch and its churn of exits per epoch.
    {electra : .pectra ≤ fork} {state : BeaconState preset fork} {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of exits per epoch at this fork is `churn`.
    (churnOk : exitChurnLimitAtFork config state = .ok churn)
    -- The churn is nonzero.
    (positive : 0 < churn.toNat)
    -- The queue is idle: its earliest open epoch is before the first permitted epoch.
    (idle : (state.earliestExitEpoch electra).toNat < first.toNat)
    -- The last epoch, `first` plus `floor((2 ^ 64 - 2) / churn)`, fits in 64 bits.
    (room : first.toNat + (2 ^ 64 - 2) / churn.toNat < 2 ^ 64) :
    -- An exit of one full churn, then an exit of the rest of `2 ^ 64 - 1` Gwei, succeed.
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
  have firstPart : placeInChurnQueue
      { epoch := state.earliestExitEpoch electra
        churnLeft := state.exitBalanceToConsume electra }
      first churn churn = .ok { epoch := first, churnLeft := 0 } := by
    rw [placeInChurnQueue_of_le (by simp only [opened, isIdle, ↓reduceIte, UInt64.le_refl])]
    simp only [opened, isIdle, ↓reduceIte, UInt64.sub_self]
  -- The second part opens at that epoch with no churn left, and adds epochs that fit.
  have selfOpen : max first first = first := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_max]
    omega
  obtain ⟨epoch, left, secondPart⟩ : ∃ epoch left,
      placeInChurnQueue { epoch := first, churnLeft := 0 } first churn
          (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat)) =
        .ok { epoch := epoch, churnLeft := left } := by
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
  show liftArith ((placeInChurnQueue { epoch := first, churnLeft := 0 } first churn
    (UInt64.ofNat (2 ^ 64 - 1 - churn.toNat))).map _) = _
  rw [secondPart]
  rfl

-- When consolidations run in turn on a state, its queue moves as the arithmetic queue fold does.
private theorem consolidationReservations_queue {config : Config}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The states, the amounts, the first permitted epoch and the churn per epoch.
    {state after : BeaconState preset fork} {amounts : List Gwei} {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of consolidations per epoch at this fork is `churn`.
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    -- The consolidations of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after) :
    -- The queue fold over the amounts goes from the queue of `state` to that of `after`.
    amounts.foldlM (fun queue amount => placeInChurnQueue queue first churn amount)
      { epoch := state.earliestConsolidationEpoch electra,
        churnLeft := state.consolidationBalanceToConsume electra } =
        .ok { epoch := after.earliestConsolidationEpoch electra,
              churnLeft := after.consolidationBalanceToConsume electra } := by
  apply foldlM_queue
    (fun s => { epoch := s.earliestConsolidationEpoch electra,
                churnLeft := s.consolidationBalanceToConsume electra })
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

/-- Consolidation reservations spend their sum, with one full churn per later queue epoch. -/
theorem computeConsolidationEpochAndUpdateChurn_foldlM_spend {config : Config}
    -- From Electra, the consolidations of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch and the churn of consolidations per epoch.
    {first churn : UInt64}
    -- The first permitted epoch is `first`, the current epoch plus 1 plus the seed lookahead.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The earliest open epoch at the start is no earlier than the first permitted epoch.
    (open_ : first ≤ state.earliestConsolidationEpoch electra)
    -- The churn of consolidations per epoch at this fork is `churn`.
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    -- The consolidations of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after) :
    -- The churn left plus the sum is the churn left at the start plus a churn per epoch moved.
    (after.consolidationBalanceToConsume electra).toNat + (amounts.map UInt64.toNat).sum =
      (state.consolidationBalanceToConsume electra).toNat +
        ((after.earliestConsolidationEpoch electra).toNat -
          (state.earliestConsolidationEpoch electra).toNat) * churn.toNat :=
  placeInChurnQueue_foldlM_spend open_ (consolidationReservations_queue firstOk churnOk computed)

/-- Consolidations up to an epoch fit the churn left at the start, plus a churn per later epoch. -/
theorem computeConsolidationEpochAndUpdateChurn_foldlM_le {config : Config}
    -- From Electra, the consolidations of `amounts` run from `state` to `after`.
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork} {amounts : List Gwei}
    -- The first permitted epoch, the churn of consolidations per epoch and a last epoch `horizon`.
    {first churn horizon : UInt64}
    -- The first permitted epoch is `first`; no hypothesis opens the queue there, so it may be idle.
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The churn of consolidations per epoch at this fork is `churn`.
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    -- The consolidations of the amounts, run in turn from `state`, succeed and end at `after`.
    (computed : amounts.foldlM (fun s amount =>
      Prod.fst <$> computeConsolidationEpochAndUpdateChurn config s electra amount)
      state = .ok after)
    -- The earliest open epoch at the end is at most `horizon`.
    (placed : after.earliestConsolidationEpoch electra ≤ horizon) :
    -- The sum is at most the churn left at the start plus a churn per epoch up to `horizon`.
    (amounts.map UInt64.toNat).sum ≤ (state.consolidationBalanceToConsume electra).toNat +
      (horizon.toNat - (state.earliestConsolidationEpoch electra).toNat) * churn.toNat := by
  have budget := placeInChurnQueue_foldlM_le
    (consolidationReservations_queue firstOk churnOk computed)
  have epochs := Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp placed)
    (state.earliestConsolidationEpoch electra).toNat
  have allowance := Nat.mul_le_mul_right churn.toNat epochs
  omega

end EthLib.Consensus
