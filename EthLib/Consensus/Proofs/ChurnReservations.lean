module

public import EthLib.Consensus.Proofs.Churn

/-!
# Proofs: the balance spent by exit and consolidation reservations

The churn updates of exits or consolidations run in turn on one state, from Electra.

Their reservations fit the churn left at the start, plus one full churn per later epoch.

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
