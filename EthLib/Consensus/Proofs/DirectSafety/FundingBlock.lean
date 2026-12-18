module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.Transition.SyncAggregate
import Batteries.Data.UInt

/-!
# Funding across a block

A block conserves the funded stake and the deposit carry.

The exception is the credits recorded by its replay.

From Gloas the payload of the parent runs first.

Its consolidation requests only lower balances.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {extra : List PendingConsolidation}

private theorem funding_block_change {fork : Fork} {s t : BeaconState preset fork}
    -- Each validator of `s` stays at its index in `t`, with its assigned epochs.
    (life : RegistryLifecycle s t)
    -- The registry keeps its size.
    (size : t.validators.data.size = s.validators.data.size)
    -- The state `t` has one balance for each validator.
    (matched : BalancesMatch t)
    -- The slot stays.
    (slot : t.slot = s.slot)
    -- Each validator of `s` keeps its effective balance.
    (effective : EffectiveKept s t)
    -- A pending source of `t` is one of `s`, or a validator of `s` active or awaiting activation.
    (pending : ∀ i, (fundingSources t).any (fun c => c.sourceIndex.toNat == i) = true →
      (fundingSources s).any (fun c => c.sourceIndex.toNat == i) = true ∨
      ∃ v, s.validators.data[i]? = some v ∧
        (isActiveValidator v (getCurrentEpoch s) = true ∨
          (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch))) :
    -- The funding at `t`, with its pending sources and the fixed `extra` supports.
    fundingPotential t (fundingSources t ++ extra) ≤
      -- It is at most the funding at `s`, plus the balance increases from `s` to `t`.
      fundingPotential s (fundingSources s ++ extra) + balanceCredits s t := by
  have bound := fundingPotential_change (fundingSources t ++ extra) (fundingSources s ++ extra)
    (fun i => actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)
    size life (by simp [getCurrentEpoch, slot]) (fun i queued => by
      -- The fixed extra supports are the same on both sides.
      rw [List.any_append, Bool.or_eq_true] at queued
      rcases queued with queued | queued
      · rcases pending i queued with old | ordinary
        · exact Or.inl (by rw [List.any_append, old, Bool.true_or])
        · exact Or.inr ordinary
      · exact Or.inl (by rw [List.any_append, queued, Bool.or_true])) (fun i => by
      by_cases inside : i < s.validators.data.size
      · rw [effective i inside]; omega
      · have one : s.validators.data[i]? = none := Array.getElem?_eq_none (by omega)
        have two : t.validators.data[i]? = none := Array.getElem?_eq_none (by omega)
        simp [effectiveAt, one, two]; omega)
  apply bound.trans
  apply Nat.add_le_add_left
  unfold balanceCredits
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i member
    change t.balances.data.size = t.validators.data.size at matched
    simp only [Finset.mem_range] at member ⊢
    omega
  · intros; exact Nat.zero_le _

private theorem funding_block_kept {fork : Fork} {s t : BeaconState preset fork}
    (life : RegistryLifecycle s t)
    (size : t.validators.data.size = s.validators.data.size) (matched : BalancesMatch t)
    (slot : t.slot = s.slot) (effective : EffectiveKept s t)
    (sources : fundingSources t = fundingSources s) :
    fundingPotential t (fundingSources t ++ extra) ≤
      fundingPotential s (fundingSources s ++ extra) + balanceCredits s t := by
  apply funding_block_change life size matched slot effective
  intro i pending
  exact Or.inl (sources ▸ pending)

/-- A step that keeps the pending consolidations from Electra keeps the funding sources. -/
private theorem funding_sources_kept {fork : Fork} {s t : BeaconState preset fork}
    (queue : .pectra ≤ fork → SamePendingQueue s t) : fundingSources t = fundingSources s := by
  unfold fundingSources
  split
  · rename_i electra
    rw [show t.pendingConsolidations = s.pendingConsolidations from queue electra]
  · rfl

private theorem funding_request_support {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later, and a consolidation request.
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    -- Processing the request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t) :
    -- Let `i` be the source of a pending consolidation of `t`.
    ∀ i, (t.pendingConsolidations electra).data.toList.any
      (fun c => c.sourceIndex.toNat == i) = true →
      -- Then `i` was already the source of a pending consolidation of `s`.
      (s.pendingConsolidations electra).data.toList.any
        (fun c => c.sourceIndex.toNat == i) = true ∨
      -- Or `i` is a validator of `s`, active or with an activation after the current epoch.
      ∃ v, s.validators.data[i]? = some v ∧
        (isActiveValidator v (getCurrentEpoch s) = true ∨
          (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)) := by
  have kept (queue : SamePendingQueue s t) : ∀ i,
      (t.pendingConsolidations electra).data.toList.any
        (fun c => c.sourceIndex.toNat == i) = true →
      (s.pendingConsolidations electra).data.toList.any
        (fun c => c.sourceIndex.toNat == i) = true ∨
      ∃ v, s.validators.data[i]? = some v ∧
        (isActiveValidator v (getCurrentEpoch s) = true ∨
          (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)) :=
    fun _ h => Or.inl (by simpa only [show t.pendingConsolidations = s.pendingConsolidations
      from queue] using h)
  have queued {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
      (found : s.validators.data[sourceIndex.toNat]? = some source)
      (active : isActiveValidator source (getCurrentEpoch s) = true)
      (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) : ∀ i,
      (t.pendingConsolidations electra).data.toList.any
        (fun c => c.sourceIndex.toNat == i) = true →
      (s.pendingConsolidations electra).data.toList.any
        (fun c => c.sourceIndex.toNat == i) = true ∨
      ∃ v, s.validators.data[i]? = some v ∧
        (isActiveValidator v (getCurrentEpoch s) = true ∨
          (getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch)) := by
    obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    have push := appendWithinLimit_data run.pendingOk
    intro i member
    rw [push] at member
    simp only [Array.toList_push, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq] at member
    rcases member with old | eq
    · exact Or.inl (by simpa only [written, BeaconState.putValidator] using old)
    · exact Or.inr ⟨source, eq ▸ found, Or.inl active⟩
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, ok⟩
  · exact kept (SamePendingQueue.refl _)
  · exact kept (SamePendingQueue.compounding switched)
  · exact queued accepted.sourceAt accepted.sourceActive ok

/-- A consolidation request leaves each balance, or caps one at the activation balance.

The capped key had execution credentials, which the request switches to compounding ones. -/
theorem consolidationRequest_balance {fork : Fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) (i : Nat) :
    actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i ∨
      (actualBalanceAt ⟨fork, t⟩ i =
          min (actualBalanceAt ⟨fork, s⟩ i) preset.MIN_ACTIVATION_BALANCE.toNat ∧
        ∃ v, s.validators.data[i]? = some v ∧ hasEth1WithdrawalCredential v = true) := by
  have switch {index : ValidatorIndex} {v : Validator}
      (found : s.validators.data[index.toNat]? = some v)
      (valid : isValidSwitchToCompoundingRequest s request v = true)
      (switched : switchToCompoundingValidator s electra index = .ok t) :
      actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i ∨
        (actualBalanceAt ⟨fork, t⟩ i =
            min (actualBalanceAt ⟨fork, s⟩ i) preset.MIN_ACTIVATION_BALANCE.toNat ∧
          ∃ v, s.validators.data[i]? = some v ∧ hasEth1WithdrawalCredential v = true) := by
    have eth1 : hasEth1WithdrawalCredential v = true := by
      simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true] at valid
      exact valid.1.1.2
    obtain ⟨run, after⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
    obtain ⟨_, setOk⟩ := setValidator_ok run.switchedOk
    -- The new credentials keep the balances.
    have kept : run.switched.balances = s.balances := by
      rw [setOk]
      rfl
    -- The queueing lowers the balance at the index to at most the activation balance.
    have balances (j : Nat) : t.balances.data[j]? = if j = index.toNat then
        some (min queue.balance preset.MIN_ACTIVATION_BALANCE) else s.balances.data[j]? := by
      rw [after.trans queued, queue.getElem?_balances_result, kept]
    by_cases same : index.toNat = i
    · subst same
      have read := getBalance_eq_ok_iff.mp queue.balanceOk
      rw [kept] at read
      refine .inr ⟨?_, v, found, eth1⟩
      simp [actualBalanceAt, read, balances, UInt64.toNat_min]
    · left
      simp [actualBalanceAt, balances, Ne.symm same]
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, accepted, switched⟩ |
    ⟨_, _, _, _, _, queued⟩
  · exact .inl rfl
  · exact switch accepted.found accepted.valid switched
  · simp [actualBalanceAt, queueConsolidation_balances queued]

/-- From Electra a block deposit only queues, so it keeps the funding.

Before Electra it raises the funding by at most the balance it credits. -/
private theorem funding_block_deposit {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch s) {before : fork < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) :
    fundingPotential t (fundingSources t ++ extra) ≤
      fundingPotential s (fundingSources s ++ extra) +
      if .pectra ≤ fork then 0 else balanceCredits s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  let site := { s with eth1DepositIndex := fun _ => next }
  have siteMatched : BalancesMatch site := matched
  change applyDeposit config checks site _ _ _ _ = .ok t at applied
  change fundingPotential t (fundingSources t ++ extra) ≤
    fundingPotential site (fundingSources site ++ extra) +
    if .pectra ≤ fork then 0 else balanceCredits site t
  rcases applyDeposit_cases applied with rfl | ⟨electra, _, _, rfl | ⟨-, added⟩, -, rfl⟩ |
    ⟨early, applied⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · have queue := SamePendingQueue.deposit electra ok
    rw [funding_sources_kept (fun _ => queue)]
    simp only [electra, ↓reduceIte, Nat.add_zero]
    exact funding_registration (fundingSources s ++ extra) siteMatched added
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt early
  simp only [notElectra, ↓reduceIte]
  rcases applyPendingDeposit_cases applied with rfl | ⟨index, raised⟩ | ⟨_, added⟩
  · exact Nat.le_add_right _ _
  · have registry := increaseBalance_validators raised
    exact funding_block_kept (.increaseBalance raised) (congrArg (·.data.size) registry)
      ((frame_increaseBalance raised).balancesMatch siteMatched) (frame_increaseBalance raised).slot
      (effectiveKept_data (congrArg (·.data) registry))
      (funding_sources_kept fun electra => absurd electra notElectra)
  · -- A new validator adds its balance, which is the last term of the credits.
    obtain ⟨_, balances⟩ := addValidatorToRegistry_push added siteMatched
    have bound := funding_registration extra siteMatched added
    have empty (u : BeaconState preset fork) : fundingSources u = [] := by
      simp [fundingSources, notElectra]
    simp only [empty, List.nil_append]
    apply bound.trans
    apply Nat.add_le_add_left
    have size : site.balances.data.size < t.balances.data.size := by simp [balances]
    have last : actualBalanceAt ⟨fork, t⟩ site.balances.data.size = deposit.data.amount.toNat := by
      simp [actualBalanceAt, balances]
    have absent : actualBalanceAt ⟨fork, site⟩ site.balances.data.size = 0 := by
      simp [actualBalanceAt]
    unfold balanceCredits
    calc deposit.data.amount.toNat
        = actualBalanceAt ⟨fork, t⟩ site.balances.data.size -
            actualBalanceAt ⟨fork, site⟩ site.balances.data.size := by omega
      _ ≤ _ := Finset.single_le_sum
        (f := fun i => actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, site⟩ i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr size)

private def funding_block_cost (event : BalanceEvent preset) : Nat :=
  if (event.source = .deposits ∧ .pectra ≤ event.before.fork) ∨ event.source = .consolidations
  then 0 else event.credits

private theorem funding_block_cost_le {events : List (BalanceEvent preset)}
    (bounded : EventsBounded events) :
    (events.map funding_block_cost).sum ≤ (events.map fundingCredit).sum := by
  refine sum_map_le_sum_map fun e member => ?_
  have bound := (bounded e member).1
  cases source : e.source <;> simp only [funding_block_cost, fundingCredit, source] <;>
    split <;> simp_all

private theorem funding_block_same {fork : Fork} {s t : BeaconState preset fork}
    (matched : BalancesMatch t)
    (life : RegistryLifecycle s t) (size : t.validators.data.size = s.validators.data.size)
    (slot : t.slot = s.slot) (effective : EffectiveKept s t)
    (queue : .pectra ≤ fork → SamePendingQueue s t) (balances : t.balances = s.balances) :
    fundingPotential t (fundingSources t ++ extra) ≤
      fundingPotential s (fundingSources s ++ extra) := by
  simpa only [balanceCredits, actualBalanceAt, balances, Nat.sub_self,
    Finset.sum_const_zero, Nat.add_zero] using
    funding_block_kept life size matched slot effective (funding_sources_kept queue)

private def FundingReplay (extra : List PendingConsolidation) {fork : Fork}
    (s : BeaconState preset fork)
    (post : BalanceReplay preset fork) : Prop :=
  BalancesMatch post.1 ∧ fundingPotential post.1 (fundingSources post.1 ++ extra) ≤
    fundingPotential s (fundingSources s ++ extra) + (post.2.map funding_block_cost).sum

private theorem funding_block_record {fork : Fork} {s : BeaconState preset fork}
    -- The replay before and after the stage, and the source of its balance changes.
    {pre post : BalanceReplay preset fork} {source : BalanceSource}
    -- The limits that the stage reads, a credit and a debit.
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    -- The action of the stage.
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The action keeps one balance for each validator.
    (preserves : ∀ a b, action a = .ok b → BalancesMatch a → BalancesMatch b)
    -- From matched balances, the action raises the funding by at most a bound.
    (bound : ∀ a b, BalancesMatch a → action a = .ok b →
      fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra) +
        -- The bound is 0 for deposits from Electra and for consolidations, else the credits.
        if (source = .deposits ∧ .pectra ≤ fork) ∨ source = .consolidations then 0
        else balanceCredits a b)
    -- The replay before has matched balances, and funding at most that of `s` plus its costs.
    (initial : FundingReplay extra s pre)
    -- The stage runs the action, records its event and ends at `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- The replay after the stage keeps that bound.
    FundingReplay extra s post := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, after, actionOk, rfl⟩ := ok
  refine ⟨preserves _ _ actionOk initial.1, ?_⟩
  have one := bound _ _ initial.1 actionOk
  have prior := initial.2
  simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero, funding_block_cost, BalanceEvent.credits,
    Nat.add_assoc, balanceCredits] using one.trans (Nat.add_le_add_right prior _)

private theorem funding_block_carry {fork : Fork} {s : BeaconState preset fork}
    -- The replay before and after the stage.
    {pre post : BalanceReplay preset fork}
    -- The action of the stage.
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- From matched balances, the action keeps them matched and does not raise the funding.
    (step : ∀ a b, BalancesMatch a → action a = .ok b →
      BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra))
    -- The replay before has matched balances, and funding at most that of `s` plus its costs.
    (initial : FundingReplay extra s pre)
    -- The stage runs the action, records no event and ends at `post`.
    (ok : carryBalance action pre = .ok post) :
    -- The replay after the stage keeps that bound.
    FundingReplay extra s post := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, actionOk, rfl⟩ := ok
  have next := step _ _ initial.1 actionOk
  exact ⟨next.1, next.2.trans initial.2⟩

/-- A fold of operations that each keep balances matched and do not raise the potential. -/
private theorem funding_block_fold {fork : Fork} {α : Type}
    -- The operation that the fold applies to each item.
    {step : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    -- From matched balances, each operation keeps them matched and does not raise the funding.
    (one : ∀ a x b, BalancesMatch a → step a x = .ok b →
      BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra))
    -- The items, and the states before and after the fold.
    {xs : List α} {a b : BeaconState preset fork}
    -- The state `a` has one balance for each validator.
    (matched : BalancesMatch a)
    -- The fold runs from `a` to `b`.
    (ok : xs.foldlM step a = .ok b) :
    -- The state `b` has one balance for each validator.
    BalancesMatch b ∧
      -- The funding at `b` is at most the funding at `a`.
      fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra) :=
  -- One pass over the fold carries both facts.
  foldlM_ok_invariant (fun b => BalancesMatch b ∧
      fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra))
    (fun _ x _ prior ok => ⟨(one _ x _ prior.1 ok).1, (one _ x _ prior.1 ok).2.trans prior.2⟩)
    ⟨matched, Nat.le_refl _⟩ ok

/-- A recorded stage that is not a deposit or a transfer raises the potential by its credits. -/
private theorem funding_block_record_kept {fork : Fork} {s : BeaconState preset fork}
    -- The replay before and after the stage, and the source of its balance changes.
    {pre post : BalanceReplay preset fork} {source : BalanceSource}
    -- The limits that the stage reads, a credit and a debit.
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    -- The action of the stage.
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- The stage does not process deposits.
    (notDeposit : source ≠ .deposits)
    -- Nor does it process consolidations, which transfer stake.
    (notTransfer : source ≠ .consolidations)
    -- Each run of the action is a frame step, so it keeps the slot and matched balances.
    (frame : ∀ a b, action a = .ok b → Frame a b)
    -- Each run keeps each validator at its index, with its assigned epochs.
    (life : ∀ a b, action a = .ok b → RegistryLifecycle a b)
    -- Each run keeps the size of the registry.
    (size : ∀ a b, action a = .ok b → b.validators.data.size = a.validators.data.size)
    -- Each run keeps the effective balances.
    (effective : ∀ a b, action a = .ok b → EffectiveKept a b)
    -- From Electra, each run keeps the queue of pending consolidations.
    (queue : ∀ a b, action a = .ok b → .pectra ≤ fork → SamePendingQueue a b)
    -- The replay before has matched balances, and funding at most that of `s` plus its costs.
    (initial : FundingReplay extra s pre)
    -- The stage runs the action, records its event and ends at `post`.
    (ok : recordBalance source limits action pre = .ok post) :
    -- The replay after the stage keeps that bound, its event charging its balance credits.
    FundingReplay extra s post := by
  apply funding_block_record (fun a b ok => (frame a b ok).balancesMatch) _ initial ok
  intro a b matched ok
  simp only [notDeposit, notTransfer, false_and, or_self, ↓reduceIte]
  exact funding_block_kept (life a b ok) (size a b ok)
    ((frame a b ok).balancesMatch matched) (frame a b ok).slot
    (effective a b ok) (funding_sources_kept (queue a b ok))

/-- A carried stage that keeps the registry, the balances and the queue keeps the potential. -/
private theorem funding_block_carry_same {fork : Fork} {s : BeaconState preset fork}
    -- The replay before and after the stage.
    {pre post : BalanceReplay preset fork}
    -- The action of the stage.
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    -- Each run of the action is a frame step, so it keeps the slot and matched balances.
    (frame : ∀ a b, action a = .ok b → Frame a b)
    -- Each run keeps each validator at its index, with its assigned epochs.
    (life : ∀ a b, action a = .ok b → RegistryLifecycle a b)
    -- Each run keeps the size of the registry.
    (size : ∀ a b, action a = .ok b → b.validators.data.size = a.validators.data.size)
    -- Each run keeps the effective balances.
    (effective : ∀ a b, action a = .ok b → EffectiveKept a b)
    -- From Electra, each run keeps the queue of pending consolidations.
    (queue : ∀ a b, action a = .ok b → .pectra ≤ fork → SamePendingQueue a b)
    -- Each run keeps the balances.
    (balances : ∀ a b, action a = .ok b → b.balances = a.balances)
    -- The replay before has matched balances, and funding at most that of `s` plus its costs.
    (initial : FundingReplay extra s pre)
    -- The stage runs the action, records no event and ends at `post`.
    (ok : carryBalance action pre = .ok post) :
    -- The replay after the stage keeps that bound.
    FundingReplay extra s post := by
  apply funding_block_carry _ initial ok
  intro a b matched ok
  exact ⟨(frame a b ok).balancesMatch matched,
    funding_block_same ((frame a b ok).balancesMatch matched)
      (life a b ok) (size a b ok) (frame a b ok).slot
      (effective a b ok) (queue a b ok) (balances a b ok)⟩

private theorem funding_block_replay {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam)
    (matched : BalancesMatch s) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok post) : FundingReplay extra s post := by
  -- A pass that runs only from some fork binds its result, or the input before that fork.
  have passOk {c : Prop} [Decidable c] {α : Type} {a : c → Except TransitionError α}
      {b : ¬c → Except TransitionError α}
      {f : α → Except TransitionError (BalanceReplay preset fork)}
      (ok : (if h : c then a h >>= f else b h >>= f) = .ok post) :
      ∃ x, (if h : c then a h else b h) = .ok x ∧ f x = .ok post := by
    split at ok
    · rename_i h
      obtain ⟨x, first, rest⟩ := bind_ok_iff.mp ok
      exact ⟨x, by simpa only [h, ↓reduceDIte] using first, rest⟩
    · rename_i h
      obtain ⟨x, first, rest⟩ := bind_ok_iff.mp ok
      exact ⟨x, by simpa only [h, ↓reduceDIte] using first, rest⟩
  unfold blockBalanceReplay at ok
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨executed, executionOk, ok⟩ := passOk ok
  simp only [bind_ok_iff] at ok
  obtain ⟨randao, randaoOk, voted, votedOk, expected, _, _, _, proposed, proposedOk, attested,
    attestedOk, rewarded, rewardedOk, deposited, depositOk, exited, exitOk, changed, changedOk,
    ok⟩ := ok
  have headedBound : FundingReplay extra s headed := by
    apply funding_block_carry_same (fun _ _ ok => (frame_processBlockHeader ok).toFrame)
      (fun _ _ ok => registryLifecycle_processBlockHeader ok)
      (fun _ _ ok => (sameSizes_processBlockHeader ok).1)
      (fun _ _ ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; exact EffectiveKept.refl _)
      (fun _ _ ok _ => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl)
      (fun _ _ ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl)
      ⟨matched, by simp⟩ headerOk
  -- The execution part runs from Bellatrix on.
  have executedBound : FundingReplay extra s executed := by
    split at executionOk
    · exact funding_block_record_kept (by decide) (by decide)
        (fun _ _ ok => (frame_processBlockExecution ok).toFrame)
        (fun _ _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
        (fun _ _ ok => congrArg (·.data.size) (processBlockExecution_validators ok))
        (fun _ _ ok => effectiveKept_data
          (congrArg (·.data) (processBlockExecution_validators ok)))
        (fun _ _ ok _ => SamePendingQueue.blockExecution ok) headedBound executionOk
    · cases executionOk
      exact headedBound
  have randaoBound : FundingReplay extra s randao := by
    apply funding_block_carry_same (fun _ _ ok => (frame_processRandao ok).toFrame)
      (fun _ _ ok => registryLifecycle_processRandao ok)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ :=
        processRandao_eq ok; rfl)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ :=
        processRandao_eq ok; exact EffectiveKept.refl _)
      (fun _ _ ok _ => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        rfl)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ :=
        processRandao_eq ok; rfl) executedBound randaoOk
  have votedBound : FundingReplay extra s voted := by
    apply funding_block_carry_same (fun _ _ ok => (frame_processEth1Data ok).toFrame)
      (fun _ _ ok => registryLifecycle_processEth1Data ok)
      (fun _ _ ok => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq])
      (fun _ _ ok => by
        obtain ⟨_, _, eq⟩ := processEth1Data_eq ok
        rw [← eq]; exact EffectiveKept.refl _)
      (fun _ _ ok _ => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq]; rfl)
      (fun _ _ ok => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq])
      randaoBound votedOk
  have proposedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ sl _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => (frame_processProposerSlashing ok).toFrame)
      (fun _ _ ok => registryLifecycle_processProposerSlashing ok)
      (fun _ _ ok => (sameSizes_processProposerSlashing ok).1)
      (fun _ _ ok => effectiveKept_proposerSlashing ok)
      (fun _ _ ok _ => SamePendingQueue.proposer ok) h ok) votedBound proposedOk
  have attestedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ sl _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => (frame_processAttesterSlashing ok).toFrame)
      (fun _ _ ok => registryLifecycle_processAttesterSlashing ok)
      (fun _ _ ok => (sameSizes_processAttesterSlashing ok).1)
      (fun _ _ ok => effectiveKept_attesterSlashing ok)
      (fun _ _ ok _ => SamePendingQueue.attester ok) h ok) proposedBound attestedOk
  have rewardedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ att _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => frame_processAttestation ok)
      (fun _ _ ok => registryLifecycle_processAttestation ok)
      (fun _ _ ok => (sameSizes_processAttestation ok).1)
      (fun _ _ ok => effectiveKept_data (by rw [(processAttestation_registry ok).1]))
      (fun _ _ ok electra => SamePendingQueue.attestation electra ok) h ok) attestedBound
      rewardedOk
  have depositedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ dep _ h ok => funding_block_record
      (fun _ _ ok => balancesMatch_processDeposit ok)
      (fun _ _ h ok => by simpa using funding_block_deposit h ok) h ok)
    rewardedBound depositOk
  have exitOne {a b : BeaconState preset fork} {signed : SignedVoluntaryExit}
      (h : BalancesMatch a) (ok : processVoluntaryExit config checks a signed = .ok b) :
      BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra) := by
    exact ⟨(frame_processVoluntaryExit ok).balancesMatch h,
      funding_block_same ((frame_processVoluntaryExit ok).balancesMatch h)
        (registryLifecycle_processVoluntaryExit ok) (sameSizes_processVoluntaryExit ok).1
        (frame_processVoluntaryExit ok).slot (effectiveKept_voluntaryExit ok)
        (fun _ => SamePendingQueue.voluntary ok)
        (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq
          (processVoluntaryExit_initiates ok)).1⟩
  have exitedBound := funding_block_carry
    (fun _ _ h ok => funding_block_fold (fun _ _ _ h ok => exitOne h ok) h
      (by simpa only [← Array.foldlM_toList] using ok)) depositedBound exitOk
  have blsOne {a b : BeaconState preset fork} {signed : SignedBLSToExecutionChange}
      (h : BalancesMatch a) (ok : processBlsToExecutionChange config checks a signed = .ok b) :
      BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra) := by
    exact ⟨(frame_processBlsToExecutionChange ok).balancesMatch h,
      funding_block_same ((frame_processBlsToExecutionChange ok).balancesMatch h)
        (registryLifecycle_processBlsToExecutionChange ok)
        (sameSizes_processBlsToExecutionChange ok).1
        (frame_processBlsToExecutionChange ok).slot (effectiveKept_blsChange ok)
        (fun _ => SamePendingQueue.bls ok) (coverage_bls ok)⟩
  have changedBound : FundingReplay extra s changed := by
    apply funding_block_carry _ exitedBound changedOk
    intro a b matched action
    unfold processBlsToExecutionChanges at action
    exact funding_block_fold (fun _ _ _ h ok => blsOne h ok) matched
      (by simpa only [← Array.foldlM_toList] using action)
  -- The sync aggregate, which runs from Altair to Heze, ends the replay.
  have synced {requested : BalanceReplay preset fork} (initial : FundingReplay extra s requested)
      (ok : (if altair : .altair ≤ fork ∧ fork < .pq then
        recordBalance .sync syncAggregateLimits
          (processSyncAggregate config checks · altair (block.body.syncAggregate altair))
          requested
        else pure requested) = .ok post) : FundingReplay extra s post := by
    split at ok
    · exact funding_block_record_kept (by decide) (by decide)
        (fun _ _ ok => (frame_processSyncAggregate ok).toFrame)
        (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
        (fun _ _ ok => (sameSizes_processSyncAggregate ok).1)
        (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact effectiveKept_data)
        (fun _ _ ok _ => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; rfl) initial ok
    · cases ok
      exact initial
  -- The execution requests run from Electra on.
  split at ok
  · rename_i electra
    simp only [bind_ok_iff] at ok
    obtain ⟨deposits, depositRequestOk, withdrawals, withdrawalOk, requested, consolidations,
      ok⟩ := ok
    have requestOne {a b : BeaconState preset fork} {request : DepositRequest}
        (ok : processDepositRequest a electra request = .ok b) :
        b.validators = a.validators ∧ b.balances = a.balances :=
      ⟨validators_processDepositRequest ok, balances_processDepositRequest ok⟩
    have depositsBound : FundingReplay extra s deposits := by
      apply funding_block_carry _ changedBound depositRequestOk
      intro a b h ok
      exact funding_block_fold (fun _ _ _ h ok =>
          ⟨(frame_processDepositRequest ok).balancesMatch h,
          funding_block_same ((frame_processDepositRequest ok).balancesMatch h)
            (registryLifecycle_processDepositRequest ok)
            (congrArg (·.data.size) (requestOne ok).1) (frame_processDepositRequest ok).slot
            (effectiveKept_data (congrArg (·.data) (requestOne ok).1))
            (fun _ => SamePendingQueue.depositRequest ok) (requestOne ok).2⟩)
        h (by simpa only [← Array.foldlM_toList] using ok)
    have withdrawalsBound : FundingReplay extra s withdrawals := by
      apply funding_block_carry _ depositsBound withdrawalOk
      intro a b h ok
      exact funding_block_fold (fun _ _ _ h ok =>
          ⟨(frame_processWithdrawalRequest ok).balancesMatch h,
            funding_block_same ((frame_processWithdrawalRequest ok).balancesMatch h)
              (registryLifecycle_processWithdrawalRequest ok)
              (sameSizes_processWithdrawalRequest ok).1
              (frame_processWithdrawalRequest ok).slot (effectiveKept_withdrawalRequest ok)
              (fun _ => SamePendingQueue.withdrawalRequest ok)
              (coverage_withdrawal_request ok)⟩)
        h (by simpa only [← Array.foldlM_toList] using ok)
    have requestedBound := foldlM_ok_invariant (FundingReplay extra s)
      (fun _ request _ h ok => funding_block_record
        (fun _ _ ok => (frame_processConsolidationRequest ok).balancesMatch)
        (fun a b h ok => by
          simpa using funding_block_change (registryLifecycle_processConsolidationRequest ok)
            (sameSizes_processConsolidationRequest ok).1
            ((frame_processConsolidationRequest ok).balancesMatch h)
            (frame_processConsolidationRequest ok).slot (effectiveKept_consolidationRequest ok)
            (by simpa only [fundingSources, electra, ↓reduceDIte] using
              funding_request_support ok)) h ok) withdrawalsBound consolidations
    exact synced requestedBound ok
  · exact synced changedBound (by simpa using ok)

/-- A step that keeps the registry, the balances, the slot and the queue keeps the potential. -/
private theorem fundingPotential_same {fork : Fork} {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (balances : b.balances = a.balances)
    (slot : b.slot = a.slot) (queue : b.pendingConsolidations = a.pendingConsolidations) :
    fundingPotential b (fundingSources b ++ extra) =
      fundingPotential a (fundingSources a ++ extra) := by
  simp only [fundingPotential, fundingSources, effectiveAt, actualBalanceAt, getCurrentEpoch,
    validators, balances, slot, queue]
  rfl

/-- A consolidation request lowers no balance, so it does not raise the potential. -/
private theorem funding_consolidation_request {fork : Fork} {a b : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} (matched : BalancesMatch a)
    (ok : processConsolidationRequest config a electra request = .ok b) :
    BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
      fundingPotential a (fundingSources a ++ extra) := by
  have matchedB := (frame_processConsolidationRequest ok).balancesMatch matched
  have bound := funding_block_change (extra := extra)
    (registryLifecycle_processConsolidationRequest ok)
    (sameSizes_processConsolidationRequest ok).1 matchedB
    (frame_processConsolidationRequest ok).slot (effectiveKept_consolidationRequest ok)
    (by simpa only [fundingSources, electra, ↓reduceDIte] using funding_request_support ok)
  -- Each balance stays or falls, so the request credits nothing.
  have zero : balanceCredits a b = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases consolidationRequest_balance ok i with same | ⟨lowered, -⟩
    · omega
    · rw [lowered]
      exact Nat.sub_eq_zero_of_le (min_le_left _ _)
  exact ⟨matchedB, by omega⟩

/-- From Gloas, the replay of the payload of the parent does not raise the potential.

Its consolidation requests only lower balances, and its other stages keep them. -/
private theorem funding_parent_replay {fork : Fork} {s : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    {pre post : BalanceReplay preset fork} (initial : FundingReplay extra s pre)
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    FundingReplay extra s post := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · rename_i empty
    cases ok
    rcases processParentExecutionPayload_ok parentedOk with ⟨-, -, rfl⟩ | ⟨full, -⟩
    · exact initial
    · exact absurd full empty
  obtain ⟨carried, carriedOk, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨recorded, recordedOk, last⟩ := bind_ok_iff.mp rest
  have carriedBound : FundingReplay extra s carried := by
    apply funding_block_carry _ initial carriedOk
    intro a b matched step
    simp only [bind_ok_iff] at step
    obtain ⟨settled, settledOk, deposited, depositsOk, withdrawalsOk⟩ := step
    -- The payment of the builder writes only the queues of builders.
    have settledBound : BalancesMatch settled ∧ fundingPotential settled
        (fundingSources settled ++ extra) ≤ fundingPotential a (fundingSources a ++ extra) := by
      rw [settleParentPayment_eq settledOk]
      exact ⟨matched, (fundingPotential_same rfl rfl rfl rfl).le⟩
    -- The deposit requests only queue.
    have depositsBound := funding_block_fold (extra := extra) (fun a _ b h ok =>
        ⟨(frame_processDepositRequest ok).balancesMatch h,
          funding_block_same ((frame_processDepositRequest ok).balancesMatch h)
            (registryLifecycle_processDepositRequest ok)
            (congrArg (·.data.size) (validators_processDepositRequest ok))
            (frame_processDepositRequest ok).slot
            (effectiveKept_data (congrArg (·.data) (validators_processDepositRequest ok)))
            (fun _ => SamePendingQueue.depositRequest ok) (balances_processDepositRequest ok)⟩)
      settledBound.1 depositsOk
    -- The withdrawal requests keep the balances.
    have withdrawalsBound := funding_block_fold (extra := extra) (fun a _ b h ok =>
        ⟨(frame_processWithdrawalRequest ok).balancesMatch h,
          funding_block_same ((frame_processWithdrawalRequest ok).balancesMatch h)
            (registryLifecycle_processWithdrawalRequest ok)
            (sameSizes_processWithdrawalRequest ok).1
            (frame_processWithdrawalRequest ok).slot (effectiveKept_withdrawalRequest ok)
            (fun _ => SamePendingQueue.withdrawalRequest ok)
            (coverage_withdrawal_request ok)⟩)
      depositsBound.1 withdrawalsOk
    exact ⟨withdrawalsBound.1,
      withdrawalsBound.2.trans (depositsBound.2.trans settledBound.2)⟩
  -- Each consolidation request is charged with the excess of its source, and raises nothing.
  have recordedBound : FundingReplay extra s recorded :=
    foldlM_ok_invariant (b := carried) (b' := recorded) (fun p => FundingReplay extra s p)
      (fun _ _ _ h step => by
        apply funding_block_record
          (fun a b ok h => (funding_consolidation_request (extra := extra) h ok).1) _ h step
        intro a b h ok
        simp only [reduceCtorEq, false_and, or_self, ↓reduceIte]
        exact (funding_consolidation_request h ok).2.trans (Nat.le_add_right _ _))
      carriedBound recordedOk
  apply funding_block_carry _ recordedBound last
  intro a b matched step
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨builderDeposited, buildersOk, exited, exitsOk, registered, registeredOk,
    requested, requestedOk, bits, -, rfl⟩ := step
  -- The requests of builders write only the registry of builders.
  have buildersBound := funding_block_fold (extra := extra) (fun a _ b h ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨h, (fundingPotential_same rfl rfl rfl rfl).le⟩) matched buildersOk
  have exitsBound := funding_block_fold (extra := extra) (fun a _ b h ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact ⟨h, (fundingPotential_same rfl rfl rfl rfl).le⟩) buildersBound.1 exitsOk
  -- At Heze the PQ registrations write only their records.
  have registeredBound : BalancesMatch registered ∧ fundingPotential registered
      (fundingSources registered ++ extra) ≤
        fundingPotential exited (fundingSources exited ++ extra) := by
    obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registeredOk
    exact ⟨exitsBound.1, (fundingPotential_same rfl rfl rfl rfl).le⟩
  -- From PQ each voluntary exit request starts an exit at most, and keeps the balances.
  have requestedBound := processParentVoluntaryExits_rel
    (fun a b => BalancesMatch a → BalancesMatch b ∧
      fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra))
    (fun _ h => ⟨h, Nat.le_refl _⟩)
    (fun one two h => ⟨(two (one h).1).1, (two (one h).1).2.trans (one h).2⟩)
    (fun {a b _ _} ok h => by
      have balances : b.balances = a.balances := by
        rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, -, exited⟩
        · rfl
        · exact (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq exited).1
      exact ⟨(frame_processVoluntaryExitRequest ok).balancesMatch h,
        funding_block_same ((frame_processVoluntaryExitRequest ok).balancesMatch h)
          (registryLifecycle_processVoluntaryExitRequest ok)
          (sameSizes_processVoluntaryExitRequest ok).1
          (frame_processVoluntaryExitRequest ok).slot (effectiveKept_voluntaryExitRequest ok)
          (fun _ => SamePendingQueue.voluntaryExitRequest ok) balances⟩)
    requestedOk registeredBound.1
  -- The record of the payload writes only its bit and the latest block hash.
  exact ⟨requestedBound.1, (fundingPotential_same rfl rfl rfl rfl).le.trans
    (requestedBound.2.trans (registeredBound.2.trans (exitsBound.2.trans buildersBound.2)))⟩

/-- From Gloas, the funding replay of a block, stage by stage. -/
private theorem funding_block_replay_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork)
    (matched : BalancesMatch s) (engine : ExecutionEngine preset fork)
    (block : BeaconBlock preset fork) {post : BalanceReplay preset fork}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok post) : FundingReplay extra s post := by
  unfold gloasBlockBalanceReplay at ok
  obtain ⟨paid, paidOk, ok⟩ := bind_ok_iff.mp ok
  -- Each consolidation request of the parent is charged with the excess of its source.
  have paidBound : FundingReplay extra s paid :=
    funding_parent_replay ⟨matched, by simp⟩ paidOk
  obtain ⟨headed, headerOk, ok⟩ := bind_ok_iff.mp ok
  have headedBound : FundingReplay extra s headed := by
    apply funding_block_carry_same (fun _ _ ok => (frame_processBlockHeader ok).toFrame)
      (fun _ _ ok => registryLifecycle_processBlockHeader ok)
      (fun _ _ ok => (sameSizes_processBlockHeader ok).1)
      (fun _ _ ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; exact EffectiveKept.refl _)
      (fun _ _ ok _ => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl)
      (fun _ _ ok => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl)
      paidBound headerOk
  obtain ⟨executed, executionOk, ok⟩ := bind_ok_iff.mp ok
  have executedBound : FundingReplay extra s executed :=
    funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => (frame_processBlockExecution ok).toFrame)
      (fun _ _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
      (fun _ _ ok => congrArg (·.data.size) (processBlockExecution_validators ok))
      (fun _ _ ok => effectiveKept_data
        (congrArg (·.data) (processBlockExecution_validators ok)))
      (fun _ _ ok _ => SamePendingQueue.blockExecution ok) headedBound executionOk
  obtain ⟨randao, randaoOk, ok⟩ := bind_ok_iff.mp ok
  have randaoBound : FundingReplay extra s randao := by
    apply funding_block_carry_same (fun _ _ ok => (frame_processRandao ok).toFrame)
      (fun _ _ ok => registryLifecycle_processRandao ok)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ := processRandao_eq ok; exact EffectiveKept.refl _)
      (fun _ _ ok _ => by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl)
      (fun _ _ ok => by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl) executedBound randaoOk
  obtain ⟨voted, votedOk, ok⟩ := bind_ok_iff.mp ok
  -- The vote on the deposit contract runs only before Heze.
  have votedBound : FundingReplay extra s voted := by
    split at votedOk
    · apply funding_block_carry_same (fun _ _ ok => (frame_processEth1Data ok).toFrame)
        (fun _ _ ok => registryLifecycle_processEth1Data ok)
        (fun _ _ ok => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq])
        (fun _ _ ok => by
          obtain ⟨_, _, eq⟩ := processEth1Data_eq ok
          rw [← eq]; exact EffectiveKept.refl _)
        (fun _ _ ok _ => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq]; rfl)
        (fun _ _ ok => by obtain ⟨_, _, eq⟩ := processEth1Data_eq ok; rw [← eq])
        randaoBound votedOk
    · cases votedOk
      exact randaoBound
  obtain ⟨proposed, proposedOk, ok⟩ := bind_ok_iff.mp ok
  have proposedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ sl _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => (frame_processProposerSlashing ok).toFrame)
      (fun _ _ ok => registryLifecycle_processProposerSlashing ok)
      (fun _ _ ok => (sameSizes_processProposerSlashing ok).1)
      (fun _ _ ok => effectiveKept_proposerSlashing ok)
      (fun _ _ ok _ => SamePendingQueue.proposer ok) h ok) votedBound proposedOk
  obtain ⟨attested, attestedOk, ok⟩ := bind_ok_iff.mp ok
  have attestedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ sl _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => (frame_processAttesterSlashing ok).toFrame)
      (fun _ _ ok => registryLifecycle_processAttesterSlashing ok)
      (fun _ _ ok => (sameSizes_processAttesterSlashing ok).1)
      (fun _ _ ok => effectiveKept_attesterSlashing ok)
      (fun _ _ ok _ => SamePendingQueue.attester ok) h ok) proposedBound attestedOk
  obtain ⟨rewarded, rewardedOk, ok⟩ := bind_ok_iff.mp ok
  have rewardedBound := foldlM_ok_invariant (FundingReplay extra s)
    (fun _ att _ h ok => funding_block_record_kept (by decide) (by decide)
      (fun _ _ ok => frame_processAttestation ok)
      (fun _ _ ok => registryLifecycle_processAttestation ok)
      (fun _ _ ok => (sameSizes_processAttestation ok).1)
      (fun _ _ ok => effectiveKept_data (by rw [(processAttestation_registry ok).1]))
      (fun _ _ ok electra => SamePendingQueue.attestation electra ok) h ok) attestedBound
      rewardedOk
  obtain ⟨exited, exitOk, ok⟩ := bind_ok_iff.mp ok
  have exitOne {a b : BeaconState preset fork} {signed : SignedVoluntaryExit}
      (h : BalancesMatch a) (ok : processVoluntaryExit config checks a signed = .ok b) :
      BalancesMatch b ∧ fundingPotential b (fundingSources b ++ extra) ≤
        fundingPotential a (fundingSources a ++ extra) :=
    ⟨(frame_processVoluntaryExit ok).balancesMatch h,
      funding_block_same ((frame_processVoluntaryExit ok).balancesMatch h)
        (registryLifecycle_processVoluntaryExit ok) (sameSizes_processVoluntaryExit ok).1
        (frame_processVoluntaryExit ok).slot (effectiveKept_voluntaryExit ok)
        (fun _ => SamePendingQueue.voluntary ok)
        (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq
          (processVoluntaryExit_initiates ok)).1⟩
  have exitedBound := funding_block_carry
    (fun _ _ h ok => funding_block_fold (fun _ _ _ h ok => exitOne h ok) h
      (by simpa only [← Array.foldlM_toList] using ok)) rewardedBound exitOk
  obtain ⟨changed, changedOk, ok⟩ := bind_ok_iff.mp ok
  have changedBound : FundingReplay extra s changed := by
    apply funding_block_carry _ exitedBound changedOk
    intro a b matched action
    unfold processBlsToExecutionChanges at action
    exact funding_block_fold (fun _ _ _ h ok =>
        ⟨(frame_processBlsToExecutionChange ok).balancesMatch h,
          funding_block_same ((frame_processBlsToExecutionChange ok).balancesMatch h)
            (registryLifecycle_processBlsToExecutionChange ok)
            (sameSizes_processBlsToExecutionChange ok).1
            (frame_processBlsToExecutionChange ok).slot (effectiveKept_blsChange ok)
            (fun _ => SamePendingQueue.bls ok) (coverage_bls ok)⟩) matched
        (by simpa only [← Array.foldlM_toList] using action)
  obtain ⟨witnessed, witnessedOk, ok⟩ := bind_ok_iff.mp ok
  -- A payload attestation changes nothing in the state.
  have witnessedBound : FundingReplay extra s witnessed := by
    apply funding_block_carry _ changedBound witnessedOk
    intro a b matched action
    have same : b = a := foldlM_ok_rel (fun a b : BeaconState preset fork => b = a)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => processPayloadAttestation_eq ok)
      (by simpa only [← Array.foldlM_toList] using action)
    subst same
    exact ⟨matched, Nat.le_refl _⟩
  -- The sync aggregate ends the replay; from PQ there is none.
  split at ok
  swap
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact witnessedBound
  exact funding_block_record_kept (by decide) (by decide)
    (fun _ _ ok => (frame_processSyncAggregate ok).toFrame)
    (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact .of_data rfl)
    (fun _ _ ok => (sameSizes_processSyncAggregate ok).1)
    (fun _ _ ok => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; exact effectiveKept_data)
    (fun _ _ ok _ => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; rfl) witnessedBound ok

/-- A block preserves funding except for its recorded external credits. -/
theorem funding_block_extra {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The state `s` has one balance for each validator.
    (matched : BalancesMatch s)
    -- The execution engine and the block to process.
    (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
    -- The block takes the state `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t)
    -- The balance events that the replay of the block records.
    (events : List (BalanceEvent preset))
    -- The replay of the block ends at `t` with those events.
    (replayed : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok (t, events)) :
    -- The funding at `t`, with fixed `extra` supports kept through the block, plus the carry.
    fundingPotential t (fundingSources t ++ extra) + fundingCarry ⟨fork, t⟩ ≤
      -- It is at most the same sum at `s`, plus the funding credits of the events.
      fundingPotential s (fundingSources s ++ extra) + fundingCarry ⟨fork, s⟩ +
        (events.map fundingCredit).sum := by
  -- Its validated consolidation requests retain support, funding nothing.
  have bound := (funding_block_replay (extra := extra) early matched engine block replayed).2
  change fundingPotential t (fundingSources t ++ extra) ≤
    fundingPotential s (fundingSources s ++ extra) + (events.map funding_block_cost).sum at bound
  have costs := funding_block_cost_le
    (blockBalanceReplay_bounded early engine block matched replayed)
  change (events.map funding_block_cost).sum ≤ (events.map fundingCredit).sum at costs
  have carry := depositCarry_processBlock ok
  have same : fundingCarry ⟨fork, t⟩ = fundingCarry ⟨fork, s⟩ := by
    simp only [fundingCarry, carry]
  rw [same]
  omega


/-- A block preserves funding except for its recorded external credits. -/
theorem funding_block {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The state `s` has one balance for each validator.
    (matched : BalancesMatch s)
    -- The execution engine and the block to process.
    (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
    -- The block takes the state `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t)
    -- The balance events that the replay of the block records.
    (events : List (BalanceEvent preset))
    -- The replay of the block ends at `t` with those events.
    (replayed : blockBalanceReplay (config := config) (checks := checks)
      early engine s block = .ok (t, events)) :
    -- The funded stake plus the deposit carry grows by at most the funding credits of the events.
    fundedStake ⟨fork, t⟩ + fundingCarry ⟨fork, t⟩ ≤
      fundedStake ⟨fork, s⟩ + fundingCarry ⟨fork, s⟩ + (events.map fundingCredit).sum := by
  -- Its validated consolidation requests retain support, funding nothing.
  rw [← fundingPotential_eq s, ← fundingPotential_eq t]
  simpa only [List.append_nil] using
    funding_block_extra (extra := []) early matched engine block ok events replayed

/-- From Gloas, a block preserves funding except for its recorded external credits. -/
theorem funding_block_extra_gloas {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state `s` has one balance for each validator.
    (matched : BalancesMatch s)
    -- The execution engine and the block to process.
    (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
    -- The block takes the state `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t)
    -- The balance events that the replay of the block records.
    (events : List (BalanceEvent preset))
    -- The replay, with the payload of the parent first, ends at `t` with those events.
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok (t, events)) :
    -- The funding at `t`, with fixed `extra` supports kept through the block, plus the carry.
    fundingPotential t (fundingSources t ++ extra) + fundingCarry ⟨fork, t⟩ ≤
      -- It is at most the same sum at `s`, plus the funding credits of the events.
      fundingPotential s (fundingSources s ++ extra) + fundingCarry ⟨fork, s⟩ +
        (events.map fundingCredit).sum := by
  have bound := (funding_block_replay_gloas (extra := extra) gloas matched engine block
    replayed).2
  change fundingPotential t (fundingSources t ++ extra) ≤
    fundingPotential s (fundingSources s ++ extra) + (events.map funding_block_cost).sum at bound
  have costs := funding_block_cost_le
    (gloasBlockBalanceReplay_bounded gloas engine block matched replayed)
  change (events.map funding_block_cost).sum ≤ (events.map fundingCredit).sum at costs
  have carry := depositCarry_processBlock ok
  have same : fundingCarry ⟨fork, t⟩ = fundingCarry ⟨fork, s⟩ := by
    simp only [fundingCarry, carry]
  rw [same]
  omega

/-- From Gloas, a block preserves funding except for its recorded external credits. -/
theorem funding_block_gloas {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state `s` has one balance for each validator.
    (matched : BalancesMatch s)
    -- The execution engine and the block to process.
    (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork)
    -- The block takes the state `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t)
    -- The balance events that the replay of the block records.
    (events : List (BalanceEvent preset))
    -- The replay, with the payload of the parent first, ends at `t` with those events.
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      gloas engine s block = .ok (t, events)) :
    -- The funded stake plus the deposit carry grows by at most the funding credits of the events.
    fundedStake ⟨fork, t⟩ + fundingCarry ⟨fork, t⟩ ≤
      fundedStake ⟨fork, s⟩ + fundingCarry ⟨fork, s⟩ + (events.map fundingCredit).sum := by
  rw [← fundingPotential_eq s, ← fundingPotential_eq t]
  simpa only [List.append_nil] using
    funding_block_extra_gloas (extra := []) gloas matched engine block ok events replayed

end

end EthLib.Consensus.DirectSafety
