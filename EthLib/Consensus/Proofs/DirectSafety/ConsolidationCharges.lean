module

public import EthLib.Consensus.Proofs.DirectSafety.ConsolidationPool
import all EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.List.Perm
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window

/-!
# Consolidation credits and the charges of their sources

The consolidation credits of a run are at most the departure charges of the run and their rises.

An entry pending at the start counts the larger of its source's two balances, and its increases.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

section Replay

variable {fork : Fork}

/-- The consolidation credits of a list with one more event. -/
private theorem consolidationCredits_append_single (events : List (BalanceEvent preset))
    (e : BalanceEvent preset) :
    consolidationCredits (events ++ [e]) =
      consolidationCredits events + if e.source = .consolidations then e.creditLimit else 0 := by
  rw [consolidationCredits_append]
  simp [consolidationCredits]

/-- From the start `s` of an epoch replay, the replay so far at `p`.

The queue has dropped a prefix of `n` entries, and the effective balances of `s` stay.

The consolidation credits so far are at most the dropped sources' effective balances at `s`. -/
private def ReplayQueue (s : BeaconState preset fork) (p : BalanceReplay preset fork) : Prop :=
  ∃ n, pendingQueue ⟨fork, p.1⟩ = (pendingQueue ⟨fork, s⟩).drop n ∧
    EffectiveKept s p.1 ∧ s.validators.data.size ≤ p.1.validators.data.size ∧
    consolidationCredits p.2 ≤
      (((pendingQueue ⟨fork, s⟩).take n).map fun c =>
        effectiveAt ⟨fork, s⟩ c.sourceIndex.toNat).sum

/-- A replay step that keeps the queue, the effective balances and the consolidation credits. -/
private theorem ReplayQueue.keep {s : BeaconState preset fork}
    {a b : BalanceReplay preset fork} (held : ReplayQueue s a)
    (queue : pendingQueue ⟨fork, b.1⟩ = pendingQueue ⟨fork, a.1⟩)
    (kept : EffectiveKept a.1 b.1) (grows : a.1.validators.data.size ≤ b.1.validators.data.size)
    (credits : consolidationCredits b.2 = consolidationCredits a.2) : ReplayQueue s b := by
  obtain ⟨n, dropped, effective, size, bound⟩ := held
  exact ⟨n, queue.trans dropped, EffectiveKept.trans effective kept size,
    Nat.le_trans size grows, credits ▸ bound⟩

/-- An epoch stage other than the pending consolidations keeps the replay queue. -/
private theorem ReplayQueue.edge {s : BeaconState preset fork}
    {a b : BalanceReplay preset fork} {k : EpochStage} (held : ReplayQueue s a)
    (edge : EpochStage.Edge config checks k a.1 b.1) (member : k ∈ EpochStage.prefixStages)
    (other : k ≠ .pendingConsolidations)
    (credits : consolidationCredits b.2 = consolidationCredits a.2) : ReplayQueue s b := by
  have queue : pendingQueue ⟨fork, b.1⟩ = pendingQueue ⟨fork, a.1⟩ := edge.fundingSources_eq other
  -- Registry updates and pending deposits write validators; they keep the effective balances.
  by_cases registry : k = .registry
  · subst registry
    exact held.keep queue (effectiveKept_registry edge)
      (registryLifecycle_processRegistryUpdates edge).size_le credits
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact held.keep queue (effectiveKept_pendingDeposits edge)
        (registryLifecycle_processPendingDeposits edge).size_le credits
    · exact held.keep queue (by rw [← edge]; exact EffectiveKept.refl _)
        (Nat.le_of_eq (by rw [edge])) credits
  have effective : k ≠ .effectiveBalances := by
    rintro rfl
    simp [EpochStage.prefixStages] at member
  have same := edge.validators_eq ⟨registry, deposits, effective⟩
  exact held.keep queue (effectiveKept_data (congrArg (·.data) same))
    (Nat.le_of_eq (congrArg (·.data.size) same).symm) credits

/-- The pass of pending consolidations drops the entries it reads.

Its credit limit is at most the effective balances at `s` of their sources. -/
private theorem ReplayQueue.pass {s : BeaconState preset fork} {a : BalanceReplay preset fork}
    {t : BeaconState preset fork}
    -- The queue of `a` is the queue of `s` without a prefix.
    --
    -- The replay `a` keeps the effective balances of `s`, and its registry is at least as large.
    --
    -- The credits of `a` are at most the effective balances at `s` of the dropped sources.
    (held : ReplayQueue s a)
    -- The source of each entry of the pending queue of `s` is in the registry of `s`.
    (present : ∀ c ∈ pendingQueue ⟨fork, s⟩, c.sourceIndex.toNat < s.validators.data.size)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The pass of pending consolidations takes the state of `a` to `t`.
    (ok : processPendingConsolidations a.1 electra = .ok t) :
    -- The facts hold of `t` with the events of `a` and the event of the pass.
    --
    -- Both limits of that event are the consolidations that the pass consumes.
    ReplayQueue s
      (t, a.2 ++
        [{ source := .consolidations
           before := ⟨fork, a.1⟩
           after := ⟨fork, t⟩
           creditLimit := consumedConsolidations a.1 t electra
           debitLimit := consumedConsolidations a.1 t electra }]) := by
  obtain ⟨n, dropped, effective, size, bound⟩ := held
  have validators := (processPendingConsolidations_kept ok).1
  have queue := processPendingConsolidations_fundingSources ok
  simp only [pendingQueue] at dropped present
  refine ⟨n + ((a.1.pendingConsolidations electra).data.size -
    (t.pendingConsolidations electra).data.size), ?_, ?_, ?_, ?_⟩
  · show fundingSources t = _
    rw [queue, dropped, List.drop_drop]
  · intro i inside
    have same : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, a.1⟩ i := by
      simp only [effectiveAt, validators]
    exact same.trans (effective i inside)
  · show s.validators.data.size ≤ t.validators.data.size
    rw [validators]
    exact size
  · show consolidationCredits (a.2 ++ _) ≤ _
    simp only [consolidationCredits_append_single, ↓reduceIte]
    rw [List.take_add, List.map_append, List.sum_append]
    refine Nat.add_le_add bound ?_
    -- Each entry that the pass reads moves at most its source's effective balance at `s`.
    show (((a.1.pendingConsolidations electra).data.toList.take _).map _).sum ≤ _
    rw [← fundingSources_of_electra electra, dropped]
    refine List.sum_le_sum fun c member => ?_
    have inside := present c (List.mem_of_mem_drop (List.mem_of_mem_take member))
    rw [← effective _ inside]
    simp only [effectiveAt]
    split
    · exact Nat.zero_le _
    · rename_i v found
      simp only [found, Option.map_some, Option.getD_some]
      split <;> omega

/-- A recorded pass of another source adds no consolidation credit. -/
private theorem record_credits {source : BalanceSource}
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (other : source ≠ .consolidations)
    (ok : recordBalance source limits action pre = .ok post) :
    action pre.1 = .ok post.1 ∧ consolidationCredits post.2 = consolidationCredits pre.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, t, tOk, rfl⟩ := ok
  refine ⟨tOk, ?_⟩
  rw [consolidationCredits_append_single]
  simp [other]

/-- A carried pass adds no event. -/
private theorem carry_eq
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (ok : carryBalance action pre = .ok post) :
    action pre.1 = .ok post.1 ∧ post.2 = pre.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨t, tOk, rfl⟩ := ok
  exact ⟨tOk, rfl⟩

/-- The replay of the rewards writes only balances and records no consolidation. -/
private theorem ReplayQueue.rewards {s : BeaconState preset fork}
    {a b : BalanceReplay preset fork} (held : ReplayQueue s a)
    (ok : replayRewards (config := config) a = .ok b) : ReplayQueue s b := by
  refine replayRewards_induction (ReplayQueue s) (fun prior step => ?_)
    (fun penalty prior step => ?_) held ok
  · obtain ⟨set, credits⟩ := record_credits (by decide) step
    obtain ⟨_, _, eq⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp set)
    exact prior.keep (by rw [eq]; rfl) (by rw [eq]; exact effectiveKept_data rfl)
      (Nat.le_of_eq (by rw [eq]; rfl)) credits
  · obtain ⟨set, credits⟩ := record_credits (by rcases penalty with rfl | rfl <;> decide) step
    obtain ⟨_, eq⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp set)
    exact prior.keep (by rw [eq]; rfl) (by rw [eq]; exact effectiveKept_data rfl)
      (Nat.le_of_eq (by rw [eq]; rfl)) credits

/-- The replay of an epoch drops a prefix of the queue and keeps the effective balances.

Its consolidation credits are at most the dropped sources' effective balances at its start.

That holds when the queue names only sources of the registry. -/
private theorem replayQueue_epoch {s : BeaconState preset fork} {post : BalanceReplay preset fork}
    (present : ∀ c ∈ pendingQueue ⟨fork, s⟩, c.sourceIndex.toNat < s.validators.data.size)
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ReplayQueue s post := by
  refine (epochBalanceReplay_trace ok).transport
    (fun a b : BalanceReplay preset fork => ReplayQueue s a → ReplayQueue s b)
    (fun _ => id) (fun one two held => two (one held)) ?_
    ⟨0, rfl, EffectiveKept.refl s, Nat.le_refl _, by simp [consolidationCredits]⟩
  intro k member a b step held
  have edgeOf {k : EpochStage} (other : k ≠ .pendingConsolidations) (inside : k ∈ _)
      (edge : EpochStage.Edge config checks k a.1 b.1)
      (credits : consolidationCredits b.2 = consolidationCredits a.2) : ReplayQueue s b :=
    held.edge edge inside other credits
  cases k <;> simp only [epochReplayAction] at step
  case justification =>
    obtain ⟨edge, events⟩ := carry_eq step
    exact edgeOf (by decide) member edge (by rw [events])
  case registry =>
    obtain ⟨edge, events⟩ := carry_eq step
    exact edgeOf (by decide) member edge (by rw [events])
  case inactivity =>
    split at step
    · rename_i altair
      obtain ⟨edge, events⟩ := carry_eq step
      exact edgeOf (by decide) member (by simp only [EpochStage.Edge, altair]; exact edge)
        (by rw [events])
    · cases step; exact held
  case eth1Reset =>
    split at step
    · rename_i before
      obtain ⟨edge, events⟩ := carry_eq step
      exact edgeOf (by decide) member (by simp only [EpochStage.Edge, before]; exact edge)
        (by rw [events])
    · cases step; exact held
  case rewards => exact held.rewards step
  case slashings =>
    obtain ⟨edge, credits⟩ := record_credits (by decide) step
    exact edgeOf (by decide) member edge credits
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨deposited, depositedOk, rfl⟩ := step
      exact edgeOf (by decide) member (by simp only [EpochStage.Edge, electra]; exact depositedOk)
        (by rw [consolidationCredits_append_single]; simp)
    · cases step; exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨consolidated, consolidatedOk, rfl⟩ := step
      exact held.pass present electra consolidatedOk
    · cases step; exact held
  all_goals simp [EpochStage.prefixStages] at member

end Replay

section Slot

/-- A slot drops a prefix of the queue.

Its consolidation credits are at most the dropped sources' effective balances at its start.

That holds when the queue names only sources of the registry. -/
private theorem slot_queue {m m' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok m')
    (present : ∀ c ∈ pendingQueue m, c.sourceIndex.toNat < m.state.validators.data.size) :
    ∃ n, pendingQueue m' = (pendingQueue m).drop n ∧
      ∀ events, (Step.slot ok).balanceEvents = .ok events →
        consolidationCredits events ≤
          (((pendingQueue m).take n).map fun c => effectiveAt m c.sourceIndex.toNat).sum := by
  obtain ⟨advanced, advancedOk, upgradesOk⟩ := bind_ok_iff.mp ok
  have upgraded : pendingQueue m' = pendingQueue ⟨m.fork, advanced⟩ :=
    processUpgrades_fundingSources upgradesOk
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  -- Caching the slot keeps the queue and the registry.
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedQueue : pendingQueue ⟨m.fork, run.cached⟩ = pendingQueue m := by
    rw [cachedEq]; rfl
  have cachedValidators : run.cached.validators = m.state.validators := by
    rw [cachedEq]
  have cachedEffective (i : Nat) : effectiveAt ⟨m.fork, run.cached⟩ i = effectiveAt m i := by
    simp only [effectiveAt, cachedValidators]
  have presentCached : ∀ c ∈ pendingQueue ⟨m.fork, run.cached⟩,
      c.sourceIndex.toNat < run.cached.validators.data.size := by
    rw [cachedQueue, cachedValidators]
    exact present
  -- No crossing records a consolidation.
  have noCrossing {crossings : List (BalanceEvent preset)}
      (crossingOk : upgradeBalanceReplay (config := config) (checks := checks)
        ⟨m.fork, advanced⟩ = .ok crossings) : consolidationCredits crossings = 0 :=
    consolidationCredits_eq_zero fun e inside =>
      (upgradeBalanceReplay_crossing crossingOk e inside).symm ▸ by decide
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨notLast, same⟩
  · -- At the last slot of an epoch, the replay before the payments drops a prefix.
    obtain ⟨middle, paid, head, paidOk, tail⟩ := processEpoch_cut .payments epochOk
    rw [show EpochStage.stagesBefore .payments = EpochStage.prefixStages from rfl] at head
    have cutOk : epochBeforePayments config checks run.cached = .ok middle :=
      (epochBeforePayments_eq_run config checks run.cached).trans
        (EpochTrace.run_ok_iff.mpr head)
    obtain ⟨recorded, recordOk⟩ := epochBalanceReplay_before cutOk
    obtain ⟨n, dropped, -, -, bound⟩ := replayQueue_epoch presentCached recordOk
    -- The payments and the stages after them keep the queue.
    have paidQueue : pendingQueue ⟨m.fork, paid⟩ = pendingQueue ⟨m.fork, middle⟩ :=
      (EpochStage.action_cases.mp paidOk).fundingSources_eq (by decide)
    have resultQueue : pendingQueue m' = pendingQueue ⟨m.fork, middle⟩ := by
      rw [upgraded, advancedEq]
      exact (tail.fundingSources_eq fun k member => by
        rintro rfl
        exact absurd member (by decide)).trans paidQueue
    refine ⟨n, by rw [resultQueue, dropped, cachedQueue], fun events replayed => ?_⟩
    obtain ⟨advanced', cached', crossings, advancedOk', -, cachedOk', crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    obtain rfl := Except.ok.inj (advancedOk'.symm.trans advancedOk)
    obtain rfl := Except.ok.inj (cachedOk'.symm.trans run.cachedOk)
    rcases split with ⟨-, rfl⟩ | ⟨middle', -, -, recorded', recordOk', -, -, -, -, -, -, -,
      rfl, -⟩
    · rw [noCrossing crossingOk]
      exact Nat.zero_le _
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj (recordOk'.symm.trans recordOk))
      rw [consolidationCredits_append, noCrossing crossingOk, Nat.add_zero, ← cachedQueue]
      refine bound.trans (Nat.le_of_eq ?_)
      congr 1
      exact List.map_congr_left fun c _ => cachedEffective _
  · -- Inside an epoch, the slot keeps the queue and records only crossings.
    refine ⟨0, ?_, fun events replayed => ?_⟩
    · rw [upgraded, advancedEq, List.drop_zero, ← cachedQueue]
      simp only [AdvanceSlotRun.result, same]
      rfl
    · obtain ⟨advanced', cached', crossings, advancedOk', -, cachedOk', crossingOk, split⟩ :=
        Step.balanceEvents_slot_any_fork ok replayed
      obtain rfl := Except.ok.inj (advancedOk'.symm.trans advancedOk)
      rcases split with ⟨-, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, next, nextEq, -, last,
        -⟩
      · rw [noCrossing crossingOk]
        exact Nat.zero_le _
      · have equal : next = run.next :=
          UInt64.toNat_inj.mp (nextEq.trans run.next_toNat.symm)
        exact absurd (equal ▸ last) notLast

end Slot

section Block

/-- A block appends entries to the queue, each with a charge of its source in the block. -/
private theorem block_queue {fork : Fork} {s t : BeaconState preset fork}
    -- A block, signed, comes with an engine to check its payload.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Each new entry comes with a departure charge.
    ∃ added : List (PendingConsolidation × DepartureCharge),
      -- The queue of `t` is that of `s` with the new entries appended.
      pendingQueue ⟨fork, t⟩ = pendingQueue ⟨fork, s⟩ ++ added.map (·.1) ∧
      -- The charges are distinct.
      (added.map (·.2)).Nodup ∧
      -- Each charge is a departure charge of the block.
      ∀ p ∈ added, p.2 ∈ (Step.block engine signed due ok).departureCharges ∧
        -- It is the charge of the source of its entry.
        p.2.index = p.1.sourceIndex.toNat := by
  by_cases electra : .pectra ≤ fork
  swap
  · refine ⟨[], by simp [pendingQueue, fundingSources, electra], List.nodup_nil, by simp⟩
  obtain ⟨-, appends⟩ := ConsolidationQueueRise.applySignedBlock_appends electra delay ok
  obtain ⟨added, queue, fresh, unset, apart⟩ := appends electra
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  have active := activeKept_processBlock run.processedOk
  -- Each new source was active at the start of the block, so it was there with no exit.
  have charged : ∀ c ∈ added, ∃ v w, s.validators.data[c.sourceIndex.toNat]? = some v ∧
      run.processed.validators.data[c.sourceIndex.toNat]? = some w ∧
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro c member
    obtain ⟨w, read, later, assigned, activated⟩ := fresh c member
    have activeAfter : isActiveAt run.processed (getCurrentEpoch s) c.sourceIndex.toNat = true :=
      isActiveAt_eq_true_iff.mpr ⟨w, read, by simp [isActiveValidator, activated, later]⟩
    rw [active _ (getCurrentEpoch_le_activityFixedEpoch s)] at activeAfter
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp activeAfter
    exact ⟨v, w, found, read, unset c member v found, assigned⟩
  let charge (c : PendingConsolidation) : DepartureCharge :=
    ⟨c.sourceIndex.toNat,
      ((run.processed.validators.data[c.sourceIndex.toNat]?).map (·.exitEpoch.toNat)).getD 0,
      effectiveAt ⟨fork, s⟩ c.sourceIndex.toNat⟩
  refine ⟨added.map fun c => (c, charge c), ?_, ?_, ?_⟩
  · simp only [pendingQueue, fundingSources, electra, ↓reduceDIte, List.map_map]
    rw [show List.map ((fun x => x.1) ∘ fun c => (c, charge c)) added = added from by
      simp [Function.comp_def]]
    exact queue
  · -- The charges name distinct sources.
    rw [List.map_map]
    refine List.Nodup.of_map (·.index) ?_
    have distinct := List.Nodup.map (fun a b same => UInt64.toNat_inj.mp same) apart
    simpa [List.map_map, Function.comp_def, charge] using distinct
  · intro p member
    obtain ⟨c, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨v, w, found, read, unsetV, assigned⟩ := charged c inside
    refine ⟨?_, rfl⟩
    have mem := (Step.block engine signed due ok).mem_departureCharges found read unsetV assigned
    simpa [charge, read, effectiveAt, found] using mem

end Block

section Run

variable {w : ForkedBeaconState preset}

/-- The bound of one entry of the queue along a run from `w`.

An entry pending at `w` counts the larger of its source's effective balance and balance at `w`.

An entry that the run queues counts the departure charge of its source.

Each adds the source's balance above it at `w`, if any, and the source's increases along the run.
-/
private def entryBound {m : ForkedBeaconState preset} (run : Run config checks w m) :
    PendingConsolidation × Option DepartureCharge → Nat
  | (c, none) => max (effectiveAt w c.sourceIndex.toNat) (actualBalanceAt w c.sourceIndex.toNat) +
      pathCredits c.sourceIndex.toNat run.balancePath
  | (_, some d) => d.amount + ((actualBalanceAt w d.index - d.amount) +
      pathCredits d.index run.balancePath)

/-- A longer run bounds each entry by at least as much. -/
private theorem entryBound_snoc {m m' : ForkedBeaconState preset} (run : Run config checks w m)
    (step : Step config checks m m') (tag : PendingConsolidation × Option DepartureCharge) :
    entryBound run tag ≤ entryBound (run.snoc step) tag := by
  have credits (i : Nat) := Run.pathCredits_append run (Run.nil.snoc step) i
  rcases tag with ⟨c, _ | d⟩
  · have := credits c.sourceIndex.toNat
    simp only [entryBound]
    change _ ≤ _ + pathCredits _ (run.append (Run.nil.snoc step)).balancePath
    omega
  · have := credits d.index
    simp only [entryBound]
    change _ ≤ _ + (_ + pathCredits _ (run.append (Run.nil.snoc step)).balancePath)
    omega

/-- The tagged queue of a run from `w`: the entries pending at `w`, then those the run queued. -/
private def tagged (w : ForkedBeaconState preset)
    (added : List (PendingConsolidation × DepartureCharge)) :
    List (PendingConsolidation × Option DepartureCharge) :=
  (pendingQueue w).map (fun c => (c, none)) ++ added.map fun p => (p.1, some p.2)

/-- The facts that a run from `w` keeps about its queue and its consolidation credits.

The run has read the first `k` entries of the tagged queue, and the rest is its queue.

The charges of the queued entries are charges of the run, each at most once.

The consolidation credits are at most the bounds of the entries read. -/
private def Ledger {m : ForkedBeaconState preset} (run : Run config checks w m)
    (events : List (BalanceEvent preset)) : Prop :=
  ∃ (added : List (PendingConsolidation × DepartureCharge)) (k : Nat),
    k ≤ (tagged w added).length ∧
    ((tagged w added).drop k).map (·.1) = pendingQueue m ∧
    (added.map (·.2)).Subperm run.departureCharges ∧
    (∀ p ∈ added, p.2.index = p.1.sourceIndex.toNat) ∧
    consolidationCredits events ≤ (((tagged w added).take k).map (entryBound run)).sum

/-- The empty run has read nothing. -/
private theorem Ledger.nil : Ledger (Run.nil : Run config checks w w) [] := by
  refine ⟨[], 0, Nat.zero_le _, ?_, List.Subperm.refl _ |>.trans (by simp), by simp,
    by simp [consolidationCredits]⟩
  simp [tagged, List.map_map, Function.comp_def]

/-- The source of each entry of the queue is in the registry. -/
private theorem Ledger.present {m : ForkedBeaconState preset} {run : Run config checks w m}
    {events : List (BalanceEvent preset)} (ledger : Ledger run events)
    (sources : PendingSources w.state) :
    ∀ c ∈ pendingQueue m, c.sourceIndex.toNat < m.state.validators.data.size := by
  obtain ⟨added, k, -, queue, sub, index, -⟩ := ledger
  intro c member
  rw [← queue] at member
  obtain ⟨tag, inside, rfl⟩ := List.mem_map.mp member
  have size := run.registryLifecycle.size_le
  rcases List.mem_append.mp (List.mem_of_mem_drop inside) with initial | queued
  · obtain ⟨c, pending, rfl⟩ := List.mem_map.mp initial
    unfold pendingQueue fundingSources at pending
    split at pending
    · exact Nat.lt_of_lt_of_le (sources ‹_› c pending) size
    · simp at pending
  · obtain ⟨p, inAdded, rfl⟩ := List.mem_map.mp queued
    have charge := sub.subset (List.mem_map_of_mem inAdded)
    obtain ⟨a, b, -, -, post, -, -, z, -, found, -⟩ := run.departure_charge_site _ charge
    rw [← index p inAdded]
    exact Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1
      post.registryLifecycle.size_le

/-- The effective balance of the source of an entry at the end of a run is within its bound. -/
private theorem effective_le_entryBound {m : ForkedBeaconState preset}
    (run : Run config checks w m) {added : List (PendingConsolidation × DepartureCharge)}
    (sub : (added.map (·.2)).Subperm run.departureCharges)
    (index : ∀ p ∈ added, p.2.index = p.1.sourceIndex.toNat) (sources : PendingSources w.state) :
    ∀ tag ∈ tagged w added, effectiveAt m tag.1.sourceIndex.toNat ≤ entryBound run tag := by
  intro tag member
  rcases List.mem_append.mp member with initial | queued
  · -- An entry pending at `w` gains at most its excess at `w` and its increases.
    obtain ⟨c, pending, rfl⟩ := List.mem_map.mp initial
    have present : c.sourceIndex.toNat < w.state.validators.data.size := by
      unfold pendingQueue fundingSources at pending
      split at pending
      · exact sources ‹_› c pending
      · simp at pending
    have gain := effective_gain_from_balance run _ present
    simp only [entryBound]
    rcases Nat.le_total (effectiveAt w c.sourceIndex.toNat)
      (actualBalanceAt w c.sourceIndex.toNat) with le | le
    · rw [Nat.max_eq_right le]; omega
    · rw [Nat.max_eq_left le]; omega
  · -- An entry that the run queued rises from its charge.
    obtain ⟨p, inAdded, rfl⟩ := List.mem_map.mp queued
    have rise := departureRise_charge_le run p.2 (sub.subset (List.mem_map_of_mem inAdded))
    simp only [entryBound]
    rw [← index p inAdded]
    omega

/-- A block keeps the ledger: it queues entries with their charges and adds no credit. -/
private theorem Ledger.block {fork : Fork} {s t : BeaconState preset fork}
    -- A block, signed, comes with an engine to check its payload.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- No fork upgrade is due at the slot of `s`.
    {due : upgradeDue config ⟨fork, s⟩ = false}
    -- The block applies to `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- A run leads from `w` to `s`, and two lists of balance events are given.
    {run : Run config checks w ⟨fork, s⟩} {events events' : List (BalanceEvent preset)}
    -- The run keeps the ledger with the events `events`.
    (ledger : Ledger run events)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The events `events'` have the same consolidation credits as `events`.
    (credits : consolidationCredits events' = consolidationCredits events) :
    -- The run with the block keeps the ledger with the events `events'`.
    Ledger (run.snoc (.block engine signed due ok)) events' := by
  obtain ⟨added, k, kle, queue, sub, index, bound⟩ := ledger
  obtain ⟨fresh, after, distinct, charged⟩ := block_queue (due := due) (ok := ok) delay
  have shape : tagged w (added ++ fresh) =
      tagged w added ++ fresh.map fun p => (p.1, some p.2) := by
    simp [tagged, List.append_assoc]
  refine ⟨added ++ fresh, k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape, List.length_append]
    omega
  · rw [shape, List.drop_append_of_le_length kle, List.map_append, queue, after]
    simp [List.map_map, Function.comp_def]
  · rw [List.map_append]
    exact sub.append (List.subperm_of_subset distinct fun d member => by
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
      exact (charged p inside).1)
  · intro p member
    rcases List.mem_append.mp member with old | new
    · exact index p old
    · exact (charged p new).2
  · rw [shape, List.take_append_of_le_length kle, credits]
    exact bound.trans (List.sum_le_sum fun tag _ => entryBound_snoc run _ tag)

/-- A slot keeps the ledger: it reads the entries its pass drops, within their bounds. -/
private theorem Ledger.slot {m m' : ForkedBeaconState preset}
    -- The slot advances `m` to `m'`, and a run leads from `w` to `m`.
    {ok : advanceSlotAcross config checks m = .ok m'} {run : Run config checks w m}
    -- The run keeps the ledger with the events `events`.
    {events events' : List (BalanceEvent preset)} (ledger : Ledger run events)
    -- Each consolidation pending at `w` names a source inside its registry.
    (sources : PendingSources w.state)
    -- Either the events `events'` have the same consolidation credits as `events`.
    (credits : consolidationCredits events' = consolidationCredits events ∨
      -- Or they are `events` followed by the balance events of the slot.
      ∃ recorded, (Step.slot ok).balanceEvents = .ok recorded ∧
        events' = events ++ recorded) :
    -- The run with the slot keeps the ledger with the events `events'`.
    Ledger (run.snoc (.slot ok)) events' := by
  have present := ledger.present sources
  obtain ⟨added, k, kle, queue, sub, index, bound⟩ := ledger
  obtain ⟨n, dropped, read⟩ := slot_queue ok present
  -- The pass reads at most the entries that remain.
  have queueLength : (pendingQueue m).length = ((tagged w added).drop k).length := by
    rw [← queue, List.length_map]
  have remaining : ((tagged w added).drop k).length = (tagged w added).length - k :=
    List.length_drop
  have takeEq : (pendingQueue m).take n =
      (pendingQueue m).take (min n ((tagged w added).drop k).length) := by
    by_cases short : n ≤ ((tagged w added).drop k).length
    · rw [Nat.min_eq_left short]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
  have dropEq : (pendingQueue m).drop n =
      (pendingQueue m).drop (min n ((tagged w added).drop k).length) := by
    by_cases short : n ≤ ((tagged w added).drop k).length
    · rw [Nat.min_eq_left short]
    · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega),
        List.drop_eq_nil_of_le (by omega)]
  have effective := effective_le_entryBound run sub index sources
  have readLe := Nat.min_le_right n ((tagged w added).drop k).length
  refine ⟨added, k + min n ((tagged w added).drop k).length, by omega, ?_, ?_, index, ?_⟩
  · rw [dropped, dropEq, ← queue, ← List.drop_drop, List.map_drop]
  · exact sub.trans (List.sublist_append_left _ _).subperm
  · -- The entries read before keep their bounds, and the pass adds those it reads now.
    have before : (((tagged w added).take k).map (entryBound run)).sum ≤
        (((tagged w added).take k).map (entryBound (run.snoc (.slot ok)))).sum :=
      List.sum_le_sum fun tag _ => entryBound_snoc run _ tag
    have now : (((((tagged w added).drop k).take
        (min n ((tagged w added).drop k).length)).map (entryBound run))).sum ≤
        (((((tagged w added).drop k).take
          (min n ((tagged w added).drop k).length)).map
            (entryBound (run.snoc (.slot ok))))).sum :=
      List.sum_le_sum fun tag _ => entryBound_snoc run _ tag
    rw [List.take_add, List.map_append, List.sum_append]
    rcases credits with same | ⟨recorded, recordedOk, rfl⟩
    · rw [same]
      exact Nat.le_add_right_of_le (bound.trans before)
    · have passed := read recorded recordedOk
      rw [takeEq, ← queue, ← List.map_take, List.map_map] at passed
      have entries : ((((tagged w added).drop k).take
          (min n ((tagged w added).drop k).length)).map
            ((fun c => effectiveAt m c.sourceIndex.toNat) ∘ (·.1))).sum ≤
          ((((tagged w added).drop k).take
            (min n ((tagged w added).drop k).length)).map (entryBound run)).sum :=
        List.sum_le_sum fun tag member =>
          effective tag (List.mem_of_mem_drop (List.mem_of_mem_take member))
      rw [consolidationCredits_append]
      exact Nat.add_le_add (bound.trans before) ((passed.trans entries).trans now)

/-- Every run from `w` keeps the ledger of its recorded events. -/
private theorem Ledger.run {y : ForkedBeaconState preset} (tail : Run config checks w y)
    (high : Nat) {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (sources : PendingSources w.state) : Ledger tail events := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    exact Ledger.nil
  | @snoc m m' pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have ledger := ih priorOk
    -- A step past the horizon records nothing; another appends its events.
    have recorded : events = prior ∨ ∃ added, step.balanceEvents = .ok added ∧
        events = prior ++ added := by
      split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        exact .inr ⟨added, addedOk, rfl⟩
      · cases rest
        exact .inl rfl
    cases step with
    | block engine signed due ok =>
      refine ledger.block delay ?_
      rcases recorded with rfl | ⟨added, addedOk, rfl⟩
      · rfl
      · -- A block records no consolidation.
        rw [consolidationCredits_append]
        rw [consolidationCredits_eq_zero (Step.block_balanceEvents_no_consolidations addedOk),
          Nat.add_zero]
    | slot ok =>
      refine ledger.slot sources ?_
      rcases recorded with rfl | found
      · exact .inl rfl
      · exact .inr found

end Run

/-- The consolidation credits of a run are at most its departure charges and their rises. -/
theorem _root_.EthLib.Consensus.Run.consolidationCredits_le_charges
    -- A run leads from `w` to `y`, and `high` is an epoch.
    {w y : ForkedBeaconState preset} (tail : Run config checks w y) (high : Nat)
    -- The credits are those of the steps that start by epoch `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each consolidation pending at `w` names a source inside its registry.
    (sources : PendingSources w.state) :
    -- The consolidation credits of the events are at most the sum of two parts.
    consolidationCredits events ≤
      -- An entry pending at `w` adds the larger of its source's effective and actual balance there.
      ((pendingQueue w).map fun c =>
        max (effectiveAt w c.sourceIndex.toNat) (actualBalanceAt w c.sourceIndex.toNat) +
          -- It also adds the source's increases along the run.
          pathCredits c.sourceIndex.toNat tail.balancePath).sum +
      -- Each charge adds its amount and the source's balance above it at `w`.
      (tail.departureCharges.map fun c =>
        c.amount + ((actualBalanceAt w c.index - c.amount) +
          -- It also adds the source's increases along the run.
          pathCredits c.index tail.balancePath)).sum := by
  obtain ⟨added, k, -, -, sub, -, bound⟩ := Ledger.run tail high replayed delay sources
  -- The entries read are among all entries, and the queued ones among the charges.
  have read : (((tagged w added).take k).map (entryBound tail)).sum ≤
      (((tagged w added)).map (entryBound tail)).sum :=
    ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
  obtain ⟨l, perm, inside⟩ := sub
  have charged : ((added.map (·.2)).map fun c => c.amount + ((actualBalanceAt w c.index -
      c.amount) + pathCredits c.index tail.balancePath)).sum ≤
      (tail.departureCharges.map fun c => c.amount + ((actualBalanceAt w c.index - c.amount) +
        pathCredits c.index tail.balancePath)).sum := by
    rw [← (perm.map _).sum_eq]
    exact (inside.map _).sum_le_sum fun _ _ => Nat.zero_le _
  simp only [tagged, List.map_append, List.sum_append, List.map_map] at read
  refine (bound.trans read).trans (Nat.add_le_add (Nat.le_of_eq ?_) (le_of_eq_of_le ?_ charged))
  · rfl
  · simp only [List.map_map]
    rfl

end EthLib.Consensus.DirectSafety
