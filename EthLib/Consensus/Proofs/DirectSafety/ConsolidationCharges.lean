module

public import EthLib.Consensus.Proofs.DirectSafety.ConsolidationPool
import all EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# Consolidation credits and the charges of their sources

A run credits through its consolidations at most the departure charges of their sources.

Each charge adds the rise of the source's effective balance after it.

Each consolidation already pending at the start adds the effective balance and the balance of its
source there, whichever is larger, and the source's credits along the run.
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
  simp [consolidationCredits]

/-- From the start `s` of an epoch replay, the replay so far at `p`.

The queue has dropped a prefix of `n` entries, and the effective balances of `s` stay.

The consolidation credits so far are at most the effective balances at `s` of the dropped
sources. -/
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
    (other : k ≠ .pendingConsolidations) (credits : consolidationCredits b.2 = consolidationCredits a.2) : ReplayQueue s b := by
  have queue : pendingQueue ⟨fork, b.1⟩ = pendingQueue ⟨fork, a.1⟩ := by
    have same := edge.samePendingQueue other
    unfold SamePendingQueue at same
    simp only [pendingQueue, same]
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

/-- Dropping `k` entries drops as many as the list loses. -/
private theorem drop_eq_drop_length_sub (l : List PendingConsolidation) (k : Nat) :
    l.drop k = l.drop (l.length - (l.drop k).length) := by
  rw [List.length_drop]
  by_cases short : l.length ≤ k
  · rw [List.drop_eq_nil_of_le short, List.drop_eq_nil_of_le (by omega)]
  · congr 1
    omega

/-- The pass of pending consolidations drops the entries it reads.

Its credit limit is at most the effective balances at `s` of their sources. -/
private theorem ReplayQueue.pass {s : BeaconState preset fork} {a : BalanceReplay preset fork}
    {t : BeaconState preset fork} (held : ReplayQueue s a)
    (present : ∀ c ∈ pendingQueue ⟨fork, s⟩, c.sourceIndex.toNat < s.validators.data.size)
    (electra : .pectra ≤ fork) (ok : processPendingConsolidations a.1 electra = .ok t) :
    ReplayQueue s (t, a.2 ++ [⟨.consolidations, ⟨fork, a.1⟩, ⟨fork, t⟩,
      consumedConsolidations a.1 t electra, consumedConsolidations a.1 t electra⟩]) := by
  obtain ⟨n, dropped, effective, size, bound⟩ := held
  have validators := (processPendingConsolidations_kept ok).1
  obtain ⟨-, passed, read, left, -, leftEq, tEq⟩ := processPendingConsolidations_eq ok
  simp only [pendingQueue, electra, ↓reduceDIte] at dropped ⊢
  -- The queue after the pass is the queue before it without the entries that the pass read.
  have queue : (t.pendingConsolidations electra).data.toList =
      ((a.1.pendingConsolidations electra).data.toList).drop read := by
    rw [tEq]
    show left.data.toList = _
    rw [leftEq, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le]
    simp
  have readCount : (a.1.pendingConsolidations electra).data.size -
      (t.pendingConsolidations electra).data.size =
        (a.1.pendingConsolidations electra).data.toList.length -
          ((a.1.pendingConsolidations electra).data.toList.drop read).length := by
    rw [← queue, Array.length_toList, Array.length_toList]
  rw [dropped] at queue readCount
  set all := (s.pendingConsolidations electra).data.toList
  set r := (all.drop n).length - ((all.drop n).drop read).length
  have qs : pendingQueue ⟨fork, s⟩ = all := by simp [pendingQueue, electra, all]
  refine ⟨n + r, ?_, ?_, ?_, ?_⟩
  · simp only [pendingQueue, electra, ↓reduceDIte]
    rw [queue, ← List.drop_drop, ← drop_eq_drop_length_sub]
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
    show (((a.1.pendingConsolidations electra).data.toList.take
      ((a.1.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size)).map _).sum ≤ _
    rw [readCount, dropped, qs]
    refine List.sum_le_sum fun c member => ?_
    have inside := present c (qs ▸ List.mem_of_mem_drop (List.mem_of_mem_take member))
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

Its consolidation credits are at most the effective balances at its start of the dropped
sources, when the queue names only sources of the registry. -/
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

end EthLib.Consensus.DirectSafety
