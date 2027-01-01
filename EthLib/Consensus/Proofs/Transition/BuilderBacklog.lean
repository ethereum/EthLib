module

public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Mathlib.Data.List.Forall2

/-!
# The queue ahead of a proposer payment

Bounds on how many builder withdrawals precede a newly released proposer payment.

[EIP-7732] releases a payment when its payload is included on chain, or at an epoch boundary.

An unused place in a block cannot pay a later arrival.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#builder-payments
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {checks : SignatureChecks} {preset : Preset}
  {x y z : ForkedBeaconState preset}

/-- The queue length after a run, from a starting length or a bound on it.

The run stays within one fork, Gloas or later. -/
def Run.builderBacklog (initial : Nat) {first last : ForkedBeaconState preset} :
    Run config checks first last → Nat
  | .nil => initial
  | .snoc pre step =>
    -- Append first, then use up to `MAX_WITHDRAWALS_PER_PAYLOAD - 1` places on a full parent.
    pre.builderBacklog initial + step.queuedBuilderWithdrawals.length -
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat

/-- A larger starting bound gives a larger backlog. -/
theorem Run.builderBacklog_mono (run : Run config checks x y) {small large : Nat}
    (le : small ≤ large) : run.builderBacklog small ≤ run.builderBacklog large := by
  induction run with
  | nil => exact le
  | snoc pre step ih =>
    simp only [Run.builderBacklog]
    omega

/-- Each block on a full parent removes at most its number of places from the backlog. -/
private theorem Run.builderBacklog_append_le (pre : Run config checks x y)
    (tail : Run config checks y z) (initial : Nat) :
    pre.builderBacklog initial + (tail.stepList Step.queuedBuilderWithdrawals).length ≤
      (pre.append tail).builderBacklog initial +
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * tail.fullParentCount := by
  induction tail with
  | nil => simp [Run.append, Run.stepList, Run.fullParentCount]
  | snoc tail step ih =>
    simp only [Run.append, Run.stepList, List.length_append, Run.fullParentCount,
      Run.builderBacklog, Nat.mul_add]
    omega

/-- A bound holds exactly when it covers the excess of arrivals over places in every suffix.

Over the whole run, it also covers the initial bound.

Each block on a full parent has `MAX_WITHDRAWALS_PER_PAYLOAD - 1` places. -/
theorem Run.builderBacklog_le_iff
    -- A run and bounds at its two ends.
    (run : Run config checks x y) (initial bound : Nat) :
    -- The final bound covers the backlog.
    run.builderBacklog initial ≤ bound ↔
      -- Over the whole run, include the initial bound.
      initial + (run.stepList Step.queuedBuilderWithdrawals).length ≤
        bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount ∧
      -- In each suffix, count only its own arrivals and places.
      ∀ {mid} (pre : Run config checks x mid) (tail : Run config checks mid y),
        run = pre.append tail →
          (tail.stepList Step.queuedBuilderWithdrawals).length ≤
            bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * tail.fullParentCount := by
  constructor
  · intro fits
    have whole := Run.builderBacklog_append_le .nil run initial
    rw [Run.nil_append, Run.builderBacklog] at whole
    refine ⟨by omega, ?_⟩
    rintro mid pre tail rfl
    have := pre.builderBacklog_append_le tail initial
    omega
  induction run generalizing bound with
  | nil =>
    simp only [Run.builderBacklog, Run.stepList, List.length_nil, Run.fullParentCount]
    omega
  | snoc pre step ih =>
    rintro ⟨whole, suffixes⟩
    -- The last step must fit even if it starts with an empty queue.
    have last := suffixes pre (.snoc .nil step) rfl
    simp only [Run.stepList, List.length_append, List.length_nil, Run.fullParentCount,
      Nat.mul_add] at last whole
    -- Pass the places of the last step back to the prefix, less the last arrivals.
    have earlier := ih (bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) *
      step.onFullParent.toNat - step.queuedBuilderWithdrawals.length)
    rw [Run.builderBacklog]
    suffices pre.builderBacklog initial ≤
        bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * step.onFullParent.toNat -
          step.queuedBuilderWithdrawals.length by omega
    refine earlier ⟨by omega, ?_⟩
    intro mid start tail split
    have := suffixes start (tail.snoc step) (by rw [split, Run.append])
    simp only [Run.stepList, List.length_append, Run.fullParentCount, Nat.mul_add] at this
    omega

variable {fork : Fork} {gloas : .glamsterdam ≤ fork}
  {first before after last : BeaconState preset fork}

/-- From the opening queue length, the backlog is the final queue length within one fork.

The fork is Gloas or later. -/
theorem Run.builderPendingWithdrawals_size_eq_builderBacklog
    (run : Run config checks { fork, state := first } { fork, state := last }) :
    (last.builderPendingWithdrawals gloas).data.size =
      run.builderBacklog (first.builderPendingWithdrawals gloas).data.size := by
  generalize same : ({ fork, state := last } : ForkedBeaconState preset) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    rfl
  | @snoc middle _ pre step ih =>
    subst same
    -- Forks never decrease, so the step stays in the same fork.
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    have earlier := ih rfl
    have queue := congrArg List.length (step.builderPendingWithdrawals_eq_drop (gloas := gloas))
    simp only [List.length_drop, List.length_append, Array.length_toList] at queue
    rw [Run.builderBacklog]
    omega

/-- A run adds at most one payment per full parent and `SLOTS_PER_EPOCH` per epoch boundary. -/
private theorem Run.queuedBuilderWithdrawals_length_le
    (run : Run config checks { fork, state := first } { fork, state := last })
    (gloas : .glamsterdam ≤ fork) :
    (run.stepList Step.queuedBuilderWithdrawals).length ≤ run.fullParentCount +
      preset.SLOTS_PER_EPOCH.toNat *
        ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) := by
  generalize same : ({ fork, state := last } : ForkedBeaconState preset) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    simp [Run.stepList]
  | @snoc middle _ pre step ih =>
    subst same
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    have earlier := ih rfl
    have added := step.queuedBuilderWithdrawals_length_le gloas
    -- Epoch differences add because the epoch never decreases.
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have finish := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    dsimp only at start finish
    have epochs : (getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat =
        ((getCurrentEpoch before).toNat - (getCurrentEpoch first).toNat) +
          ((getCurrentEpoch last).toNat - (getCurrentEpoch before).toNat) := by
      omega
    rw [Run.stepList, List.length_append, Run.fullParentCount, epochs, Nat.mul_add]
    omega

/-- Counts of epoch boundaries and full parents suffice without the actual batch sizes. -/
theorem Run.builderBacklog_le_of_epochs
    -- A run stays within one fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {initial bound : Nat}
    -- Count every epoch boundary as a full batch and every full parent as one payment.
    (whole : initial + preset.SLOTS_PER_EPOCH.toNat *
        ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) + run.fullParentCount ≤
      bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount)
    -- Each suffix fits on its own, since earlier spare places cannot cover its arrivals.
    (suffixes : ∀ {mid : BeaconState preset fork}
      (pre : Run config checks { fork, state := first } { fork, state := mid })
      (tail : Run config checks { fork, state := mid } { fork, state := last }),
      run = pre.append tail →
        preset.SLOTS_PER_EPOCH.toNat *
            ((getCurrentEpoch last).toNat - (getCurrentEpoch mid).toNat) + tail.fullParentCount ≤
          bound + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * tail.fullParentCount) :
    -- The bound covers the backlog even if every batch has the maximum size.
    run.builderBacklog initial ≤ bound := by
  apply (run.builderBacklog_le_iff initial bound).mpr
  constructor
  · have := run.queuedBuilderWithdrawals_length_le gloas
    omega
  rintro ⟨f, mid⟩ pre tail split
  obtain rfl : f = fork := Fork.ctorIdx_injective (Nat.le_antisymm
    (fork_le_of_chainSteps tail.chainSteps) (fork_le_of_chainSteps pre.chainSteps))
  have := tail.queuedBuilderWithdrawals_length_le gloas
  have fits := suffixes pre tail split
  omega

/-- Locate the charge of a released payment, possibly in the block that releases it.

Each block on a full parent has `MAX_WITHDRAWALS_PER_PAYLOAD - 1` places. -/
theorem Run.chargedWithdrawal_of_release
    -- One step within one fork from Gloas on releases payments.
    (release : Step config checks { fork, state := before } { fork, state := after })
    -- The rest of the run stays in the same fork.
    (later : Run config checks { fork, state := after } { fork, state := last })
    -- The payment and its zero-based position in the batch.
    {j : Nat} {pending : BuilderPendingWithdrawal}
    -- This step appends that entry.
    (entry : release.queuedBuilderWithdrawals[j]? = some pending)
    -- The entries already queued and the earlier entries of the batch precede the payment.
    (enough : (before.builderPendingWithdrawals gloas).data.size + j <
      -- Enough blocks build on full parents, counting the release step itself if it does.
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) *
        (release.onFullParent.toNat + later.fullParentCount)) :
    -- The zero-based position of the payment before the release step charges any withdrawal.
    let i := (before.builderPendingWithdrawals gloas).data.size + j
    -- Split the run starting at the release step at the block that charges the payment.
    ∃ (a b : BeaconState preset fork)
      (pre : Run config checks { fork, state := before } { fork, state := a })
      (block : Step config checks { fork, state := a } { fork, state := b })
      (post : Run config checks { fork, state := b } { fork, state := last }),
      (Run.nil.snoc release).append later = (pre.snoc block).append post ∧
      -- The quotient counts the earlier blocks on a full parent.
      pre.fullParentCount = i / (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) ∧
      -- The charging block itself builds on a full parent.
      block.onFullParent = true ∧
      -- The remainder fixes the offset, even if another withdrawal has the same values.
      ∃ w, block.chargedWithdrawals[i % (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)]? =
          some w ∧
        -- The withdrawal names the builder, recipient and amount of the entry.
        PaysBuilderPendingWithdrawal w pending ∧
        -- The start index, plus the charges of earlier steps (sweeps included), plus the offset.
        w.index.toNat = nextWithdrawalIndexOrZero { fork, state := before } +
          (pre.stepList Step.chargedWithdrawals).length +
            i % (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) := by
  intro i
  set capacity := preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1
  -- Find the charging block before reading the index of the charge.
  suffices located : ∃ (a b : BeaconState preset fork)
      (pre : Run config checks { fork, state := before } { fork, state := a })
      (block : Step config checks { fork, state := a } { fork, state := b })
      (post : Run config checks { fork, state := b } { fork, state := last }),
      (Run.nil.snoc release).append later = (pre.snoc block).append post ∧
      pre.fullParentCount = i / capacity ∧ block.onFullParent = true ∧
      ∃ w, block.chargedWithdrawals[i % capacity]? = some w ∧
        PaysBuilderPendingWithdrawal w pending by
    obtain ⟨a, b, pre, block, post, split, count, full, w, offset, pays⟩ := located
    refine ⟨a, b, pre, block, post, split, count, full, w, offset, pays, ?_⟩
    -- The charges of the whole run count up by one from the index before the release.
    have indices := congrArg
      (fun l => l[(pre.stepList Step.chargedWithdrawals).length + i % capacity]?)
      (Run.chargedWithdrawals_index ((Run.nil.snoc release).append later))
    have inside := (List.getElem?_eq_some_iff.mp offset).1
    simp only [split, Run.stepList_append, Run.stepList, List.getElem?_map, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left inside, offset, List.length_append] at indices
    rw [List.getElem?_range' (by omega), Option.map_some, Nat.one_mul, ← Nat.add_assoc] at indices
    exact Option.some.inj indices
  have reached : i < capacity * (release.onFullParent.toNat + later.fullParentCount) := enough
  -- Read the entry before the release step drops any withdrawals.
  have queued : ((before.builderPendingWithdrawals gloas).data.toList ++
      release.queuedBuilderWithdrawals)[i]? = some pending := by
    rw [List.getElem?_append_right (by simp [i]), Array.length_toList]
    simpa [i] using entry
  by_cases immediate : i < capacity * release.onFullParent.toNat
  · have full : release.onFullParent = true := by
      cases h : release.onFullParent
      · simp [h] at immediate
      · rfl
    have fits : i < capacity := by simpa [full] using immediate
    refine ⟨_, _, .nil, release, later, rfl, (Nat.div_eq_of_lt fits).symm, full, ?_⟩
    -- The two prefixes pair each dropped entry with the charge at the same offset.
    have pays := release.chargedWithdrawals_of_drop (gloas := gloas)
    rw [← List.getElem?_take_of_lt immediate] at queued
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp queued
    have paid := pays.get (pays.length_eq.symm ▸ inside) inside
    rw [Nat.mod_eq_of_lt fits, ← value]
    simp only [List.get_eq_getElem, List.getElem_take] at paid ⊢
    exact ⟨_, List.getElem?_eq_getElem _, paid⟩
  -- The entry survives at its original position less the places used by the release step.
  let k := i - capacity * release.onFullParent.toNat
  have remains : (after.builderPendingWithdrawals gloas).data.toList[k]? = some pending := by
    rw [release.builderPendingWithdrawals_eq_drop, List.getElem?_drop]
    change _[capacity * release.onFullParent.toNat + k]? = _
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt immediate)]
  have places : k < capacity * later.fullParentCount := by
    rw [Nat.mul_add] at reached
    unfold k
    omega
  obtain ⟨a, b, pre, block, post, split, count, full, w, offset, pays, -⟩ :=
    later.chargedWithdrawal_of_queue_position remains places
  -- If the release step builds on a full parent, it takes one batch of places first.
  have shift : release.onFullParent.toNat + k / capacity = i / capacity ∧
      k % capacity = i % capacity := by
    cases h : release.onFullParent
    · simp [k, h]
    · have positive : 0 < capacity := Nat.pos_of_mul_pos_right
        (Nat.lt_of_le_of_lt (Nat.zero_le k) places)
      have past : capacity ≤ i := by simpa [h] using immediate
      simp only [k, h, Bool.toNat_true, Nat.mul_one]
      exact ⟨by rw [Nat.div_eq_sub_div positive past, Nat.add_comm],
        (Nat.mod_eq_sub_mod past).symm⟩
  refine ⟨a, b, (Run.nil.snoc release).append pre, block, post, ?_, ?_, full, w, ?_, pays⟩
  · rw [split, Run.append_assoc, Run.append]
  · rw [Run.fullParentCount_append, Run.fullParentCount, Run.fullParentCount, Nat.zero_add,
      count, shift.1]
  · rwa [← shift.2]

end EthLib.Consensus
