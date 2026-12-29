module

public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Mathlib.Data.List.Forall2

/-!
# The queue ahead of a proposer payment on mainnet

[EIP-7732] releases payments at an epoch boundary or before a block charges withdrawals.

An unused place in a block cannot pay a later arrival.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {checks : SignatureChecks}
  {x y z : ForkedBeaconState Preset.mainnet}

/-- The queue bound after a run from an initial bound, for a fixed fork from Gloas on. -/
def Run.builderBacklog (initial : Nat) {first last : ForkedBeaconState Preset.mainnet} :
    Run config checks first last → Nat
  | .nil => initial
  | .snoc pre step =>
    -- The Capella mainnet preset sets 16 places per payload (§Presets, Execution).
    --
    -- Append first, then use up to 15 places on a full parent.
    pre.builderBacklog initial + step.queuedBuilderWithdrawals.length -
      15 * step.onFullParent.toNat

/-- Each block on a full parent removes at most 15 entries from the backlog. -/
private theorem Run.builderBacklog_append_le (pre : Run config checks x y)
    (tail : Run config checks y z) (initial : Nat) :
    pre.builderBacklog initial + (tail.stepList Step.queuedBuilderWithdrawals).length ≤
      (pre.append tail).builderBacklog initial + 15 * tail.fullParentCount := by
  induction tail with
  | nil => simp [Run.append, Run.stepList, Run.fullParentCount]
  | snoc tail step ih =>
    simp only [Run.append, Run.stepList, List.length_append, Run.fullParentCount,
      Run.builderBacklog]
    omega

/-- A bound holds exactly when it covers the excess of arrivals over places in every suffix. -/
theorem Run.builderBacklog_le_iff
    -- A run and bounds at its two ends.
    (run : Run config checks x y) (initial bound : Nat) :
    -- The final bound covers the backlog.
    run.builderBacklog initial ≤ bound ↔
      -- Over the whole run, include the initial bound.
      initial + (run.stepList Step.queuedBuilderWithdrawals).length ≤
        bound + 15 * run.fullParentCount ∧
      -- In each suffix, count only its own arrivals and places.
      ∀ {mid} (pre : Run config checks x mid) (tail : Run config checks mid y),
        run = pre.append tail →
          (tail.stepList Step.queuedBuilderWithdrawals).length ≤
            bound + 15 * tail.fullParentCount := by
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
    simp only [Run.stepList, List.length_append, List.length_nil, Run.fullParentCount] at last whole
    -- Pass the places of the last step back to the prefix, less the last arrivals.
    have earlier := ih (bound + 15 * step.onFullParent.toNat - step.queuedBuilderWithdrawals.length)
    rw [Run.builderBacklog]
    suffices pre.builderBacklog initial ≤
        bound + 15 * step.onFullParent.toNat - step.queuedBuilderWithdrawals.length by omega
    refine earlier ⟨by omega, ?_⟩
    intro mid start tail split
    have := suffixes start (tail.snoc step) (by rw [split, Run.append])
    simp only [Run.stepList, List.length_append, Run.fullParentCount] at this
    omega

variable {fork : Fork} {gloas : .glamsterdam ≤ fork}
  {first before after last : BeaconState Preset.mainnet fork}

/-- A bound on the opening queue gives a bound on the final queue within one fork. -/
theorem Run.builderPendingWithdrawals_size_le
    (run : Run config checks { fork, state := first } { fork, state := last })
    {initial : Nat} (start : (first.builderPendingWithdrawals gloas).data.size ≤ initial) :
    (last.builderPendingWithdrawals gloas).data.size ≤ run.builderBacklog initial := by
  generalize same : ({ fork, state := last } : ForkedBeaconState Preset.mainnet) = target at run
  induction run generalizing last with
  | nil =>
    cases same
    exact start
  | @snoc middle _ pre step ih =>
    subst same
    -- Forks never decrease, so the step stays in the same fork.
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    have earlier := ih rfl
    have queue := congrArg List.length (step.builderPendingWithdrawals_eq_drop (gloas := gloas))
    simp only [List.length_drop, List.length_append, Array.length_toList] at queue
    change _ = _ - 15 * step.onFullParent.toNat at queue
    rw [Run.builderBacklog]
    omega

/-- A run adds at most one payment per full parent and 32 per epoch boundary. -/
private theorem Run.queuedBuilderWithdrawals_length_le
    (run : Run config checks { fork, state := first } { fork, state := last })
    (since : .glamsterdam ≤ fork) :
    (run.stepList Step.queuedBuilderWithdrawals).length ≤ run.fullParentCount +
      32 * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) := by
  generalize same : ({ fork, state := last } : ForkedBeaconState Preset.mainnet) = target at run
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
    have added := step.queuedBuilderWithdrawals_length_le since
    -- The Phase 0 mainnet preset sets 32 slots per epoch (§Presets, Time parameters).
    change _ ≤ _ + 32 * _ at added
    -- Epoch differences add because the epoch never decreases.
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have finish := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    dsimp only at start finish
    rw [Run.stepList, List.length_append, Run.fullParentCount]
    omega

/-- Counts of epoch boundaries and full parents suffice without the actual batch sizes. -/
theorem Run.builderBacklog_le_of_epochs
    -- A mainnet run stays within one fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The fork is Gloas or later.
    (since : .glamsterdam ≤ fork) {initial bound : Nat}
    -- Reserve one of the 15 places for the parent payment in each block on a full parent.
    (whole : initial + 32 * ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) ≤
      bound + 14 * run.fullParentCount)
    -- Earlier spare places cannot cover arrivals in a suffix.
    (suffixes : ∀ {mid : BeaconState Preset.mainnet fork}
      (pre : Run config checks { fork, state := first } { fork, state := mid })
      (tail : Run config checks { fork, state := mid } { fork, state := last }),
      run = pre.append tail →
        32 * ((getCurrentEpoch last).toNat - (getCurrentEpoch mid).toNat) ≤
          bound + 14 * tail.fullParentCount) :
    -- The bound covers the backlog even if every batch has the maximum size.
    run.builderBacklog initial ≤ bound := by
  apply (run.builderBacklog_le_iff initial bound).mpr
  constructor
  · have := run.queuedBuilderWithdrawals_length_le since
    omega
  rintro ⟨f, mid⟩ pre tail split
  obtain rfl : f = fork := Fork.ctorIdx_injective (Nat.le_antisymm
    (fork_le_of_chainSteps tail.chainSteps) (fork_le_of_chainSteps pre.chainSteps))
  have := tail.queuedBuilderWithdrawals_length_le since
  have fits := suffixes pre tail split
  omega

/-- Appending a run adds its blocks on a full parent to the count. -/
theorem Run.fullParentCount_append {preset : Preset} {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (tail : Run config checks y z) :
    (pre.append tail).fullParentCount = pre.fullParentCount + tail.fullParentCount := by
  induction tail with
  | nil => rfl
  | snoc tail step ih =>
    rw [Run.append, Run.fullParentCount, ih, Run.fullParentCount, Nat.add_assoc]

/-- Bound the position of a released payment and locate its charge, possibly in the same block. -/
theorem Run.chargedWithdrawal_of_release_mainnet
    -- The run up to the release stays in one fork from Gloas on.
    (history : Run config checks { fork, state := first } { fork, state := before })
    -- The initial queue has at most this many entries, zero at the upgrade to Gloas.
    {initial : Nat} (start : (first.builderPendingWithdrawals gloas).data.size ≤ initial)
    -- One step releases payments.
    (release : Step config checks { fork, state := before } { fork, state := after })
    -- The rest of the run stays in the same fork.
    (later : Run config checks { fork, state := after } { fork, state := last })
    -- The payment and its zero-based position in the batch.
    {j : Nat} {pending : BuilderPendingWithdrawal}
    -- This step appends that entry.
    (entry : release.queuedBuilderWithdrawals[j]? = some pending)
    -- Enough blocks build on full parents, counting the release step itself if it does.
    (enough : history.builderBacklog initial + j <
      15 * (release.onFullParent.toNat + later.fullParentCount)) :
    -- The entries already queued and the earlier entries of the batch precede the payment.
    let i := (before.builderPendingWithdrawals gloas).data.size + j
    i ≤ history.builderBacklog initial + j ∧
      -- Split the run starting at the release step at the block that charges the payment.
      ∃ (a b : BeaconState Preset.mainnet fork)
        (pre : Run config checks { fork, state := before } { fork, state := a })
        (block : Step config checks { fork, state := a } { fork, state := b })
        (post : Run config checks { fork, state := b } { fork, state := last }),
        (Run.nil.snoc release).append later = (pre.snoc block).append post ∧
        -- Each earlier block on a full parent takes 15 entries ahead of the payment.
        pre.fullParentCount = i / 15 ∧
        -- The charging block itself builds on a full parent.
        block.onFullParent = true ∧
        -- The remainder fixes the offset, even if another withdrawal has the same values.
        ∃ w, block.chargedWithdrawals[i % 15]? = some w ∧
          PaysBuilderPendingWithdrawal w pending := by
  intro i
  have bound : i ≤ history.builderBacklog initial + j :=
    Nat.add_le_add_right (history.builderPendingWithdrawals_size_le start) _
  refine ⟨bound, ?_⟩
  have reached := Nat.lt_of_le_of_lt bound enough
  -- Read the entry before the release step drops any withdrawals.
  have queued : ((before.builderPendingWithdrawals gloas).data.toList ++
      release.queuedBuilderWithdrawals)[i]? = some pending := by
    rw [List.getElem?_append_right (by simp [i]), Array.length_toList]
    simpa [i] using entry
  by_cases immediate : i < 15 * release.onFullParent.toNat
  · have full : release.onFullParent = true := by
      cases h : release.onFullParent
      · simp [h] at immediate
      · rfl
    have fits : i < 15 := by simpa [full] using immediate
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
  let k := i - 15 * release.onFullParent.toNat
  have remains : (after.builderPendingWithdrawals gloas).data.toList[k]? = some pending := by
    rw [release.builderPendingWithdrawals_eq_drop, List.getElem?_drop]
    change _[15 * release.onFullParent.toNat + k]? = _
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt immediate)]
  have places : k < 15 * later.fullParentCount := by unfold k; omega
  obtain ⟨a, b, pre, block, post, split, count, full, w, offset, pays, -⟩ :=
    later.chargedWithdrawal_of_queue_position remains places
  refine ⟨a, b, (Run.nil.snoc release).append pre, block, post, ?_, ?_, full, w, ?_, pays⟩
  · rw [split, Run.append_assoc, Run.append]
  · rw [Run.fullParentCount_append, Run.fullParentCount, Run.fullParentCount]
    change pre.fullParentCount = k / 15 at count
    unfold k at count
    omega
  · change block.chargedWithdrawals[k % 15]? = _ at offset
    rwa [show i % 15 = k % 15 by unfold k; omega]

end EthLib.Consensus
