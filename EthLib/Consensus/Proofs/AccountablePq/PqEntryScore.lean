module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Branch
public import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# The start score along a run, across PQ

Along a run, the finalized epoch never decreases.

So along a run from Electra, the start score of the a priori drift grows by at most the bias per epoch.

This holds across the upgrade to PQ, which keeps the scores and the finalized checkpoint.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along a run from a state that holds the invariant, the finalized epoch does not decrease. -/
theorem _root_.EthLib.Consensus.Run.finalizedEpoch_le {first last : ForkedBeaconState preset}
    (holds : Invariant first.state) (run : Run config checks first last) :
    first.state.finalizedCheckpoint.epoch ≤ last.state.finalizedCheckpoint.epoch := by
  induction run with
  | nil => exact UInt64.le_refl _
  | snoc pre step ih =>
    cases step with
    | slot computed =>
      exact UInt64.le_trans ih (advanceSlotAcross_invariant (pre.invariant holds) computed).2
    | block engine signed due applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      rw [(frame_processBlock blockRun.processedOk).finalized]
      exact ih

/-- A fold of `max` from zero is at most a bound of every element. -/
private theorem foldr_max_le {l : List Nat} {bound : Nat} (each : ∀ n ∈ l, n ≤ bound) :
    l.foldr max 0 ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons head rest ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨each head (List.mem_cons_self ..),
      ih fun n member => each n (List.mem_cons_of_mem _ member)⟩

/-- Along a run from Electra, the start score grows by at most the score bias per epoch.

The run starts at a state that holds the invariant, and it may cross the upgrade to PQ. -/
theorem startInactivityScore_le_of_run {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (tail : Run config checks x y) (electra : .pectra ≤ x.fork) :
    startInactivityScore config y ≤ startInactivityScore config x +
      config.INACTIVITY_SCORE_BIAS.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  have altairX : .altair ≤ x.fork := Nat.le_trans (by decide) electra
  have altairY : .altair ≤ y.fork := Nat.le_trans altairX (fork_le_of_chainSteps tail.chainSteps)
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have finalized := UInt64.le_iff_toNat_le.mp (tail.finalizedEpoch_le holds)
  -- The lag of finality grows by at most the number of epochs of the run.
  have lag : config.INACTIVITY_SCORE_BIAS.toNat *
      ((getPreviousEpoch y.state).toNat - y.state.finalizedCheckpoint.epoch.toNat) ≤
      config.INACTIVITY_SCORE_BIAS.toNat *
          ((getPreviousEpoch x.state).toNat - x.state.finalizedCheckpoint.epoch.toNat) +
        config.INACTIVITY_SCORE_BIAS.toNat *
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat]
    omega
  -- Each score of `y` is at most the start score of `x` plus a bias per epoch.
  have scores : ((y.state.inactivityScores altairY).data.toList.map (·.toNat)).foldr max 0 ≤
      startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat *
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
    refine foldr_max_le fun n member => ?_
    obtain ⟨score, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp inside
    rw [Array.getElem?_toList] at found
    exact runScores_le tail altairX (.inl electra) altairY found
  have lagX : config.INACTIVITY_SCORE_BIAS.toNat *
      ((getPreviousEpoch x.state).toNat - x.state.finalizedCheckpoint.epoch.toNat) ≤
      startInactivityScore config x := by
    unfold startInactivityScore
    exact Nat.le_max_right _ _
  conv_lhs => unfold startInactivityScore
  simp only [altairY, ↓reduceDIte]
  exact Nat.max_le.mpr ⟨scores, by omega⟩

end EthLib.Consensus.DirectSafety
