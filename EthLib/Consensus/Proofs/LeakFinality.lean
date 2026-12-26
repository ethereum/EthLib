module

public import EthLib.Consensus.Proofs.StakeMovement
public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun
public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# Proofs: finality resumes after an inactivity leak

A long leak leaves the voters two thirds of the stake and a margin, which keeps two thirds later.

Then two epochs whose blocks hold the voters' votes, less a missed set each, finalize the first.

The votes of the last slot of an epoch reach only the next epoch, so its committees are missed.

Other validators can be slashed meanwhile, if the voters' stake also covers that slashed stake.

For the leak, see [Gasper §8.7](https://arxiv.org/pdf/2003.03052v3#page=31).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models DirectSafety DirectSafety.Apriori

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

section Leak

variable
    -- The fork of the leak run is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The inactivity score bias must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The inactivity penalty quotient of the fork must be positive.
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The caps of the preset are whole numbers of increments, in the mainnet and minimal presets.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The preset meets the parameters of the a priori drift, which include room for the mixes.
    (driftParameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order; the activation balance is at most the compounding cap.
    (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {voters : List ValidatorIndex} {absents : List Nat} {keys : Nat → BLSPubkey}
    {removed : Nat}
    -- The run leaks long enough, and the absent validators miss the target while above threshold.
    (run : AbsentLeakRun config checks altair states slotted epochs threshold start absents keys)
    -- Each active validator of the end of the leak run is a voter or an absent validator.
    (covered : ∀ j (inside : j < (states epochs).validators.data.size),
      isActiveValidator (states epochs).validators.data[j] (getCurrentEpoch (states epochs)) =
        true → j.toUInt64 ∈ voters ∨ j ∈ absents)
    -- A run from a genesis state `g` reaches the end of the leak run.
    {g : ForkedBeaconState preset} (shared : Run config checks g ⟨fork, states epochs⟩)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    {first last nextFirst nextLast after : ForkedBeaconState preset}
    -- A run leads from the end of the leak run to `first`.
    (lead : Run config checks ⟨fork, states epochs⟩ first)
    -- The run of the first epoch goes from `first` to `last`.
    (epochRun : Run config checks first last)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- Its last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root)
    -- Some voters may be missed in that epoch, such as those of its last slot.
    {missed : Finset ValidatorIndex}
    -- At the end of the leak run, the missed voters hold at most `removed`.
    (missedLe : stake (fun index => balanceAt (states epochs) index.toNat)
      (voters.toFinset ∩ missed) ≤ removed)
    -- Its blocks include a vote of each other voter for that epoch at `root`.
    (included : ∀ v ∈ voters.toFinset \ missed,
      epochRun.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } v)
    -- The slot step at its last slot starts the next epoch.
    (advanced : advanceSlotAcross config checks last = .ok nextFirst)
    -- The run of the next epoch goes from the state after that step to `nextLast`.
    (nextRun : Run config checks nextFirst nextLast)
    -- It stays in that next epoch.
    (nextSame : getCurrentEpoch nextFirst.state = getCurrentEpoch nextLast.state)
    -- It ends at the last slot of the next epoch.
    (nextLastSlot : (nextLast.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    {nextRoot : Root}
    -- Its last state reads `nextRoot` as the block root of its epoch.
    (nextRootOk : getBlockRoot nextLast.state (getCurrentEpoch nextLast.state) = .ok nextRoot)
    -- Some voters may be missed in the next epoch.
    {nextMissed : Finset ValidatorIndex}
    -- At the end of the leak run, those voters hold at most `removed`.
    (nextMissedLe : stake (fun index => balanceAt (states epochs) index.toNat)
      (voters.toFinset ∩ nextMissed) ≤ removed)
    -- Its blocks include a vote of each other voter for that epoch at `nextRoot`.
    (nextIncluded : ∀ v ∈ voters.toFinset \ nextMissed,
      nextRun.IncludesTargetVote { epoch := getCurrentEpoch nextLast.state, root := nextRoot } v)
    -- The slot step at its last slot ends the next epoch.
    (nextAdvanced : advanceSlotAcross config checks nextLast = .ok after)
    -- Each voter counted in either epoch is unslashed at the end of the next epoch.
    (unslashed : ∀ v ∈ voters.toFinset \ (missed ∩ nextMissed),
      (nextLast.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- Each voter counted in either epoch is active at the end of the leak run.
    (activeBefore : ∀ v ∈ voters.toFinset \ (missed ∩ nextMissed),
      v ∈ getActiveValidatorIndices (states epochs) (getCurrentEpoch (states epochs)))

include altair bands biasPos quotientPos aligned driftParameters caps twoSlots run covered shared
  genesis lead epochRun sameEpoch lastSlot late rootOk missedLe included advanced nextRun nextSame
  nextLastSlot nextRootOk nextMissedLe nextIncluded nextAdvanced unslashed activeBefore

/-- The votes finalize if one allowance bounds the newly slashed stake at both epoch ends. -/
theorem finalized_of_leakRun_included_of_newlySlashedStake
    -- From Gloas, `nextLast` has at most `2^40` validators, so no index has the builder flag.
    (room : .glamsterdam ≤ nextLast.fork → nextLast.state.validators.data.size ≤ 2 ^ 40)
    -- The epoch of `nextLast` is at most `high + 1`.
    {high : ℕ} (window : (getCurrentEpoch nextLast.state).toNat ≤ high + 1)
    -- The guard of the drift, with the Gloas flag of the window, holds at the run's end and `high`.
    (guard : forkGuardAt config ⟨fork, states epochs⟩ high)
    -- At the end of the first epoch, the newly slashed stake since the leak is at most `extra`.
    {extra : ℕ} (firstBound : newlySlashedStake ⟨fork, states epochs⟩ last ≤ extra)
    -- At the end of the next epoch, the same bound holds, still counted from the leak.
    (nextBound : newlySlashedStake ⟨fork, states epochs⟩ nextLast ≤ extra)
    -- At the run's end, the voters' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- It must also cover the stake margin of the window and three times `removed`.
        forkStakeMargin config ⟨fork, states epochs⟩ high + 3 * removed +
        -- The quorum test doubles active stake, so it must also cover twice `extra`.
        2 * extra ≤
      stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    -- Either some visited state of the leak run does not leak.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      -- Or the slot that leaves that state raises the finalized epoch.
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      -- Or the first epoch at `root` is finalized after the slot step that ends the next epoch.
      after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  -- The drift parameters leave room in the buffer of RANDAO mixes.
  have apart := driftParameters.lookahead
  -- The leak run brings each absent validator to the threshold, or it stops.
  refine (absents_effectiveBalance_le_of_leakRun altair apart bands biasPos quotientPos
    caps.compounding aligned run).imp_right fun low => ?_
  -- Then the voters, less a set that holds at most `removed`, keep two thirds and the margin.
  have active :=
    activeStake_le_of_effectiveBalance_le (run.within epochs (Nat.le_refl _)) covered low
  have held : ∀ excluded : Finset ValidatorIndex,
      stake (fun index => balanceAt (states epochs) index.toNat) (voters.toFinset ∩ excluded) ≤
        removed →
      ∀ {slashed : ℕ}, slashed ≤ extra →
      2 * stake (fun index => balanceAt (states epochs) index.toNat)
          (getActiveValidatorIndices (states epochs) (getCurrentEpoch (states epochs))).toFinset +
        forkStakeMargin config ⟨fork, states epochs⟩ high + 2 * slashed ≤
      3 * stake (fun index => balanceAt (states epochs) index.toNat)
        (voters.toFinset \ excluded) := by
    intro excluded few slashed bound
    rw [Nat.add_assoc]
    apply two_mul_stake_add_le_three_mul_stake_sdiff few
    rw [Nat.mul_assoc] at strong
    omega
  -- A voter counted in either epoch lies outside the intersection of the missed sets.
  have outside : voters.toFinset \ missed ⊆ voters.toFinset \ (missed ∩ nextMissed) :=
    Finset.sdiff_subset_sdiff (le_refl _) Finset.inter_subset_left
  have nextOutside : voters.toFinset \ nextMissed ⊆ voters.toFinset \ (missed ∩ nextMissed) :=
    Finset.sdiff_subset_sdiff (le_refl _) Finset.inter_subset_right
  -- The run to the last state of each epoch starts at the end of the leak run.
  have toLast := lead.append epochRun
  have toNext := (Run.nil.snoc (Step.slot advanced)).append nextRun
  have toNextLast := toLast.append toNext
  have altairLast : .altair ≤ last.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps toLast.chainSteps)
  have altairNext : .altair ≤ nextLast.fork :=
    Nat.le_trans altairLast (fork_le_of_chainSteps toNext.chainSteps)
  -- Each voter is active in the epoch that includes its vote.
  have activeLast : ∀ v ∈ voters.toFinset \ missed,
      v ∈ getActiveValidatorIndices last.state (getCurrentEpoch last.state) := fun v member =>
    Run.active_of_included apart epochRun altairLast sameEpoch (included v member)
  have activeNext : ∀ v ∈ voters.toFinset \ nextMissed,
      v ∈ getActiveValidatorIndices nextLast.state (getCurrentEpoch nextLast.state) :=
    fun v member =>
    Run.active_of_included apart nextRun altairNext nextSame (nextIncluded v member)
  -- A slashed flag persists, so a voter unslashed at the second last state is unslashed before.
  have unslashedLast : ∀ v ∈ voters.toFinset \ missed,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false := by
    intro v member
    have inside := lt_size_of_mem_getActiveValidatorIndices (activeLast v member)
    rw [Array.getElem?_eq_getElem inside]
    cases flag : last.state.validators.data[v.toNat].slashed
    · simp [flag]
    · obtain ⟨w, read, marked⟩ :=
        toNext.slashedPersistence _ _ (Array.getElem?_eq_getElem inside) flag
      have clean := unslashed v (outside member)
      rw [read] at clean
      simp [marked] at clean
  -- The first last state is inside the window, and within the room from Gloas.
  have windowLast : (getCurrentEpoch last.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toNext.chainSteps))
      window
  have roomLast : .glamsterdam ≤ last.fork → last.state.validators.data.size ≤ 2 ^ 40 :=
    fun later => (registryGrows_of_chainSteps toNext.chainSteps).trans
      (room (Nat.le_trans later (fork_le_of_chainSteps toNext.chainSteps)))
  -- The margin keeps two thirds for the voters at the last state of each epoch.
  have quorum := quorum_of_stakeMarginWith_add_newlySlashedStake shared toLast genesis
    driftParameters caps aligned twoSlots _ (fork_lt_glamsterdam_of_not_reachesGloas toLast
      windowLast) roomLast windowLast guard activeLast unslashedLast
    (fun v member => activeBefore v (outside member))
    (held missed missedLe firstBound)
  have nextQuorum := quorum_of_stakeMarginWith_add_newlySlashedStake shared toNextLast genesis
    driftParameters caps aligned twoSlots _ (fork_lt_glamsterdam_of_not_reachesGloas toNextLast
      window) room window guard activeNext (fun v member => unslashed v (nextOutside member))
    (fun v member => activeBefore v (nextOutside member))
    (held nextMissed nextMissedLe nextBound)
  exact Run.finalized_of_included apart epochRun altairLast sameEpoch lastSlot late rootOk included
    unslashedLast quorum advanced nextRun nextSame nextLastSlot nextRootOk nextIncluded
    (fun v member => unslashed v (nextOutside member)) nextQuorum nextAdvanced

/-- Unless the leak stops or finality advances, the votes finalize despite slashings on the way. -/
theorem finalized_of_leakRun_included_of_slashingNames
    -- From Gloas, `nextLast` has at most `2^40` validators, so no index has the builder flag.
    (room : .glamsterdam ≤ nextLast.fork → nextLast.state.validators.data.size ≤ 2 ^ 40)
    -- The epoch of `nextLast` is at most `high + 1`.
    {high : ℕ} (window : (getCurrentEpoch nextLast.state).toNat ≤ high + 1)
    -- The guard of the drift, with the Gloas flag of the window, holds at the run's end and `high`.
    (guard : forkGuardAt config ⟨fork, states epochs⟩ high)
    -- At the run's end, the voters' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- It must also cover the stake margin of the window and three times `removed`.
        forkStakeMargin config ⟨fork, states epochs⟩ high + 3 * removed +
        -- The test doubles active stake, so each validator a slashing names costs twice the cap.
        2 * (((lead.proposerNamed ∪ lead.attesterNamed).card +
            (epochRun.proposerNamed ∪ epochRun.attesterNamed).card +
            (nextRun.proposerNamed ∪ nextRun.attesterNamed).card) *
          preset.largestEffectiveBalance) ≤
      stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    -- Either some visited state of the leak run does not leak.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      -- Or the slot that leaves that state raises the finalized epoch.
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      -- Or the first epoch at `root` is finalized after the slot step that ends the next epoch.
      after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  -- The slot step between the two epochs names no validator.
  have slotStep := (Run.nil.snoc (Step.slot advanced)).card_named_le_slashingCount
  simp only [Run.slashingCount, Step.slashingCount, Nat.add_zero, Nat.le_zero,
    Finset.card_eq_zero] at slotStep
  -- The first epoch ends on a prefix of the continuation.
  have firstBound := newlySlashedStake_le_card_named shared (lead.append epochRun) genesis caps
  rw [Run.proposerNamed_union_attesterNamed_append] at firstBound
  have nextBound := newlySlashedStake_le_card_named shared
    ((lead.append epochRun).append ((Run.nil.snoc (Step.slot advanced)).append nextRun))
    genesis caps
  rw [Run.proposerNamed_union_attesterNamed_append, Run.proposerNamed_union_attesterNamed_append,
    Run.proposerNamed_union_attesterNamed_append, slotStep, Finset.empty_union] at nextBound
  -- Each union counts at most the sum of its parts.
  have firstCard := Finset.card_union_le (lead.proposerNamed ∪ lead.attesterNamed)
    (epochRun.proposerNamed ∪ epochRun.attesterNamed)
  have nextCard := Finset.card_union_le
    ((lead.proposerNamed ∪ lead.attesterNamed) ∪
      (epochRun.proposerNamed ∪ epochRun.attesterNamed))
    (nextRun.proposerNamed ∪ nextRun.attesterNamed)
  exact finalized_of_leakRun_included_of_newlySlashedStake altair bands biasPos quotientPos
    aligned driftParameters caps twoSlots run covered shared genesis lead epochRun sameEpoch
    lastSlot late rootOk missedLe included advanced nextRun nextSame nextLastSlot nextRootOk
    nextMissedLe nextIncluded nextAdvanced unslashed activeBefore room window guard
    (firstBound.trans (Nat.mul_le_mul_right _ (by omega)))
    (nextBound.trans (Nat.mul_le_mul_right _ (by omega))) strong

/-- **Finality resumes after a leak**, unless it stops, once two epochs include most votes. -/
theorem finalized_of_leakRun_included
    -- Every validator active at either last state and slashed at the second was slashed before.
    (noSlashing : ∀ i,
      (i ∈ getActiveValidatorIndices last.state (getCurrentEpoch last.state) ∨
        i ∈ getActiveValidatorIndices nextLast.state (getCurrentEpoch nextLast.state)) →
      (nextLast.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        ((states epochs).validators.data[i.toNat]?).map (·.slashed) = some true)
    -- From Gloas, `nextLast` has at most `2^40` validators, so no index has the builder flag.
    (room : .glamsterdam ≤ nextLast.fork → nextLast.state.validators.data.size ≤ 2 ^ 40)
    -- The epoch of `nextLast` is at most `high + 1`.
    {high : ℕ} (window : (getCurrentEpoch nextLast.state).toNat ≤ high + 1)
    -- The guard of the drift, with the Gloas flag of the window, holds at the run's end and `high`.
    (guard : forkGuardAt config ⟨fork, states epochs⟩ high)
    -- At the run's end, the voters' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- It must also cover the stake margin of the window and three times `removed`.
        forkStakeMargin config ⟨fork, states epochs⟩ high + 3 * removed ≤
      stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    -- Either some visited state of the leak run does not leak.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      -- Or the slot that leaves that state raises the finalized epoch.
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      -- Or the first epoch at `root` is finalized after the slot step that ends the next epoch.
      after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  have toNext := (Run.nil.snoc (Step.slot advanced)).append nextRun
  -- A slashed flag at the first epoch end persists to the second.
  have noSlashingLast : ∀ i ∈ getActiveValidatorIndices last.state (getCurrentEpoch last.state),
      (last.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        ((states epochs).validators.data[i.toNat]?).map (·.slashed) = some true := by
    intro i active slashed
    apply noSlashing i (.inl active)
    obtain ⟨v, found, flag⟩ := Option.map_eq_some_iff.mp slashed
    obtain ⟨w, read, marked⟩ := toNext.slashedPersistence _ _ found flag
    rw [read]
    simp [marked]
  apply finalized_of_leakRun_included_of_newlySlashedStake altair bands biasPos quotientPos
    aligned driftParameters caps twoSlots run covered shared genesis lead epochRun sameEpoch
    lastSlot late rootOk missedLe included advanced nextRun nextSame nextLastSlot nextRootOk
    nextMissedLe nextIncluded nextAdvanced unslashed activeBefore room window guard
    (extra := 0)
  · exact (newlySlashedStake_eq_zero noSlashingLast).le
  · exact (newlySlashedStake_eq_zero (fun i active => noSlashing i (.inr active))).le
  · simpa only [Nat.mul_zero, Nat.add_zero] using strong

end Leak

end EthLib.Consensus
