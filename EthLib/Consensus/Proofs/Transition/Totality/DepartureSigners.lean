module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: active signer bounds from a run's departure budget

Along a run from Electra, a per-flag reserve of active non-signers can cover the exits.

When it covers inherited departures and the run's allowance, signers stay within active stake.

So the next bounded slot advance succeeds even while validators exit at the epoch boundary.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety

open scoped Classical

/-- Along an Electra+ run, an active reserve covering departures bounds previous-epoch signers. -/
theorem Run.signersWithinActive_of_departureAllowance {preset : Preset} {config : Config}
    {checks : SignatureChecks} {first last : ForkedBeaconState preset}
    -- The accepted beacon-chain run ending at `last`.
    (run : Run config checks first last)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ first.fork)
    -- The terminal registry fits in 64-bit indices.
    (indexable : last.state.RegistryIndexable)
    -- Bounds on per-step exit churn, consolidation churn, departure charges, and inherited exits.
    (exitCap consolidationCap chargeCap inherited : Nat)
    -- Each step of the run has its exit churn limit at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each consolidation site of the run has its churn limit at most `consolidationCap`.
    (consolidationRates : ∀ site ∈ run.consolidationSites,
      ∀ (_ : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- Each departure charge along the run is at most `chargeCap`.
    (charges : ∀ charge ∈ run.departureCharges, charge.amount ≤ chargeCap)
    -- The current epoch is the successor of the previous epoch.
    (follows : (getCurrentEpoch last.state).toNat = (getPreviousEpoch last.state).toNat + 1)
    -- The current epoch is not the far-future sentinel.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- Stake of validators that already carried this exit epoch at run start is at most `inherited`.
    (inheritedBound : stake (fun i => balanceAt last.state i.toNat)
      (((getActiveValidatorIndices last.state (getPreviousEpoch last.state)).toFinset \
        (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset).filter
          fun i => ∃ old, first.state.validators.data[i.toNat]? = some old ∧
            old.exitEpoch.toNat = (getCurrentEpoch last.state).toNat) ≤ inherited)
    -- For every participation flag, active non-participants cover inherited and run departures.
    (reserve : ∀ (altair : .altair ≤ last.fork)
      (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) (indices : List ValidatorIndex),
      getUnslashedParticipatingIndices last.state altair flagIndex.val.toUInt64
          (getPreviousEpoch last.state) = .ok indices →
      inherited + run.departureAllowance electra exitCap consolidationCap chargeCap
          (getCurrentEpoch last.state).toNat ≤
        stake (fun i => balanceAt last.state i.toNat)
          ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset \
            indices.toFinset)) :
    -- The previous-epoch signers hold at most the current total active balance.
    SignersWithinActive last.state := by
  have altair : .altair ≤ last.fork := Nat.le_trans (by decide : .altair ≤ Fork.pectra)
    (Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps))
  intro total activeTotal
  refine ⟨fun before => absurd altair (Nat.not_le_of_lt before), ?_⟩
  intro atAltair flagIndex indices amount weighedIndices participatingTotal
  let weight := fun i : ValidatorIndex => balanceAt last.state i.toNat
  let active := (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset
  let previous := (getActiveValidatorIndices last.state (getPreviousEpoch last.state)).toFinset
  let participating := indices.toFinset
  have departs : stake weight (previous \ active) ≤ stake weight (active \ participating) :=
    (stake_sdiff_getActiveValidatorIndices_le_of_rates run electra exitCap consolidationCap
      chargeCap indexable exitRates consolidationRates charges follows notFar).trans
      ((Nat.add_le_add_right inheritedBound _).trans
        (reserve atAltair flagIndex indices weighedIndices))
  have participatedBefore : participating ⊆ previous := by
    intro i mem
    exact List.mem_toFinset.mpr (mem_getUnslashedParticipatingIndices weighedIndices i
      (List.mem_toFinset.mp mem)).1
  have covered : participating ⊆ (active ∩ participating) ∪ (previous \ active) := by
    intro i mem
    by_cases isActive : i ∈ active
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨isActive, mem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨participatedBefore mem, isActive⟩)
  have splitActive : stake weight (active \ participating) +
      stake weight (active ∩ participating) = stake weight active := by
    have subset : active ∩ participating ⊆ active := Finset.inter_subset_left
    have difference : active \ (active ∩ participating) = active \ participating := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    simpa only [stake, difference] using Finset.sum_sdiff (f := weight) subset
  have room : stake weight participating ≤ stake weight active := by
    calc
      _ ≤ stake weight ((active ∩ participating) ∪ (previous \ active)) := stake_mono covered
      _ ≤ stake weight (active ∩ participating) + stake weight (previous \ active) :=
        stake_union_le _ _
      _ ≤ stake weight (active ∩ participating) + stake weight (active \ participating) :=
        Nat.add_le_add_left departs _
      _ = stake weight active := (Nat.add_comm _ _).trans splitActive
  apply UInt64.le_iff_toNat_le.mpr
  rw [(getTotalBalance_ok_iff_stake.mp participatingTotal).2.2,
    (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok activeTotal)).2.2]
  exact max_le_max_left _ room

/-- Along an Electra+ run, a departure-budget reserve makes the next bounded slot advance pass. -/
theorem ChainHolds.advanceSlotAcross_exists_ok_of_departureAllowance {preset : Preset}
    {config : Config} {checks : SignatureChecks}
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszType (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {first last : ForkedBeaconState preset}
    -- The accepted beacon-chain run ending at `last`.
    (run : Run config checks first last)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ first.fork)
    -- The terminal registry fits in 64-bit indices.
    (indexable : last.state.RegistryIndexable)
    -- Bounds on per-step exit churn, consolidation churn, departure charges, and inherited exits.
    (exitCap consolidationCap chargeCap inherited : Nat)
    -- Each step of the run has its exit churn limit at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each consolidation site of the run has its churn limit at most `consolidationCap`.
    (consolidationRates : ∀ site ∈ run.consolidationSites,
      ∀ (_ : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- Each departure charge along the run is at most `chargeCap`.
    (charges : ∀ charge ∈ run.departureCharges, charge.amount ≤ chargeCap)
    -- The current epoch is the successor of the previous epoch.
    (follows : (getCurrentEpoch last.state).toNat = (getPreviousEpoch last.state).toNat + 1)
    -- The current epoch is not the far-future sentinel.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- Stake of validators that already carried this exit epoch at run start is at most `inherited`.
    (inheritedBound : stake (fun i => balanceAt last.state i.toNat)
      (((getActiveValidatorIndices last.state (getPreviousEpoch last.state)).toFinset \
        (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset).filter
          fun i => ∃ old, first.state.validators.data[i.toNat]? = some old ∧
            old.exitEpoch.toNat = (getCurrentEpoch last.state).toNat) ≤ inherited)
    -- For every participation flag, active non-participants cover inherited and run departures.
    (reserve : ∀ (altair : .altair ≤ last.fork)
      (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) (indices : List ValidatorIndex),
      getUnslashedParticipatingIndices last.state altair flagIndex.val.toUInt64
          (getPreviousEpoch last.state) = .ok indices →
      inherited + run.departureAllowance electra exitCap consolidationCap chargeCap
          (getCurrentEpoch last.state).toNat ≤
        stake (fun i => balanceAt last.state i.toNat)
          ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset \
            indices.toFinset))
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain conditions hold for the run parameters.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The epoch window fits within `lastEpoch`.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The terminal state keeps the chain invariants.
    (holds : ChainHolds config start step budget startEpoch blocks last.state)
    -- From Glamsterdam, the terminal state meets its SSZ size bounds.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The next slot stays within the covered epoch window.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Epoch-boundary committee draws terminate if the next slot starts an epoch.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- Any due fork upgrade draws terminate.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd upgrading) :
    -- The next slot advance across forks succeeds.
    ∃ next, advanceSlotAcross config checks last = .ok next := by
  have signers := run.signersWithinActive_of_departureAllowance electra indexable
    exitCap consolidationCap chargeCap inherited exitRates consolidationRates charges follows
    notFar inheritedBound reserve
  have altair : .altair ≤ last.fork := Nat.le_trans (by decide : .altair ≤ Fork.pectra)
    (Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps))
  refine ChainHolds.advanceSlotAcross_exists_ok conditions fits holds sized within ?_ draws
    upgradeDraws (fun early => (Nat.not_le_of_lt early altair).elim)
  intro _ cached cachedOk
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  exact signers

end EthLib.Consensus
