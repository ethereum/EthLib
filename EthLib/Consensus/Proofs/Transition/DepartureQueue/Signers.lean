module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Participation

/-!
# Proofs: the signer bound from the departure allowance of a run

Along a run from Electra, the stake that leaves the active set at an epoch is bounded.

Active validators that did not sign may cover that bound and the exits set before the run.

Then the signers of the previous epoch hold at most the total active balance.

The signer bound holds even when validators exit at the epoch boundary.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety

/-- From Electra, the signers stay within the active balance at the end of a run.

It assumes that the active validators outside the unslashed signers cover the departures. -/
theorem Run.signersWithinActive_of_departureAllowance {preset : Preset} {config : Config}
    {checks : SignatureChecks} {first last : ForkedBeaconState preset}
    -- An accepted run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The run starts at Electra or later.
    (electra : .pectra ≤ first.fork)
    -- Assume the end of the run has 64-bit registry positions.
    (indexable : last.state.RegistryIndexable)
    -- The exit churn cap, the consolidation churn cap, a charge bound and an inherited stake.
    (exitCap consolidationCap chargeCap inherited : Nat)
    -- Assume the exit churn at the start of each step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Assume the consolidation churn where each site of the run reads it is at most the cap.
    (consolidationRates : ∀ site ∈ run.consolidationSites,
      ∀ (_ : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- Assume each charge of the run is at most `chargeCap`.
    (charges : ∀ charge ∈ run.departureCharges, charge.amount ≤ chargeCap)
    -- Assume the current epoch at the end is not the far future.
    (notFar : getCurrentEpoch last.state ≠ FAR_FUTURE_EPOCH)
    -- The end of the run is before PQ.
    (beforePq : last.fork < .pq)
    -- Assume leavers whose exit epoch at the start is the current one weigh at most `inherited`.
    (inheritedBound : stake (fun i => balanceAt last.state i.toNat)
      (((getActiveValidatorIndices last.state (getPreviousEpoch last.state)).toFinset \
        (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset).filter
          fun i => ∃ old, first.state.validators.data[i.toNat]? = some old ∧
            old.exitEpoch.toNat = (getCurrentEpoch last.state).toNat) ≤ inherited)
    -- Assume, per flag, active ones outside unslashed signers weigh ≥ `inherited` + allowance.
    (reserve : ∀ (altair : .altair ≤ last.fork)
      (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) (indices : List ValidatorIndex),
      getUnslashedParticipatingIndices last.state altair flagIndex.val.toUInt64
          (getPreviousEpoch last.state) = .ok indices →
      inherited + run.departureAllowance electra exitCap consolidationCap chargeCap
          (getCurrentEpoch last.state).toNat ≤
        stake (fun i => balanceAt last.state i.toNat)
          ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset \
            indices.toFinset)) :
    -- The signers of the previous epoch hold at most the total active balance.
    SignersWithinActive config last.state := by
  have altair : .altair ≤ last.fork := Nat.le_trans (by decide : .altair ≤ Fork.pectra)
    (Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps))
  let weight := fun i : ValidatorIndex => balanceAt last.state i.toNat
  let active := (getActiveValidatorIndices last.state (getCurrentEpoch last.state)).toFinset
  let previous := (getActiveValidatorIndices last.state (getPreviousEpoch last.state)).toFinset
  refine .of_stake_sdiff_le altair fun flagIndex indices listed => ?_
  -- A signer is active in the previous epoch, so a signer not active now left the active set.
  have left : stake weight (indices.toFinset \ active) ≤ stake weight (previous \ active) :=
    stake_mono fun i member => by
      obtain ⟨signer, inactive⟩ := Finset.mem_sdiff.mp member
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
        (mem_getUnslashedParticipatingIndices listed i (List.mem_toFinset.mp signer)).1, inactive⟩
  -- The run bounds the stake that left, and nobody left in the genesis epoch.
  have departed : stake weight (previous \ active) ≤ inherited +
      run.departureAllowance electra exitCap consolidationCap chargeCap
        (getCurrentEpoch last.state).toNat := by
    by_cases genesis : (getCurrentEpoch last.state).toNat = 0
    · simp only [previous, active, getPreviousEpoch_eq_of_genesis genesis, Finset.sdiff_self,
        stake_empty]
      exact Nat.zero_le _
    · have follows := getPreviousEpoch_toNat last.state
      exact (stake_sdiff_getActiveValidatorIndices_le_of_rates run electra exitCap
        consolidationCap chargeCap indexable exitRates consolidationRates charges
        (epoch := getPreviousEpoch last.state) (by omega) notFar beforePq).trans
        (Nat.add_le_add_right inheritedBound _)
  exact left.trans (departed.trans (reserve altair flagIndex indices listed))

end EthLib.Consensus
