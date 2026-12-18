module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginFall
public import EthLib.Consensus.Proofs.DirectSafety.RiseBudget

/-!
# The unslashed rise of the margin drift from the gain budget

The drift reserve charges the rise of the effective balances over four epochs.

The direct-safety gain budget, read at the source, bounds that rise.

It counts only the positions unslashed in the later state.

With the honest fall from the a priori drift, it gives the reserve.

The rise of the positions slashed later stays an assumption here.

Another module pays it from the room at the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {J : Set ValidatorIndex}

/-- The gain budget read at the source pays the unslashed rise within four epochs. -/
theorem runBalanceRiseWithin_of_gainBudget {g : ForkedBeaconState preset}
    -- A run reaches the source from the state `g`.
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The a priori guard holds at the source, for the window up to four epochs after it.
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3)) :
    -- Within four epochs, positions unslashed later rise by at most the gain budget at the source.
    RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source
      (DirectSafety.Apriori.gainBudget (config := config) ⟨fork, source⟩
        ((getCurrentEpoch source).toNat + 3)) := by
  intro state run gap _
  obtain ⟨tail⟩ := run
  have bound := DirectSafety.riseCorrection_le_gainBudget_of_guard shared tail genesis parameters
    caps aligned early (high := (getCurrentEpoch source).toNat + 3) (by exact gap) guard twoSlots
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) bound
  -- Each term is the rise of the direct-safety sum, read at the same position.
  cases found : state.validators.data[i]? with
  | none => simp
  | some v =>
    cases active : isActiveAt state (getCurrentEpoch state) i <;>
      cases slashed : v.slashed <;>
      simp [activeBalanceAt, active, found, slashed, balanceAt, effectiveAt]

/-- The guard at the source gives the drift reserve, with the slashed rise assumed. -/
theorem runDriftReserve_of_guard {g : ForkedBeaconState preset}
    -- A run reaches the source from the state `g`.
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The seed lookahead is at least four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The a priori guard holds at the source, for the window up to four epochs after it.
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3))
    -- A bound on the rise of the positions slashed later.
    {slashedRise : ℕ}
    -- Within four epochs, the positions slashed later rise by at most that bound.
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    -- The fall is half the a priori drift read at the source.
    let fall := DirectSafety.Apriori.drift (config := config) ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3) / 2
    -- The rise is the stake of the source's activations due within four epochs.
    let rise := activationReserveWithin source 4 +
      -- Add the gain budget and the slashed rise.
      (DirectSafety.Apriori.gainBudget (config := config) ⟨fork, source⟩
        ((getCurrentEpoch source).toNat + 3) + slashedRise)
    -- The drift reserve is three falls, the rise and the rise of the proposer score it allows.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * fall + rise + scoreRiseBound preset config rise) :=
  runDriftReserve_of_within
    (fun state _ _ => (BeaconState.registryWithinLimit_of_lt early state).indexable)
    (runFallWithin_of_drift shared genesis parameters caps aligned twoSlots early guard)
    (runRiseWithin_of_balanceRise lookahead
      (runBalanceRiseWithin_of_gainBudget shared genesis parameters caps aligned twoSlots early
        guard) slashedRises)

end EthLib.Consensus.Models.Network
