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

/-- The gain budget read at the source pays the unslashed rise within four epochs.

A run from a genesis state reaches the source, before Gloas.

The guard of the bound holds at the source, for the window up to four epochs after it. -/
theorem runBalanceRiseWithin_of_gainBudget {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    (genesis : Genesis (config := config) (checks := checks) g)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (early : fork < .glamsterdam)
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3)) :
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

/-- With a seed lookahead of at least four, the guard at the source gives the drift reserve.

The honest fall is paid by the a priori drift, the unslashed rise by the gain budget.

The joins are read from the source; the rise of the positions slashed later is assumed. -/
theorem runDriftReserve_of_guard {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    (genesis : Genesis (config := config) (checks := checks) g)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (early : fork < .glamsterdam)
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3))
    {slashedRise : ℕ}
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    let fall := DirectSafety.Apriori.drift (config := config) ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3) / 2
    let rise := activationReserveWithin source 4 +
      (DirectSafety.Apriori.gainBudget (config := config) ⟨fork, source⟩
        ((getCurrentEpoch source).toNat + 3) + slashedRise)
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * fall + rise + scoreRiseBound preset config rise) :=
  runDriftReserve_of_within
    (fun state _ _ => (BeaconState.registryWithinLimit_of_lt early state).indexable)
    (runFallWithin_of_drift shared genesis parameters caps aligned twoSlots early guard)
    (runRiseWithin_of_balanceRise lookahead
      (runBalanceRiseWithin_of_gainBudget shared genesis parameters caps aligned twoSlots early
        guard) slashedRises)

end EthLib.Consensus.Models.Network
