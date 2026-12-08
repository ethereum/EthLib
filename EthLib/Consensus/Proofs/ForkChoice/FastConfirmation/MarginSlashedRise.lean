module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.MarginRise
public import EthLib.Consensus.Proofs.DirectSafety.SlashedRise

/-!
# The slashed rise of the margin drift from the room at the source

The window weights count the positions slashed in the later state, so their rise enters the drift.

Within the seed lookahead, those positions are already active or scheduled at the source.

Each rises by at most its room below the fork's largest effective balance, read at the source.

With the guard, the drift reserve then rests on the source alone, before Gloas.

From Electra that room is the compounding cap per validator, far above the active stake.

So the reserve is useful only before Electra.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {J : Set ValidatorIndex}

/-- With a seed lookahead of at least four, the room at the source pays the slashed rise.

A run from a genesis state reaches the source. -/
theorem runSlashedRiseWithin_of_room {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      (DirectSafety.slashedRiseBudget ⟨fork, source⟩ ((getCurrentEpoch source).toNat + 3)) := by
  intro state run gap _
  obtain ⟨tail⟩ := run
  -- The source and the later state share their fork, so they share the regime of Electra.
  have regime : .pectra ≤ fork ∨ fork < .pectra := by
    by_cases electra : .pectra ≤ fork
    · exact .inl electra
    · exact .inr (Nat.lt_of_not_le electra)
  have bound := DirectSafety.slashedRiseCorrection_le_budget shared tail genesis caps regime
    (PqUncrossed.refl _)
    (high := (getCurrentEpoch source).toNat + 3) (by exact gap) (by simp only; omega)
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

The joins are read from the source, and the slashed rise is paid by the room there.

From Electra that room is far above the active stake, so the reserve is useful only before it. -/
theorem runDriftReserve_of_guard_of_room {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (shared : Run config checks g ⟨fork, source⟩)
    (genesis : Genesis (config := config) (checks := checks) g)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (early : fork < .glamsterdam)
    (guard : DirectSafety.Apriori.aprioriGuardAt config ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3)) :
    let fall := DirectSafety.Apriori.drift (config := config) ⟨fork, source⟩
      ((getCurrentEpoch source).toNat + 3) / 2
    let rise := activationReserveWithin source 4 +
      (DirectSafety.Apriori.gainBudget (config := config) ⟨fork, source⟩
          ((getCurrentEpoch source).toNat + 3) +
        DirectSafety.slashedRiseBudget ⟨fork, source⟩ ((getCurrentEpoch source).toNat + 3))
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * fall + rise + scoreRiseBound preset config rise) :=
  runDriftReserve_of_guard shared genesis parameters caps aligned twoSlots lookahead early guard
    (runSlashedRiseWithin_of_room shared genesis caps lookahead)

end EthLib.Consensus.Models.Network
