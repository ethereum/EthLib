module

public import EthLib.Consensus.Proofs.DirectSafety.Indices
import EthLib.Consensus.Proofs.Transition.SlashedFlagsBlock

/-!
# Slashed validators come from evidence that names their index

A slashed flag at the end of a run was set at its start, or a block of the run slashed it.

That block carries a slashing that names the index of the flag.

The walk reads the flag at each position of the registry, never a key.

So it holds across the upgrade to PQ, which rewrites every key but keeps each flag.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A slashed flag at index `i` after a step was set before it.

Otherwise the step is a block with a slashing that names index `i`.

The step may be at any fork, and a slot step may cross any upgrade. -/
theorem _root_.EthLib.Consensus.Step.slashedFlagAt_evidenceAt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (i : ValidatorIndex)
    (marked : slashedFlagAt y.state i.toNat = some true) :
    slashedFlagAt x.state i.toNat = some true ∨ step.SlashingEvidenceAt i := by
  cases step with
  | slot ok => exact .inl (SlashedFlagsBack.of_advanceSlotAcross ok _ marked)
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    rcases slashedFlagAt_processBlock blockRun.processedOk _ marked with
      before | ⟨sl, member, equal⟩ | ⟨sl, member, j, named, equal⟩
    · exact .inl before
    · exact .inr (.inl ⟨sl, member, UInt64.toNat_inj.mp equal⟩)
    · exact .inr (.inr ⟨sl, member, UInt64.toNat_inj.mp equal ▸ named⟩)

/-- A validator slashed at the end of a run at index `i` was slashed there at the start.

Otherwise a block of the run carries a slashing that names index `i`.

The run may cross the upgrade to PQ, which keeps the slashed flag at each position. -/
theorem _root_.EthLib.Consensus.Run.slashed_evidenceAt {x a : ForkedBeaconState preset}
    (run : Run config checks x a) (i : ValidatorIndex) (v : Validator)
    (found : a.state.validators.data[i.toNat]? = some v) (slashed : v.slashed = true) :
    (∃ w, x.state.validators.data[i.toNat]? = some w ∧ w.slashed = true) ∨
      run.SlashingEvidenceAt i := by
  -- The walk reads the flag at the position of the index.
  have walk : slashedFlagAt x.state i.toNat = some true ∨ run.SlashingEvidenceAt i := by
    have marked : slashedFlagAt a.state i.toNat = some true := by
      simp [slashedFlagAt, found, slashed]
    clear found slashed v
    induction run with
    | nil => exact .inl marked
    | snoc pre step ih =>
      rcases step.slashedFlagAt_evidenceAt i marked with before | evidence
      · refine (ih before).imp_right ?_
        rintro ⟨u, w, occurrence, contained, evidence⟩
        exact ⟨u, w, occurrence, .earlier contained step, evidence⟩
      · exact .inr ⟨_, _, step, .last pre step, evidence⟩
  refine walk.imp_left fun flag => ?_
  obtain ⟨w, foundW, flagW⟩ := Option.map_eq_some_iff.mp flag
  exact ⟨w, foundW, flagW⟩

end EthLib.Consensus.DirectSafety
