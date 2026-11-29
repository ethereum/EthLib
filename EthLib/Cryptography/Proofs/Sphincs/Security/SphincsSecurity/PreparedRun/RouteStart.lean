module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.Expose

/-!
# The two starting points of the final bound

The final bound starts from the seed-free win of an internalized adversary.

The deterministic signer reduces to that win.

Each route bounds that win by the stopped prepared experiment.

One route also exposes the chain values above the words.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete
open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
    highsSampleable
  remainingSampleable

/-- Stopping or winning has the same probability in the capped game as in the rich program.

This holds from any knowledge and cache. -/
private theorem stopped_win_eq_richWin {A : Type}
    {model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate}
    {adversary : Adversary} {q : Nat} {parameter : PublicParameter} {data : PublicData}
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    Pr{let x ← Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model
        (erase (trace (cap (costGame parameter data adversary) q))) known cache}[StopOr Win x] =
      Pr{let x ← HiddenOutside.stoppedExperiment model
          (erase (trace (richProgram adversary q parameter data))) known cache}[
        StopOr RichWin x] := by
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  rw [cap_costGame_eq, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  apply prEvent_congr
  intro result
  rcases result with _ | ⟨⟨⟨outcome, _⟩, _⟩, _⟩
  · rfl
  · cases outcome <;> simp [HiddenReveal.StopOr, Function.comp_def, Win, RichWin]

/-- The sampled program of an internalized adversary asks only short queries. -/
private theorem sampleProgram_onlyShort (adversary : Adversary) (q : Nat)
    (steps : Message → Randomness) (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    OnlyShort (erase (trace (sampleProgram (internalize adversary) q steps parameterOutput fixed
      highs remaining))) :=
  OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame _ _ adversary) q))

/-- The seed-free win is at most the win in the stopped prepared world. -/
theorem seedFree_le_prep (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      Pr{let x ← (do
        let parameterOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation parameterOutput fixed highs remaining
        HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps))))
          (knownOf (truncateHash parameterOutput) fixed)
              prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_stopped (internalize adversary) q steps Win).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun parameterOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  unfold outsideFn
  rw [(evalDist_stoppedExperiment_prep (sampleModel parameterOutput highs) _
      (truncateHash parameterOutput)
      (sampleData parameterOutput fixed highs remaining)
      _ (sampleProgram_onlyShort adversary q steps parameterOutput fixed highs
        remaining) _).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  exact stopped_win_eq_richWin (knownOf (truncateHash parameterOutput) fixed) prepared.2

/-- The seed-free win is at most the win in the stopped prepared world.

In that world, the chain values above the words are exposed. -/
theorem seedFree_le_exposeP (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      Pr{let x ← (do
        let parameterOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation parameterOutput fixed highs remaining
        let known ← exposeR (aboveList (truncateHash parameterOutput) prepared.1)
          (knownOf (truncateHash parameterOutput) fixed)
        HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_expose (internalize adversary) q steps Win
    (fun parameterOutput fixed highs remaining outsideTable =>
      aboveList (truncateHash parameterOutput)
        (resultsOf (truncateHash parameterOutput)
            (keyMessages (sampleData parameterOutput fixed highs remaining))
          (outsideFn (splitMaterial parameterOutput highs remaining fixed)
            (splitAnswers highs remaining fixed) outsideTable)))).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun parameterOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  unfold outsideFn
  rw [(evalDist_expose_prep (sampleModel parameterOutput highs) _ (truncateHash parameterOutput)
      (keyMessages (sampleData parameterOutput fixed highs remaining))
      (fun key => shortMessage_keyMessage _ _ _ _)
      _ (sampleProgram_onlyShort adversary q steps parameterOutput fixed highs
        remaining) _
      (aboveList (truncateHash parameterOutput))).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun known => ?_
  exact stopped_win_eq_richWin known prepared.2

end SphincsSecurity.Security.HiddenBridge
