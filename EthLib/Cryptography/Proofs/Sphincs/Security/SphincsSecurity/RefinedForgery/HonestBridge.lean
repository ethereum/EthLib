module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.RouteStart
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.HonestWin
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.Outcome

/-!
# Proofs: from the seed-free experiment to the interpreted run, against the honest signer

The seed-free win of the honest game is at most the win in the stopped prepared world.

For each sample and exposure, that win is at most a correct guess or the refined bad event.

That bad event belongs to the interpreted honest game.

The bound needs a positive kept height of the top layer and a budget below `2^256`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Concrete
open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- The seed-free win of the honest game is at most the win in the stopped prepared world.

In that world, the chain values above the words are exposed. -/
theorem seedFree_le_exposeP_honestSignCostSource (adversary : Adversary) (q : ℕ)
    (steps : Message → Randomness) :
    Pr{let x ← seedFreeExperimentWith honestSignCostSource (internalize adversary) q steps}[
        Win x] ≤
      Pr{let x ← (do
        let parameterOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation parameterOutput fixed highs remaining
        let known ← exposeR (aboveList (truncateHash parameterOutput) prepared.1)
          (knownOf (truncateHash parameterOutput) fixed)
        HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
          (erase (trace (richProgramWith honestSignCostSource (internalize adversary) q
            (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] :=
  seedFree_le_exposePWith honestSignCostSource adversary q steps
    (onlyShort_richProgramWith_honestSignCostSource adversary q)

end SphincsSecurity.Security.HiddenBridge

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView HiddenReveal
open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

attribute [local instance] Classical.propDecidable

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- The interpreted honest game with a completed table bounds the stopped experiment.

A stop or a win is at most as likely as a correct guess or the refined bad event.

The knowledge is drawn by the above-word exposure.

It assumes a positive kept height of the top layer and a budget below `2^256`. -/
theorem stopped_le_interp_exposeV_honestSignCostSource (hb : 0 < keptHeight topLayer)
    (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList (truncateHash parameterOutput) prepared.1)
      (knownOf (truncateHash parameterOutput) fixed))) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgramWith honestSignCostSource (internalize adversary) q
          (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        known prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ← (interp tg prepared.2 (sampleModel parameterOutput highs)
          (costGameXWith (honestSignCostSource (truncateHash parameterOutput)
              (sampleData parameterOutput fixed highs remaining steps))
            (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps) (internalize adversary)) q
          (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$>
                          completion result.2.known)}[CorrectGuess x.1 x.2.2 ∨
          badAV parameterOutput fixed highs remaining prepared.1 x.1
            (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] :=
  stopped_le_interp_exposeVWith honestSignCostSource adversary q
    (win_implies_badA_honestSignCostSource hb adversary q hq) parameterOutput fixed highs
    remaining steps prepared hprepared tg known hk

end SphincsSecurity.Security.ForsPotential
