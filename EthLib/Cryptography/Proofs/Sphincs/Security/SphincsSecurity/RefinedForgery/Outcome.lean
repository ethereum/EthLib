module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.Win

/-!
# Proofs: the refined classification with a valid transcript

The bounds on FORS contacts need the finished outcome of a winning run.

They also need its transcript to be valid.

This module keeps both on the way from the stopped experiment to the interpreted run.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph


/-- The refined bad event of a finished run whose transcript is valid. -/
def badAV (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding))
    (table : Coordinate → Digest)
    (v : ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) ×
        QueryCache HashSpec) :
    Prop :=
  badA parameterOutput fixed highs remaining results table v ∧
    ∃ outcome, v.1.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1

end SphincsSecurity.Security.HiddenBridge

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
    HiddenReveal SphincsSecurity.Base.Domination
open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
    highsSampleable
  remainingSampleable

section Signer

/-- The interpreted run against a signer, with a completed table, bounds the stopped experiment.

A stop or a win is at most as likely as a correct guess or the refined bad event.

The knowledge holds the fixed values, and otherwise only chain values above the word.

The signer's wins are assumed to yield the refined bad event. -/
theorem stopped_le_interpVWith {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) (q : ℕ) (hwin : WinImpliesBadA sign adversary q)
    (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate)
    (known : Knowledge Coordinate)
    (hknownOf : ∀ c v, knownOf (truncateHash parameterOutput) fixed c = some v → known c = some v)
    (hknown : ∀ c v, known c = some v →
      knownOf (truncateHash parameterOutput) fixed c = some v ∨ AboveWord
          (truncateHash parameterOutput) prepared.1 c) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgramWith sign (internalize adversary) q
          (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        known prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ← (interp tg prepared.2 (sampleModel parameterOutput highs)
          (costGameXWith (sign (truncateHash parameterOutput)
              (sampleData parameterOutput fixed highs remaining steps))
            (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps) (internalize adversary)) q
          (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$>
                          completion result.2.known)}[CorrectGuess x.1 x.2.2 ∨
          badAV parameterOutput fixed highs remaining prepared.1 x.1
            (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] :=
  stopped_le_interp_of_win sign (internalize adversary) q _ _ _ tg known prepared.2
    (badAV parameterOutput fixed highs remaining prepared.1)
    fun table hag outcome reveals entries cacheF hr hw => by
      refine ⟨hwin parameterOutput fixed highs remaining steps prepared hprepared known hknownOf
        hknown table ((agrees_iff_extending _ table).1 hag) outcome reveals entries cacheF hr hw,
        outcome, rfl, ?_⟩
      simp only [outcomeWins, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.1.1

/-- The same bound against a signer holds for knowledge drawn by the above-word exposure.

The signer's wins are assumed to yield the refined bad event. -/
theorem stopped_le_interp_exposeVWith {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) (q : ℕ) (hwin : WinImpliesBadA sign adversary q)
    (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList (truncateHash parameterOutput) prepared.1)
      (knownOf (truncateHash parameterOutput) fixed))) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgramWith sign (internalize adversary) q
          (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        known prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ← (interp tg prepared.2 (sampleModel parameterOutput highs)
          (costGameXWith (sign (truncateHash parameterOutput)
              (sampleData parameterOutput fixed highs remaining steps))
            (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps) (internalize adversary)) q
          (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$>
                          completion result.2.known)}[CorrectGuess x.1 x.2.2 ∨
          badAV parameterOutput fixed highs remaining prepared.1 x.1
            (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] :=
  stopped_le_interpVWith sign adversary q hwin parameterOutput fixed highs remaining steps prepared
      hprepared tg known
    (expose_known_support _ fixed prepared.1 known hk).1
        (expose_known_support _ fixed prepared.1 known hk).2

end Signer

end SphincsSecurity.Security.ForsPotential
