module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Game
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.PreparedSearch

/-!
# The honest reads of the game

The adversary's draws and hash queries are raw queries, and so is the verification.

So the game reads only harmless inputs whenever its signer does.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView

section Generic

variable (parameter : PublicParameter) (data : PublicData) {H : Type} [HonestReads H HashInput]
  (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) {A : Type}
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A lifted hash computation makes no honest read. -/
theorem honestOkFrom_liftM_hash {α : Type} (computation : OracleComp HashSpec α) :
    HonestOkFrom tg initial model (liftM computation : OracleComp (CostSpec H) α) :=
  honestOkFrom_of_allQueriesSatisfy tg initial model
    (allQueriesSatisfy_liftM_hash _ (fun _ h => h) computation)

theorem honestOkFrom_finishGame (L : QueryLog SigningSpec) (forgery : Forgery) :
    HonestOkFrom tg initial model (finishGame (H := H) parameter data L forgery) :=
  (honestOkFrom_liftM_hash tg initial model _).bind tg initial model fun _ =>
    honestOkFrom_pure tg initial model _

/-- The rest of the game reads honestly when its signer does, on every message. -/
theorem honestOkFrom_advProgWith (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : ∀ message, HonestOkFrom tg initial model (sign message)) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      HonestOkFrom tg initial model (advProgWith parameter data sign M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L
      rw [advProgWith_pure]
      exact honestOkFrom_finishGame parameter data tg initial model L forgery
  | query_bind input next ih =>
      intro L
      rcases input with (draw | bytes) | message
      · rw [advProgWith_draw]
        exact (honestOkFrom_query_bind tg initial model _ _).2
          ⟨fun _ he => (by cases he), fun value _ => ih value L⟩
      · rw [advProgWith_hash]
        exact (honestOkFrom_query_bind tg initial model _ _).2
          ⟨fun _ he => (by cases he), fun value _ => ih value L⟩
      · rw [advProgWith_sign]
        exact (hsign message).bind tg initial model fun r => ih r _

/-- The game reads honestly when its signer does, on every message. -/
theorem honestOkFrom_costGameXWith (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : ∀ message, HonestOkFrom tg initial model (sign message)) (adversary : Adversary) :
    HonestOkFrom tg initial model (HiddenBridge.costGameXWith sign parameter data adversary) := by
  rw [HiddenBridge.costGameXWith, costRestXWith_eq]
  exact (honestOkFrom_query_bind tg initial model _ _).2
    ⟨fun _ he => (by cases he), fun _ _ => honestOkFrom_advProgWith parameter data tg initial model
      sign hsign _ _⟩

end Generic

section Sample

open Completeness SeedModel Assembly Reduce Internalize HiddenBridge

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- From a prepared cache, the game against the sampled honest signer reads only harmless inputs.

The targeting must leave every message-digest input untargeted. -/
theorem honestOkFrom_honestCostGameX (tg : Targeting HashInput HashOutput Coordinate)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → tg.kind x = .none) (parameterOutput : HashOutput)
    (fixed : HiddenGraph.Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (adversary : Adversary) :
    HonestOkFrom tg prepared.2 (sampleModel parameterOutput highs)
      (costGameXWith (honestSignCostSource (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))
        (truncateHash parameterOutput) (sampleData parameterOutput fixed highs remaining steps)
        adversary) :=
  honestOkFrom_costGameXWith _ _ tg prepared.2 _ _ (honestOkFrom_honestSignCostSource tg
    prepared.2 _ _ _ (signerReadsGood_preparation tg hmsg parameterOutput fixed highs remaining
      steps prepared hprepared)) adversary

end Sample

end SphincsSecurity.Security.ForsPotential
