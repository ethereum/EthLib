module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Game
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.PreparedSearch

/-!
# The honest reads of the game

From a prepared cache, the game reads honestly whenever its signer does.

Key generation's tick, the adversary's draws and hash queries, and the verification are raw queries.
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

/-- The verification of the forgery makes no honest read. -/
theorem honestOkFrom_finishGame (L : QueryLog SigningSpec) (forgery : Forgery) :
    HonestOkFrom tg initial model (finishGame (H := H) parameter data L forgery) :=
  (honestOkFrom_liftM_hash tg initial model _).bind tg initial model fun _ =>
    honestOkFrom_pure tg initial model _

/-- The rest of the game reads honestly when its signer does, on every message.

The condition on the signer holds mid-run too, since every state of the run extends the cache. -/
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

/-- From a prepared cache, the game against the sampled honest signer reads honestly.

The targeting must leave every message-digest input untargeted. -/
theorem honestOkFrom_costGameXWith_honestSignCostSource
    (tg : Targeting HashInput HashOutput Coordinate)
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
