module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.SampleEvents
public import
    EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.Contact.Signing

/-!
# What the small-budget route needs of a signer

The small-budget route bounds the game against a signer through six laws of that signer.

The counted signer satisfies them.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenReveal Short
open HiddenBridge PotentialA Completeness SeedModel Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- The laws of a signer that the small-budget route needs.

For one signing call, the last three restate the steps of the one-coin and contact potentials.

They also restate the invariants of the contact potential. -/
structure SmallRouteSigner {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature)) :
    Prop where
  /-- The game makes only short queries. -/
  short : ∀ (adversary : Adversary) (q : ℕ) (parameter : PublicParameter) (data : PublicData),
    OnlyShort (erase (trace (richProgramWith sign (internalize adversary) q parameter data)))
  /-- A win of the stopped world gives the refined bad event. -/
  win : 0 < keptHeight topLayer → ∀ (adversary : Adversary) (q : ℕ), q < 2 ^ 256 →
    WinImpliesBadA sign adversary q
  /-- From a prepared cache, each honest read is unparsed, and cached or a message digest. -/
  reads : ∀ (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
      (remaining : RemainingOutputs) (steps : Message → Randomness)
      (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec),
    prepared ∈ support (preparation parameterOutput fixed highs remaining) → ∀ message,
      HonestOkFrom ForsSigner.IsMsgInput prepared.2 (sampleModel parameterOutput highs)
        (sign (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps) message)
  /-- Given the failing set of the finishing step, a fresh signing call pays the one-coin potential.

  The targeting leaves the message-digest inputs of the signer alone. -/
  oneCoin : ∀ (tg : Targeting HashInput HashOutput Coordinate)
      (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
      (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
      (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot Lmax : ℕ),
    (∀ p call, model.parse (pblk parameter data p call) = none) →
    (∀ p call, tg.kind (pblk parameter data p call) = .none) →
    (∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail) →
    w ≤ 1 →
    SignPaysO parameter data w b0 Fail Qtot Lmax tg initial model (sign parameter data)
  /-- Given the failing set of the finishing step, a fresh signing call pays the contact potential.

  The targeting leaves every message-digest input alone. -/
  contact : ∀ (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞)
      (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot Lmax : ℕ)
      (model : HiddenRows.Model HashInput HashOutput Address Coordinate),
    model.parse = HiddenGraph.parse K.p (candidateActive K.p) →
    model.incoming = Address.inputCoordinate → model.outgoing = Address.outputCoordinate →
    (∀ p call, model.parse (pblk K.p data p call) = none) →
    (∀ x, IsMsgInput x → K.tg.kind x = .none) →
    (∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail) →
    wbar ≤ 1 →
    SignPaysF K data Qtot model (sign K.p data) (psiF K data wbar κ Fail Lmax)
  /-- A signing call on a fresh message keeps the invariants of the contact potential. -/
  inv : ∀ (K : Ctx) (data : PublicData) (Qtot : ℕ)
      (model : HiddenRows.Model HashInput HashOutput Address Coordinate),
    model.parse = HiddenGraph.parse K.p (candidateActive K.p) →
    model.incoming = Address.inputCoordinate →
    (∀ p call, model.parse (pblk K.p data p call) = none) →
    SignInvF K data Qtot model (sign K.p data)

/-- The counted signer satisfies the laws of the small-budget route. -/
theorem smallRouteSigner_signCostSource : SmallRouteSigner signCostSource where
  short := onlyShort_richProgram
  win := win_implies_badA
  reads _ _ _ _ _ _ _ _ := honestOkFrom_of_isEmpty _ _ _
  oneCoin tg initial model parameter data w b0 Fail Qtot Lmax hparse hkind hfail hw L m hm next h :=
    goodO_sign tg initial model parameter data w b0 Fail Qtot m Lmax hparse hkind hfail hw L hm
      next h
  contact K data wbar κ Fail Qtot Lmax model hMp hMi hMo hparse hmsg hfail hw :=
    psiF_sign K data wbar κ Fail Qtot model hMp hMi hMo hparse hmsg hfail hw Lmax
  inv _ _ _ _ hMp hMi hparse := signInvF_sign hMp hMi hparse

end SphincsSecurity.Security.ForsPotential
