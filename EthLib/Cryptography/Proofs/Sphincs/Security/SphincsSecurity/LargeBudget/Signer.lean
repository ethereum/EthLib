module

public import
  EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.RouteSigner

/-!
# What the large-budget route needs of a signer

The large-budget route bounds the game against a signer through four laws of that signer.

Two of them are the laws that both routes need.

The counted signer satisfies all four.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenReveal
open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

/-- The laws of a signer that the large-budget route needs.

The last one restates the step of the weighted one-coin potential for one signing call. -/
structure LargeRouteSigner {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature)) :
    Prop extends RouteSigner sign where
  /-- A win of the stopped world gives a hit or a FORS cover. -/
  win : 0 < keptHeight topLayer → ∀ (adversary : Adversary) (q : ℕ), q < 2 ^ 256 →
    WinImpliesBad sign adversary q
  /-- Given the failing set of the finishing step, a fresh signing call pays the weighted potential.

  The targeting and the model leave the message-digest inputs of the signer alone.

  The survival weight is at most one. -/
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
    SignPaysW parameter data w b0 Fail Qtot Lmax tg initial model (sign parameter data)

/-- The counted signer satisfies the laws of the large-budget route. -/
theorem largeRouteSigner_signCostSource : LargeRouteSigner signCostSource where
  toRouteSigner := routeSigner_signCostSource
  win := win_implies_bad
  oneCoin tg initial model parameter data w b0 Fail Qtot Lmax hparse hkind hfail hw L m hm next h :=
    goodW_sign parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hfail hw m L hm
      next h

end SphincsSecurity.Security.ForsPotential
