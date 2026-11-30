module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Coupling
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedGame

/-!
# The weighted one-coin potential with the honest signer

The honest signer runs the counted signer with free hash reads.

Each honest run projects onto a counted run, so the weighted signing bounds hold for it.

So an honest signing call on a fresh message pays the weighted one-coin potential.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open SphincsSecurity.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  SphincsSecurity.Base.Domination

attribute [local instance] Classical.propDecidable

section HonestSignW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- An honest signing call on a new message, followed by paid continuations, is paid, weighted. -/
theorem goodW_honestSign (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp HonestCostSpec HiddenBridge.Outcome)
    (h : ∀ r, GoodW parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
        (honestSignCostSource parameter data m >>= next) :=
  goodW_signWith parameter data w b0 Fail Qtot Lmax tg initial model m _
    (matchesCounted_honestSignCostSource tg initial model parameter data m) hparse hkind hfail hw L
    hm next h

end HonestSignW

end SphincsSecurity.Security.ForsPotential
