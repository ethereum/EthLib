module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoinGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Coupling

/-!
# The one-coin potential with the honest signer

The honest signer runs the counted signer with free hash reads.

Each honest run projects onto a counted run, so the counted signing bounds hold for it.

So an honest signing call on a fresh message pays the one-coin potential.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open SphincsSecurity.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  SphincsSecurity.Base.Domination

attribute [local instance] Classical.propDecidable

section HonestSign

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
      (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot : ℕ) (m : Message)

/-- An honest signing call, followed by paid continuations, is paid.

The message has no signing request yet. -/
theorem goodO_honestSign (Lmax : ℕ)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp HonestCostSpec HiddenBridge.Outcome)
    (h : ∀ r, GoodO parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L
        (honestSignCostSource parameter data m >>= next) :=
  goodO_signWith tg initial model parameter data w b0 Fail Qtot m Lmax _
    (matchesCounted_honestSignCostSource tg initial model parameter data m) hparse hkind hfail hw L
    hm next h

end HonestSign

end SphincsSecurity.Security.ForsPotential
