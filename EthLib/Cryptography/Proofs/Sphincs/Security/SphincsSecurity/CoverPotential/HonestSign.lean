module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoinGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.HonestCoupling

/-!
# The one-coin potential with the honest signer

The honest signer runs the counted signer with free hash reads.

Each honest run projects onto a counted run, so the counted signing bounds hold for it.

The one-coin potential therefore holds against the honest signer.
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
        (honestSignCostSource parameter data m >>= next) := by
  have hsignEq := honestSignCostSource_eq_simulateQ_toHonest parameter data m
  -- the honest run agrees with a counted run at a budget that the counted signer cannot exhaust
  obtain ⟨B, hB⟩ := exists_costAtMost (signCostSource parameter data m)
  refine goodO_signWith tg initial model parameter data w b0 Fail Qtot m Lmax _
    (fun budget s o1 ho1 => ?_) (fun budget s G => ⟨B, ?_⟩) hparse hkind hfail hw L hm next h
  · rw [hsignEq] at ho1
    obtain ⟨o1', ho1', hpr⟩ := mem_support_interp_toHonest tg initial model _ B hB budget s o1 ho1
    exact ⟨B, o1', ho1', congrArg (fun p => p.1.1) hpr, congrArg (fun p => p.1.2) hpr,
      congrArg (fun p => p.2) hpr⟩
  · rw [hsignEq]
    exact le_of_eq (tsum_interp_toHonest tg initial model _ B hB (fun p => G (p.1.1, p.2)) budget s)

end HonestSign

section HonestInduction

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The one-coin potential holds against the honest signer.

The adversary never repeats a message. -/
theorem goodO_advProgWith_honestSignCostSource
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L
            (advProgWith parameter data (honestSignCostSource parameter data) M L) :=
  goodO_advProgWith parameter data wbar b0 Fail Qtot Lmax tg initial model _
    (fun L m hm _ h => goodO_honestSign tg initial model parameter data wbar b0 Fail Qtot m Lmax
      hparse hkind hfail hfair.le_one L hm _ h)
    hparse hdigest hkind hfair hQ

end HonestInduction

end SphincsSecurity.Security.ForsPotential
