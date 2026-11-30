module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Game
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.NoRepeat
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoin

/-!
# The one-coin potential through an adversary that never repeats a message

The adversary never requests a signature on the same message twice.

This module carries the one-coin potential of the FORS layer through such an adversary.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
    SphincsSecurity.Base.Domination

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


section Induction

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem goodO_finish {H : Type} [HonestReads H HashInput]
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (forgery : Forgery) :
    GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L
        (finishGame (H := H) parameter data L forgery) := by
  unfold finishGame
  exact goodO_liftHash parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind
      hfair hQ L _ _
    fun v => goodO_pure parameter data wbar b0 Fail Qtot Lmax tg initial model hfair.le_one L
        forgery v

/-- The one-coin potential holds for an adversary that never repeats a message, against any signer.

Each signing call on an unsigned message, followed by paid continuations, must be paid. -/
theorem goodO_advProgWith {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : ∀ (L : QueryLog SigningSpec) m, MsgLive L m →
      ∀ next : Option Signature → OracleComp (CostSpec H) HiddenBridge.Outcome,
        (∀ r, GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩])
          (next r)) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L (sign m >>= next))
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L
            (advProgWith parameter data sign M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L _
      rw [advProgWith_pure]
      exact goodO_finish parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind
          hfair hQ L forgery
  | query_bind input next ih =>
      intro L hnr
      rcases input with (draw | bytes) | message
      · rw [advProgWith_draw]
        exact goodO_draw parameter data wbar b0 Fail Qtot Lmax tg initial model L draw _ fun v =>
            ih v L (hnr v)
      · rw [advProgWith_hash]
        exact goodO_ordinary parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest
            hkind hfair hQ L bytes _ fun v => ih v L (hnr v)
      · rw [advProgWith_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine hsign L message hm _ fun r => ih r _ ?_
        rw [List.map_append]
        exact hrest r

/-- The one-coin potential holds for an adversary that never repeats a message. -/
theorem goodO_advProg (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L
            (advProg parameter data M L) :=
  goodO_advProgWith parameter data wbar b0 Fail Qtot Lmax tg initial model _
    (fun L m hm _ h => goodO_sign tg initial model parameter data wbar b0 Fail Qtot m Lmax hparse
      hkind hfail hfair.le_one L hm _ h)
    hparse hdigest hkind hfair hQ

end Induction

end SphincsSecurity.Security.ForsPotential
