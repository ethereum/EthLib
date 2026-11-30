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


section Generic

variable (parameter : PublicParameter) (data : PublicData)

/-- A signing call on a fresh message, followed by continuations with the property, has it. -/
def SignPays {H : Type} [HonestReads H HashInput]
    (Good : QueryLog SigningSpec → OracleComp (CostSpec H) HiddenBridge.Outcome → Prop)
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) : Prop :=
  ∀ (L : QueryLog SigningSpec) m, MsgLive L m →
    ∀ next : Option Signature → OracleComp (CostSpec H) HiddenBridge.Outcome,
      (∀ r, Good (L ++ [⟨m, r⟩]) (next r)) → Good L (sign m >>= next)

/-- A property of programs holds for an adversary that never repeats a message, against a signer.

The signer's calls on fresh messages must keep the property. -/
theorem advProgWith_good {H : Type} [HonestReads H HashInput]
    {Good : QueryLog SigningSpec → OracleComp (CostSpec H) HiddenBridge.Outcome → Prop}
    {sign : Message → OracleComp (CostSpec H) (Option Signature)} (hsign : SignPays Good sign)
    -- the verification of the forgery has the property
    (hfinish : ∀ L forgery, Good L (finishGame parameter data L forgery))
    -- a draw followed by continuations with the property has it
    (hdraw : ∀ L (draw : ℕ) (next : Fin (draw + 1) → OracleComp (CostSpec H) HiddenBridge.Outcome),
      (∀ v, Good L (next v)) → Good L (liftM ((CostSpec H).query (.inl (.inl draw))) >>= next))
    -- an ordinary hash query followed by continuations with the property has it
    (hhash : ∀ L (x : HashInput) (next : HashOutput → OracleComp (CostSpec H) HiddenBridge.Outcome),
      (∀ v, Good L (next v)) →
        Good L (liftM ((CostSpec H).query (.inl (.inr (.inl x)))) >>= next)) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) → Good L (advProgWith parameter data sign M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L _
      rw [advProgWith_pure]
      exact hfinish L forgery
  | query_bind input next ih =>
      intro L hnr
      rcases input with (draw | bytes) | message
      · rw [advProgWith_draw]
        exact hdraw L draw _ fun v => ih v L (hnr v)
      · rw [advProgWith_hash]
        exact hhash L bytes _ fun v => ih v L (hnr v)
      · rw [advProgWith_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : MsgLive L message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine hsign L message hm _ fun r => ih r _ ?_
        rw [List.map_append]
        exact hrest r

end Generic

section Induction

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The verification of the forgery is paid. -/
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

/-- A signing call on a fresh message, followed by paid continuations, is paid. -/
abbrev SignPaysO {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) : Prop :=
  SignPays (GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model) sign

/-- The one-coin potential holds for an adversary that never repeats a message, against any signer.

Each signing call on a fresh message, followed by paid continuations, must be paid. -/
theorem goodO_advProgWith {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : SignPaysO parameter data wbar b0 Fail Qtot Lmax tg initial model sign)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodO parameter data wbar b0 Fail Qtot Lmax tg initial model L
            (advProgWith parameter data sign M L) :=
  advProgWith_good parameter data hsign
    (goodO_finish parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair
      hQ)
    (goodO_draw parameter data wbar b0 Fail Qtot Lmax tg initial model)
    (goodO_ordinary parameter data wbar b0 Fail Qtot Lmax tg initial model hparse hdigest hkind
      hfair hQ)

end Induction

end SphincsSecurity.Security.ForsPotential
