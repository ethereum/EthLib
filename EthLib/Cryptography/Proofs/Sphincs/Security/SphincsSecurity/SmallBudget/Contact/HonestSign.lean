module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.Contact.Bound
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Coupling

/-!
# The contact bound with the honest signer

The honest signer runs the counted signer with free hash reads, so it spends no budget.

Each honest run projects onto a counted run at a budget that the counted signer cannot exhaust.

So the honest signer pays the contact potential and keeps the invariants of the lazy run.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenBridge PotentialA

section HonestSign

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

include hMp hMi hMo in
/-- The contact potential pays an honest signing call on a fresh message. -/
theorem psiF_honestSign (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : wbar ≤ 1) (Lmax : ℕ) :
    SignPaysF K data Qtot model (honestSignCostSource K.p data) (psiF K data wbar κ Fail Lmax) := by
  intro budget s P Ms L d R hB m hm
  -- the bound after the call reads only the result, the reveals and the state
  set G : (Option (Option Signature) × List Coordinate) × State → ℝ≥0∞ := fun p =>
    p.1.1.elim 0 (fun r => psiF K data wbar κ Fail Lmax p.2 (newPairs K.p data m s p.2 ++ P)
      (addMsg Ms m) (L ++ [⟨m, r⟩]) (discAfter K.p data m s d ((p.1.1, p.1.2, [], []), p.2))
      (R ++ p.1.2) budget) with hG
  have hGproj : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
      G (runProj o1) = o1.1.1.elim 0 (fun r => psiF K data wbar κ Fail Lmax o1.2
        (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
        (discAfter K.p data m s d o1) (R ++ o1.1.2.1) budget) := fun o1 => by
    simp only [hG, runProj,
      discAfter_congr (out := ((o1.1.1, o1.1.2.1, [], []), o1.2)) (out' := o1) rfl rfl]
  -- the honest run agrees with a counted run at a budget that the counted signer cannot exhaust
  obtain ⟨B, hsum, hsupp⟩ := honestSignCostSource_coupled K.tg K.initial model K.p data m
  calc _ = ∑' o1, Pr{let x ← (interp K.tg K.initial model (honestSignCostSource K.p data m)
          budget s)}[x = o1] * G (runProj o1) := by
        refine tsum_congr fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp K.tg K.initial model (honestSignCostSource K.p data m)
          budget s)
        · -- an honest run spends no budget
          rw [hGproj, (hsupp budget s o1 ho1).1]
          simp [traceCost]
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSource K.p data m) B s}[x = o1] *
          G (runProj o1) := hsum budget s G
    _ ≤ _ := by
        simp only [hGproj]
        exact psiF_sign_at K data wbar κ Fail Qtot model hMp hMi hMo hparse hmsg hfail hw Lmax B
          budget (fun _ => budget) (fun _ => le_rfl) hB m hm

variable {K data Qtot model} in
include hMp hMi in
/-- The honest signer keeps the invariants. -/
theorem signInvF_honestSign (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) :
    SignInvF K data Qtot model (honestSignCostSource K.p data) := by
  intro budget s P Ms L d R hB m hm o1 ho1 r hres
  -- the honest run agrees with a counted run at a budget it cannot exhaust, spending none
  obtain ⟨B, -, hsupp⟩ := honestSignCostSource_coupled K.tg K.initial model K.p data m
  obtain ⟨htr, o1', ho1', hpr⟩ := hsupp budget s o1 ho1
  have h11 : o1'.1.1 = o1.1.1 := congrArg (fun p => p.1.1) hpr
  have h121 : o1'.1.2.1 = o1.1.2.1 := congrArg (fun p => p.1.2) hpr
  have h2 : o1'.2 = o1.2 := congrArg (fun p => p.2) hpr
  -- the count of the other live messages is kept, at the unchanged budget
  have hC := countInvL_sign K.tg K.initial model Qtot r hB.count o1' ho1'
  have hbud : budget - traceCost o1.1.2.2.1 = budget := by
    rw [htr]
    simp [traceCost]
  rw [hbud]
  have hF := binvF_sign_of_countInvL hMp hMi hparse m B hB.inv hB.pinv hB.minv hB.dinv hB.gc
    hB.rinv o1' ho1' r (h11.trans hres) hC
  rwa [h2, h121, discAfter_congr h11 h2] at hF

include hMp hMi hMo in
/-- The contact bound against the honest signer, for an adversary that never repeats a message. -/
theorem a4F_boundWith_honestSignCostSource
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (total : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : total ≤ Cmax)
    {payB : ℝ≥0∞} (hκ : ν ≤ payB + κ * ν)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model
                 (advProgWith K.p data (honestSignCostSource K.p data) M []) total
                 (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) +
        κ * ν * ∑ j ∈ Finset.range total, ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) +
          signatureLimit * failMass Fail) + lam Lmax 0 total) +
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
          expCount K model (IsFleafIn K.p)
            (advProgWith K.p data (honestSignCostSource K.p data) M []) total
              (DebtState.start K.initial known) :=
  a4F_boundWith K data wbar κ Fail model hMp hMi hMo _ hparse hmsg hclean total hfair hQ
    (psiF_honestSign K data wbar κ Fail total model hMp hMi hMo hparse hmsg hfail hfair.le_one Lmax)
    (signInvF_honestSign hMp hMi hparse) hκ M hnr known hinv

end HonestSign

end SphincsSecurity.Security.ForsPotential
