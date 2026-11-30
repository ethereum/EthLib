module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoinGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.HonestCoupling

/-!
# The one-coin potential with the honest signer

The honest signer is the honest form of the counted signer, so the counted signing bounds transfer.

So the one-coin potential holds against the honest signer too.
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

/-- An honest signing call on a new message, followed by paid continuations, is paid. -/
theorem goodO_honestSign (Lmax : ℕ)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp (CostSpec (HonestInput HashInput))
      HiddenBridge.Outcome)
    (h : ∀ r, GoodO parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodO parameter data w b0 Fail Qtot Lmax tg initial model L
        (honestSignCostSource parameter data m >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have hsignEq := honestSignCostSource_eq_simulateQ_toHonest parameter data m
  obtain ⟨B, hB⟩ := exists_costAtMost (signCostSource parameter data m)
  have hC0 := countInv_card parameter data s B
  set run := interp tg initial model (honestSignCostSource parameter data m) budget s with hrun
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => expectedFlagged tg initial model (next r)
        (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d
        (signatureLimit - (L.length + 1)) budget o1 with hcanonR
  -- the bound of an outcome reads only its result and its state
  have hproj : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
      canonR o1 = canonR ((o1.1.1, o1.1.2.1, [], []), o1.2) := fun o1 => by
    simp only [hcanonR, canonO_congr (out := o1) (out' := ((o1.1.1, o1.1.2.1, [], []), o1.2))
      rfl rfl]
  have hpoint : ∀ o1 ∈ support run,
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          finalValue parameter data tg initial R out ≤
        canonR o1 + lam Lmax ℓ budget + b0 * cont o1 := by
    intro o1 ho1
    rw [hrun, hsignEq] at ho1
    -- the honest run spends no budget
    obtain ⟨htr, -⟩ := interp_toHonest_trace_eq_nil tg initial model _ budget s o1 ho1
    have hbud : budget - traceCost o1.1.2.2.1 = budget := by rw [htr]; simp [traceCost]
    -- it agrees with a counted run at a budget that the counted signer fits
    obtain ⟨o1', ho1', hpr⟩ := mem_support_interp_toHonest tg initial model _ B hB budget s o1 ho1
    have h11 : o1'.1.1 = o1.1.1 := congrArg (fun p => p.1.1) hpr
    have h121 : o1'.1.2.1 = o1.1.2.1 := congrArg (fun p => p.1.2) hpr
    have h2 : o1'.2 = o1.2 := congrArg (fun p => p.2) hpr
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        exact bot_le
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres,
          OracleComp.tsum_prEvent_map_mul, hbud]
        have hres' : o1'.1.1 = some r := h11.trans hres
        have hdisc : discAfter parameter data m s d o1' = discAfter parameter data m s d o1 :=
          discAfter_congr h11 h2
        obtain ⟨hprep', hP', hM', hD', -, -⟩ := sign_paramsS tg initial model Fail _ hparse
          (hfail m) B s P Ms d R hprep hP hM hD hC0 o1' ho1' r hres'
        rw [h2] at hprep' hP' hM'
        rw [h121, hdisc] at hD'
        have hC' : CountInvL parameter data Qtot (L ++ [⟨m, r⟩]) o1.2 budget :=
          h2 ▸ countInvL_sign tg initial model Qtot r hC o1' ho1'
        have hIH := h r budget o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO tg initial model parameter data w b0 Fail _ m hparse (hfail m) hw
          B budget s P Ms L d R hprep hP hM hD hC0 o1' ho1' r hres' (le_refl budget)
        rw [h2, hdisc, canonO_congr h11 h2] at hpot
        have hlam : lam Lmax (livePairs (L ++ [⟨m, r⟩])
            (newPairs parameter data m s o1.2 ++ P)).length budget ≤ lam Lmax ℓ budget := by
          refine lam_mono ?_ le_rfl
          unfold livePairs
          rw [List.filter_append]
          have hnew : (newPairs parameter data m s o1.2).filter
              (fun q => decide (MsgLive (L ++ [⟨m, r⟩]) q.1)) = [] := by
            refine List.filter_eq_nil_iff.2 fun q hq => ?_
            obtain ⟨hqm, _, _⟩ := (mem_newPairs parameter data m s).1 hq
            simp only [decide_eq_true_eq, msgLive_append, not_and, not_not]
            exact fun _ => hqm
          rw [hnew, List.nil_append]
          refine (List.Sublist.length_le ?_)
          refine List.monotone_filter_right _ fun q hq => ?_
          simp only [decide_eq_true_eq, msgLive_append] at hq ⊢
          exact hq.1
        have heq : ∀ o2 : Run HashInput Coordinate HiddenBridge.Outcome × State,
            finalValue parameter data tg initial R
              ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2),
                  o2.2) =
            finalValue parameter data tg initial (R ++ o1.1.2.1) o2 := by
          intro o2
          unfold finalValue
          simp only [List.append_assoc]
        simp only [heq]
        refine le_trans hIH (add_le_add ?_ ?_)
        · unfold potO
          exact add_le_add hpot hlam
        · simp only [hcont, hres, Option.elim, hbud, le_refl]
  have hflag : ∑' o1, Pr{let x ← run}[x = o1] * cont o1 ≤
      expectedFlagged tg initial model (honestSignCostSource parameter data m >>= next) budget
        s := by
    unfold expectedFlagged
    rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
    refine tsum_le_tsum fun o1 => mul_le_mul_right ?_ _
    cases hres : o1.1.1 with
    | none => simp only [hcont, hres, Option.elim]; exact bot_le
    | some r =>
        simp only [hcont, hres, Option.elim]
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        unfold expectedFlagged
        refine tsum_le_tsum fun o2 => mul_le_mul_right ?_ _
        simp only [flaggedCount_append, Nat.cast_add]
        exact le_add_self
  -- the mean bound of the counted run transfers to the honest run
  have hcanon : ∑' o1, Pr{let x ← run}[x = o1] * canonR o1 ≤
      if Realized tg initial s ∨ signatureLimit < L.length then 0
      else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget := by
    calc _ = ∑' o1, Pr{let x ← (interp tg initial model
              (simulateQ toHonest (signCostSource parameter data m)) budget s)}[x = o1] *
            canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2) := by
          rw [hrun, hsignEq]
          exact tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x =
              o1] * canonR (((runProj o1).1.1, (runProj o1).1.2, [], []), (runProj o1).2) :=
          tsum_interp_toHonest tg initial model _ B hB
            (fun p => canonR ((p.1.1, p.1.2, [], []), p.2)) budget s
      _ = ∑' o1, Pr{let x ← interp tg initial model (signCostSource parameter data m) B s}[x =
              o1] * canonR o1 :=
          tsum_congr fun o1 => by rw [hproj o1]; rfl
      _ ≤ _ := sign_expectO tg initial model parameter data w b0 Fail m hparse hkind B budget s P
          Ms L hm d hM (pairInv_of_pinv hP m)
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] *
         (canonR o1 + lam Lmax ℓ budget + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support run
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← run}[x = o1] * canonR o1 +
          (∑' o1, Pr{let x ← run}[x = o1]) * lam Lmax ℓ budget +
          b0 * ∑' o1, Pr{let x ← run}[x = o1] * cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_right]
    _ ≤ _ := by
        unfold potO
        exact add_le_add (add_le_add hcanon
            (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _))) (mul_le_mul_right hflag _)

end HonestSign

section HonestInduction

variable (parameter : PublicParameter) (data : PublicData) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The one-coin potential holds for an adversary that never repeats a message, signer honest. -/
theorem goodO_honestAdvProg (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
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
