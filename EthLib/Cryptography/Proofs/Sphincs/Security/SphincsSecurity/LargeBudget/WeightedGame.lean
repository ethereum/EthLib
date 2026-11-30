module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoinGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedSign
public import
  EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedPotential

/-!
# The weighted one-coin potential through the game

A signing call on a fresh message pays the weighted potential when its runs match counted runs.

Each run must agree with a counted run on its result, reveals and state.

When the adversary never repeats a message, the weighted potential holds for the whole game.

It holds against any signer that pays.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open SphincsSecurity.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  SphincsSecurity.Base.Domination

attribute [local instance] Classical.propDecidable

section SignW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A signing call on a fresh message, followed by paid continuations, is paid, weighted.

Its runs must match counted runs. -/
theorem goodW_signWith {H : Type} [HonestReads H HashInput] (m : Message)
    (sign : OracleComp (CostSpec H) (Option Signature))
    (hsign : MatchesCounted tg initial model parameter data m sign)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (L : QueryLog SigningSpec)
    -- the message has no signing request yet
    (hm : MsgLive L m)
    (next : Option Signature → OracleComp (CostSpec H) HiddenBridge.Outcome)
    (h : ∀ r, GoodW parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (sign >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  set run := interp tg initial model sign budget s with hrun
  set ℓ := (livePairs L P).length with hℓ
  set cont : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 fun r => wflag tg initial model (next r)
        (budget - traceCost o1.1.2.2.1) o1.2 with hcont
  set canonR : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    if Realized tg initial s ∨ signatureLimit ≤ L.length then 0
    else canonO parameter data w b0 Fail m s P Ms L d
        (signatureLimit - (L.length + 1)) budget o1 with hcanonR
  -- the bound of an outcome reads only its result and its state
  have hproj : ∀ o1 : Run HashInput Coordinate (Option Signature) × State,
      canonR o1 = canonR ((o1.1.1, [], [], []), o1.2) := fun o1 => by
    simp only [hcanonR, canonO_congr (out := o1) (out' := ((o1.1.1, [], [], []), o1.2)) rfl rfl]
  have hpoint : ∀ o1 ∈ support run,
      ∑' out, Pr{let x ← interpThen tg initial model next budget o1}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ budget) + b0 * cont o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none tg initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        have h0 : finalValue parameter data tg initial R
            ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) = 0 := rfl
        rw [h0, mul_zero]
        exact bot_le
    | some r =>
        rw [interpThen_some tg initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        -- the outcome agrees with an outcome of a counted run
        obtain ⟨signBudget, o1', ho1', h11, h121, h2⟩ := hsign.point budget s o1 ho1
        have hres' : o1'.1.1 = some r := h11.trans hres
        obtain ⟨hprep', hP', hM', hD', -⟩ := sign_paramsS tg initial model Fail hparse (hfail m)
          signBudget s P Ms d R hprep hP hM hD o1' ho1' r hres'
        rw [h2] at hprep' hP' hM'
        rw [h121, discAfter_congr h11 h2] at hD'
        have hCs := countInvL_sign tg initial model Qtot r hC o1' ho1'
        rw [h2] at hCs
        have hC' : CountInvL parameter data Qtot (L ++ [⟨m, r⟩]) o1.2
            (budget - traceCost o1.1.2.2.1) := hCs.mono (Nat.sub_le _ _)
        have hIH := h r (budget - traceCost o1.1.2.2.1) o1.2 _ _ _ _ hprep' hP' hM' hD' hC'
        have hpot := sign_pointO tg initial model parameter data w b0 Fail m hparse (hfail m) hw
          signBudget budget s P Ms L d R hprep hP hM hD o1' ho1' r hres'
          (Nat.sub_le budget (traceCost o1.1.2.2.1))
        rw [h2, discAfter_congr h11 h2, canonO_congr h11 h2] at hpot
        simp only [finalValue_interpThen_append]
        refine le_trans hIH (add_le_add (mul_le_mul' le_rfl ?_) ?_)
        · unfold potO
          exact add_le_add hpot (lam_mono livePairs_append_sign_length_le (Nat.sub_le _ _))
        · simp only [hcont, hres, Option.elim, le_refl]
  have hflag : ∑' o1, Pr{let x ← run}[x = o1] * cont o1 ≤
      wflag tg initial model (sign >>= next) budget s := by
    rw [wflag_bind]
    exact le_add_self
  -- the weighted mean bound of a counted run
  have hcanon : ∑' o1, Pr{let x ← run}[x = o1] * (weight tg initial o1.2 * canonR o1) ≤
      weight tg initial s * (if Realized tg initial s ∨ signatureLimit < L.length then 0
        else coreO parameter data w b0 Fail s P Ms L d (signatureLimit - L.length) budget) := by
    obtain ⟨signBudget, hsb⟩ :=
      hsign.mean budget s fun x => weight tg initial x.2 * canonR ((x.1, [], [], []), x.2)
    set crun := interp tg initial model (signCostSource parameter data m) signBudget s with hcrun
    calc _ = ∑' o1, Pr{let x ← run}[x = o1] *
            (weight tg initial o1.2 * canonR ((o1.1.1, [], [], []), o1.2)) :=
          tsum_congr fun o1 => by rw [hproj o1]
      _ ≤ ∑' o1, Pr{let x ← crun}[x = o1] *
            (weight tg initial o1.2 * canonR ((o1.1.1, [], [], []), o1.2)) := hsb
      _ = ∑' o1, Pr{let x ← crun}[x = o1] * (weight tg initial o1.2 * canonR o1) :=
          tsum_congr fun o1 => by rw [hproj o1]
      _ ≤ _ := sign_expectW tg initial model parameter data w b0 Fail m hparse hkind signBudget
          budget s P Ms L hm d hP hM
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← run}[x = o1] *
        (weight tg initial o1.2 * (canonR o1 + lam Lmax ℓ budget) + b0 * cont o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support run
        · exact mul_le_mul_right (hpoint o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← run}[x = o1] * (weight tg initial o1.2 * canonR o1) +
          ∑' o1, Pr{let x ← run}[x = o1] * (weight tg initial o1.2 * lam Lmax ℓ budget) +
          b0 * ∑' o1, Pr{let x ← run}[x = o1] * cont o1 := by
        simp only [mul_add, tsum_add, mul_left_comm _ b0, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        unfold potO
        rw [mul_add]
        exact add_le_add (add_le_add hcanon
          (interp_weight_constW tg initial model (s := s) sign budget _)) (mul_le_mul_right hflag _)

/-- A signing call on a fresh message, followed by paid continuations, is paid, weighted. -/
theorem goodW_sign (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (hw : w ≤ 1) (m : Message) (L : QueryLog SigningSpec) (hm : MsgLive L m)
    (next : Option Signature → OracleComp CostSpec HiddenBridge.Outcome)
    (h : ∀ r, GoodW parameter data w b0 Fail Qtot Lmax tg initial model (L ++ [⟨m, r⟩]) (next r)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
        (signCostSource parameter data m >>= next) :=
  goodW_signWith parameter data w b0 Fail Qtot Lmax tg initial model m _
    (matchesCounted_signCostSource tg initial model parameter data m) hparse hkind hfail hw L hm
    next h

end SignW

section InductionW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The verification of the forgery is paid, weighted. -/
theorem goodW_finish {H : Type} [HonestReads H HashInput]
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (forgery : Forgery) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
        (finishGame (H := H) parameter data L forgery) := by
  unfold finishGame
  exact goodW_liftHash parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest
      hfair hQ L _ _
    fun v => goodW_pure parameter data w b0 Fail Qtot Lmax tg initial model hfair.le_one L forgery v

/-- A signing call on a fresh message, followed by paid continuations, is paid, weighted. -/
abbrev SignPaysW {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) : Prop :=
  SignPays (GoodW parameter data w b0 Fail Qtot Lmax tg initial model) sign

/-- The weighted one-coin potential holds for an adversary that never repeats a message.

It holds against any signer whose calls on fresh messages are paid. -/
theorem goodW_advProgWith {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : SignPaysW parameter data w b0 Fail Qtot Lmax tg initial model sign)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
            (advProgWith parameter data sign M L) :=
  advProgWith_good parameter data hsign
    (goodW_finish parameter data w b0 Fail Qtot Lmax tg initial model hparse hdigest hkind hfair
      hQ)
    (goodW_draw parameter data w b0 Fail Qtot Lmax tg initial model)
    (goodW_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest
      hfair hQ)

end InductionW

end SphincsSecurity.Security.ForsPotential
