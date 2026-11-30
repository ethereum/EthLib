module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedScan
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.OneCoin

/-!
# The one-coin potential weighted by the survival weight

A program is paid, weighted, when the weighted potential and payments bound `w_end` times its value.

A new pair of a message and a randomizer costs the baseline times the current weight.

Ordinary queries do not raise `w * pot` in expectation.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open SphincsSecurity.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  SphincsSecurity.Base.Domination

set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable


/-! ### Weighted paid programs -/

section GoodW

variable (parameter : PublicParameter) (data : PublicData) (w b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (Qtot Lmax : ℕ) {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  {H : Type} [HonestReads H HashInput]

/-- A program that pays for its final value times the final survival weight.

The weighted potential and the weighted baseline payments make that payment. -/
def GoodW (L : QueryLog SigningSpec) (prog : OracleComp (CostSpec H) HiddenBridge.Outcome) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View)
      (R : List Coordinate),
    Prepared initial s → PInv parameter data s P → MInv parameter data s Ms → DInv R d →
      CountInvL parameter data Qtot L s budget →
      ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
        weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * wflag tg initial model prog budget s

/-- The weighted final value is at most the initial weight in the mean. -/
theorem finalW_le (prog : OracleComp (CostSpec H) HiddenBridge.Outcome) (budget : ℕ) (s : State)
    (R : List Coordinate) :
    ∑' out, Pr{let x ← interp tg initial model prog budget s}[x = out] *
        (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
            weight tg initial s := by
  refine le_trans (interp_weight_mul_leW tg initial model prog budget s _ 1 fun out _ => ?_)
      (mul_one _).le
  unfold finalValue
  cases out.1.1 with
  | none => exact zero_le_one
  | some outcome =>
      simp only [Option.elim]
      split_ifs
      · exact le_rfl
      · exact zero_le_one

theorem goodW_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp (CostSpec H) HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM ((CostSpec H).query (.inl (.inl draw))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have hw : wflag tg initial model (liftM ((CostSpec H).query (.inl (.inl draw))) >>= next) budget
      s =
      ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        wflag tg initial model (next v) budget s := by
    rw [wflag_query_bind]
    refine (ite_eq_left (Nat.zero_le budget)).trans ?_
    change ∑' r, Pr{let x ← (fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)}[x =
        r] *
      (0 + wflag tg initial model (next r.1) (budget - 0) r.2) = _
    rw [OracleComp.tsum_prEvent_map_mul]
    simp only [zero_add, Nat.sub_zero]
  rw [hw, interp_draw, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * wflag tg initial model (next v) budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hprep hP hM hD hC) _
    _ ≤ _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) (le_of_eq ?_)
        simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

theorem finalValueW_ordinary (R : List Coordinate) (x : HashInput)
    (next : HashOutput → OracleComp (CostSpec H) HiddenBridge.Outcome) (budget : ℕ)
    (hb : 1 ≤ budget)
    (s : State) :
    ∑' out, Pr{let y ← interp tg initial model
                 (liftM ((CostSpec H).query (.inl (.inr (.inl x)))) >>= next) budget s}[y = out] *
        (weight tg initial out.2 * finalValue parameter data tg initial R out) =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        ∑' out, Pr{let x ← interp tg initial model (next r.1) (budget - 1) r.2}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) := by
  rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
  simp only [OracleComp.tsum_prEvent_map_mul]
  rfl

theorem wflag_ordinary (x : HashInput) (next : HashOutput →
    OracleComp (CostSpec H) HiddenBridge.Outcome)
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) :
    wflag tg initial model (liftM ((CostSpec H).query (.inl (.inr (.inl x)))) >>= next) budget s =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        (wpays (H := H) tg initial s (.inl (.inr (.inl x))) +
          wflag tg initial model (next r.1) (budget - 1) r.2) := by
  rw [wflag_query_bind, costStep_ordinary]
  exact ite_eq_left hb

/-- The potential part of a new pair, when the coin pays the rate of its message. -/
theorem new_pair_core (hw : w ≤ 1) (L : QueryLog SigningSpec)
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) (P : List Pair) (Ms : List Message)
    (d : Multiset View)
    (hP : PInv parameter data s P) (hM : MInv parameter data s Ms) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (hrate : MsgLive L p.1 → Rate parameter data w s p.1) :
    pairE (fun u => potO parameter data w b0 Fail tg initial Lmax (withPair parameter data s p u)
        (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1)) ≤
      potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
        b0 * (if Realized tg initial s then 0 else 1) := by
  set n := signatureLimit - L.length with hn
  set ℓ := (livePairs L P).length with hℓ
  -- the cap term keeps its mean
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair parameter P p u)).length
      (budget - 1)) ≤
      lam Lmax ℓ budget := by
    by_cases hlive : MsgLive L p.1
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair parameter P p u)).length (budget - 1) =
          if Landed parameter (blockIndex (u firstCall)) then lam Lmax (ℓ + 1) (budget - 1)
          else lam Lmax ℓ (budget - 1) := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_left (by simpa using hlive), List.length_cons]
          rfl
        · rfl
      simp only [hl]
      have := lam_newPair parameter Lmax ℓ (budget - 1)
      rw [Nat.sub_add_cancel hb] at this
      exact le_of_eq this
    · have hl : ∀ u : DigestCall → HashOutput,
          lam Lmax (livePairs L (addPair parameter P p u)).length (budget - 1) =
            lam Lmax ℓ (budget - 1) := by
        intro u
        unfold addPair livePairs
        split_ifs with hl
        · rw [List.filter_cons, ite_eq_right (by simpa using hlive)]
          rfl
        · rfl
      simp only [hl, pairE_const]
      exact lam_mono le_rfl (Nat.sub_le _ _)
  unfold potO
  rw [pairE_add, add_right_comm]
  refine add_le_add ?_ hlam
  by_cases hr : Realized tg initial s ∨ signatureLimit < L.length
  · refine le_of_eq_of_le (?_ : _ = (⊥ : ℝ≥0∞)) bot_le
    unfold pairE
    refine tsum_eq_zero_iff.2 fun u => ?_
    have hr' : Realized tg initial (withPair parameter data s p u) ∨ signatureLimit < L.length :=
      hr.imp (realized_of_extends tg initial (extends_withPair hP hp0 u)) id
    simp only [ite_eq_left hr', mul_zero]
  · have hreal : ¬Realized tg initial s := fun h' => hr (Or.inl h')
    rw [ite_eq_right hreal, mul_one, ite_eq_right hr]
    have hcore : coreO parameter data w b0 Fail s P Ms L d n budget =
        coreO parameter data w b0 Fail s P Ms L d n (budget - 1 + 1) :=
            by rw [Nat.sub_add_cancel hb]
    rw [hcore]
    refine le_trans ?_ (coreO_newPair w b0 Fail hw hP hM hp0 L hrate d n (budget - 1))
    refine pairE_mono fun u => ?_
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- The weighted bound for a new pair.

One of its blocks is read fresh and the others are presampled.

The blocks are untargeted, so the presample keeps both the weight and the weighted payments. -/
theorem new_pair_boundW {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax)
    (L : QueryLog SigningSpec)
    (next : HashOutput → OracleComp (CostSpec H) HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v))
    (budget : ℕ) (hb : 1 ≤ budget) (s : State) (P : List Pair) (Ms : List Message)
    (d : Multiset View)
    (R : List Coordinate) (hprep : Prepared initial s) (hP : PInv parameter data s P)
    (hM : MInv parameter data s Ms) (hD : DInv R d)
    (hC : CountInvL parameter data Qtot L s budget) (p : Pair) (c : DigestCall)
    (hkind : ∀ call, tg.kind (pblk parameter data p call) = .none)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← (interp tg initial model (next v) (budget - 1)
          (s.store (pblk parameter data p c) v))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
        b0 * (weight tg initial s +
          ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
            wflag tg initial model (next v) (budget - 1)
                (s.store (pblk parameter data p c) v)) := by
  set ℓ := (livePairs L P).length with hℓ
  have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
  have hwall : ∀ u : DigestCall → HashOutput,
      weight tg initial (withPair parameter data s p u) = weight tg initial s := fun u =>
    weight_storeAllW tg initial (pblk parameter data p) u s hkind
  have hpairE : ∀ F : (DigestCall → HashOutput) → ℝ≥0∞,
      pairE F = ((Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls)⁻¹ * ∑ u, F u := by
    intro F
    unfold pairE
    rw [tsum_uniform_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- the weighted final value only grows when a block of the pair is presampled
  have hFmono : ∀ (out : Run HashInput Coordinate HiddenBridge.Outcome × State) (i : DigestCall)
      (v : HashOutput), out.2.cache (pblk parameter data p i) = none →
      weight tg initial out.2 * finalValue parameter data tg initial R out ≤
        weight tg initial (out.2.store (pblk parameter data p i) v) *
          finalValue parameter data tg initial R
              (out.1, out.2.store (pblk parameter data p i) v) := by
    intro out i v hc
    rw [weight_store_untargetedW tg initial out.2 _ v (hkind i)]
    refine mul_le_mul_right ?_ _
    have hgrow := (extends_store out.2 (pblk parameter data p i) v hc).1
    unfold finalValue
    cases out.1.1 with
    | none => exact le_rfl
    | some outcome =>
        simp only [Option.elim]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨forsCover_mono parameter data.root outcome _ hgrow h1.1, fun hreal =>
            h1.2 ((realized_store_untargeted tg initial out.2 _ v (hkind i)).1 hreal)⟩ h2
        · exact bot_le
        · exact le_rfl
  have hpre : ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        ∑' out, Pr{let x ← (interp tg initial model (next v) (budget - 1)
          (s.store (pblk parameter data p c) v))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      pairE (fun u => ∑' out, Pr{let x ← (interp tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out)) := by
    rw [hpairE]
    exact interp_presample_newF tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) hkind c next (budget - 1) s hfresh _ hFmono
  have hcount : pairE (fun u => wflag tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u)) =
      ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] *
        wflag tg initial model (next v) (budget - 1) (s.store (pblk parameter data p c) v) := by
    rw [hpairE]
    exact (wflag_presample_new_eq tg initial model (pblk parameter data p)
      (pblk_call_injective parameter data p) hkind c next (budget - 1) s hfresh).symm
  by_cases hcap : 1 ≤ lam Lmax ℓ budget
  · -- more landed pairs than the cap: the cap term pays everything
    calc _ ≤ ∑' v, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = v] * weight tg initial s :=
          tsum_le_tsum fun v => mul_le_mul_right
            ((finalW_le parameter data tg initial model (next v) (budget - 1) _ R).trans
              (weight_store_untargetedW tg initial s _ v (hkind c)).le) _
      _ ≤ weight tg initial s := by
          rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left'
              (OracleComp.tsum_prEvent_le_one _)
      _ ≤ weight tg initial s * lam Lmax ℓ budget := le_mul_of_one_le_right' hcap
      _ ≤ _ := by
          unfold potO
          exact le_trans (mul_le_mul' le_rfl le_add_self) le_self_add
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) budget)
  have hrate : MsgLive L p.1 → Rate parameter data w s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := hC p.1 hlive; omega)
      (le_trans (landedCount_le hP L hlive) hlen)
  have hC2 : ∀ a, CountInvL parameter data Qtot L (withPair parameter data s p a) (budget - 1) := by
    intro a mm hmm
    have h1 := count_withPair (parameter := parameter) (data := data) mm s p a
    have h2 := hC mm hmm
    omega
  have hone : ∀ u, ∑' out, Pr{let x ← (interp tg initial model (next (u c)) (budget - 1)
        (withPair parameter data s p u))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial R out) ≤
      weight tg initial s * potO parameter data w b0 Fail tg initial Lmax
          (withPair parameter data s p u)
          (addPair parameter P p u) (addMsg Ms p.1) L d (budget - 1) +
        b0 * wflag tg initial model (next (u c)) (budget - 1) (withPair parameter data s p u) :=
            fun u => by
    have := h (u c) (budget - 1) _ _ _ d R
      (fun x v hx => (extends_withPair hP hp0 u).1 x v (hprep x v hx)) (pinv_withPair hP hp0 u)
      (minv_withPair hM p u) hD (hC2 u)
    rwa [hwall u] at this
  refine le_trans (le_trans hpre (pairE_mono hone)) ?_
  rw [pairE_add, pairE_const_mul, pairE_const_mul, hcount, mul_add, ← add_assoc]
  refine add_le_add ?_ le_rfl
  calc weight tg initial s * pairE (fun u => potO parameter data w b0 Fail tg initial Lmax
          (withPair parameter data s p u) (addPair parameter P p u) (addMsg Ms p.1) L d
              (budget - 1))
      ≤ weight tg initial s * (potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
          b0 * (if Realized tg initial s then 0 else 1)) :=
        mul_le_mul_right (new_pair_core parameter data w b0 Fail Lmax tg initial hfair.le_one L
            budget hb s P Ms d
          hP hM p hp0 hrate) _
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add le_rfl ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        split_ifs <;> simp

/-- An ordinary query, followed by paid continuations, is paid, weighted. -/
theorem goodW_ordinary (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec)
    (x : HashInput)
    (next : HashOutput → OracleComp (CostSpec H) HiddenBridge.Outcome)
    (h : ∀ v, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next v)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (liftM ((CostSpec H).query (.inl (.inr (.inl x)))) >>= next) := by
  intro budget s P Ms d R hprep hP hM hD hC
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul, finalValue_abort,
      mul_zero]
    exact bot_le
  rw [finalValueW_ordinary parameter data tg initial model R x next budget hb s,
    wflag_ordinary tg initial model x next budget hb s]
  by_cases hnew : ∃ (p : Pair) (call : DigestCall), x = pblk parameter data p call ∧
      s.cache (pblk parameter data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    have hfresh : ∀ call, s.cache (pblk parameter data p call) = none := hP.first p hp0
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul,
        OracleComp.tsum_prEvent_map_mul]
    have hpay : wpays (H := H) tg initial s (.inl (.inr (.inl (pblk parameter data p c)))) =
        weight tg initial s := by
      change (if tg.digest (pblk parameter data p c) then weight tg initial s else 0) = _
      rw [ite_eq_left (hdigest p c)]
    rw [hpay]
    have hsum : ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
        (weight tg initial s +
          wflag tg initial model (next u) (budget - 1) (s.store (pblk parameter data p c) u)) =
        weight tg initial s + ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
          wflag tg initial model (next u) (budget - 1) (s.store (pblk parameter data p c) u) := by
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one,
        one_mul]
    rw [hsum]
    exact new_pair_boundW parameter data w b0 Fail Qtot Lmax tg initial model hfair hQ L next h
        budget hb
      s P Ms d R hprep hP hM hD hC p c (hkind p) hp0
  · have hmean : ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * weight tg initial r.2 ≤
      weight tg initial s := by
      have := meanWeight_costStep_leW (H := H) tg initial model (.inl (.inr (.inl x))) s
      rwa [costStep_ordinary] at this
    calc _ ≤ ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
          (weight tg initial r.2 * potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget +
            b0 * wflag tg initial model (next r.1) (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · refine mul_le_mul_right ?_ _
            have hext := ordinaryStep_extends model x s r hr
            have hblocks := same_blocks (parameter := parameter) (data := data) hext
              (ordinaryStep_cache_ne model x s r hr) hnew
            obtain ⟨hP', -⟩ :=
                same_items parameter data hext (ordinaryStep_cache_ne model x s r hr) hnew hP
            have hcnt : CountInvL parameter data Qtot L r.2 (budget - 1) := by
              intro m hm
              have h1 : cachedCount parameter data m r.2 ≤ cachedCount parameter data m s + 1 := by
                rw [cachedCount_eq, cachedCount_eq]
                exact costStep_card_le model _ (.inl (.inr (.inl x))) s r
                    (by rw [costStep_ordinary]; exact hr)
              have h2 := hC m hm
              omega
            have hland : ∀ q, LandedIn parameter data s q → ∀ call,
                r.2.cache (pblk parameter data q call) = s.cache (pblk parameter data q call) :=
              fun q hq call => landed_blocks hext hP hq call
            refine le_trans (h r.1 (budget - 1) r.2 P Ms d R
              (fun i o hi => hext.1 i o (hprep i o hi)) hP' (minv_blocks hblocks hM) hD hcnt)
                  (add_le_add ?_ le_rfl)
            exact mul_le_mul_right
              (potO_grow w b0 Fail tg initial hfair.le_one Lmax hext hblocks hland
                (fun q hq => (hP.mem q).1 hq) Ms L d (Nat.sub_le _ _)) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ ≤ _ := by
          simp only [mul_add, tsum_add]
          refine add_le_add ?_ ?_
          · calc _ = (∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
                      weight tg initial r.2) *
                  potO parameter data w b0 Fail tg initial Lmax s P Ms L d budget := by
                  rw [← ENNReal.tsum_mul_right]
                  exact tsum_congr fun r => by ring
              _ ≤ _ := mul_le_mul_left hmean _
          · refine le_add_left (le_of_eq ?_)
            simp only [mul_left_comm _ b0, ENNReal.tsum_mul_left]

/-- A program that returns at once is paid, weighted. -/
theorem goodW_pure (hw : w ≤ 1) (L : QueryLog SigningSpec) (forgery : Forgery) (verified : Bool) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      (pure (forgery, L, verified) : OracleComp (CostSpec H) _) := by
  intro budget s P Ms d R hprep hP hM hD hC
  have h := goodO_pure (H := H) parameter data w b0 Fail Qtot Lmax tg initial model hw L
      forgery verified budget s P Ms d R
    hprep hP hM hD hC
  have hflag : expectedFlagged tg initial model
      (pure (forgery, L, verified) : OracleComp (CostSpec H) _) budget s = 0 := by
    unfold expectedFlagged
    rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
    simp [flaggedCount]
  rw [hflag, mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul] at h
  rw [wflag_pure, mul_zero, add_zero, interp_pure, OracleComp.tsum_prEvent_pure_mul]
  exact mul_le_mul_right h _

/-- Lifted hash computations are sequences of ordinary queries. -/
theorem goodW_liftHash (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    {Cmax : ℕ} (hfair : FairS w Cmax Lmax) (hQ : Qtot ≤ Cmax) (L : QueryLog SigningSpec) {α : Type}
    (computation : OracleComp HashSpec α)
    (next : α → OracleComp (CostSpec H) HiddenBridge.Outcome)
    (h : ∀ a, GoodW parameter data w b0 Fail Qtot Lmax tg initial model L (next a)) :
    GoodW parameter data w b0 Fail Qtot Lmax tg initial model L
      ((liftM computation : OracleComp (CostSpec H) α) >>= next) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simpa only [liftM_pure, pure_bind] using h value
  | query_bind query rest ih =>
      rw [liftM_bind, bind_assoc]
      exact goodW_ordinary parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hdigest
          hfair hQ L
        query _ ih

end GoodW

end SphincsSecurity.Security.ForsPotential
