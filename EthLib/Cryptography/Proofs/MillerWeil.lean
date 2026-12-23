module

public import EthLib.Cryptography.Proofs.MillerAte

/-!
# Proofs: Weil pairing laws and Frobenius ate-to-Tate multiplier identities

Source: Miller (J. Cryptology 17, 2004, §4.2) and Vercauteren (ePrint 2008/096).

Proves bilinearity, skew-symmetry, torsion, and Galois equivariance of the signed Miller quotient.

Proves Frobenius direct and multiplier power identities linking ate-type quotients to Tate values.
-/

@[expose] public section

namespace EthLib.Cryptography.Miller

open WeierstrassCurve WeierstrassCurve.Affine

section General

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
variable {G H : AddSubgroup W.Point} {P Q : W.Point} {m : ℕ}

/-- The signed Miller quotient defining the `m`-th Weil pairing on `W`. -/
noncomputable def weilPairing (W : WeierstrassCurve.Affine K) (m : ℕ) (P Q : W.Point) : K :=
  (-1 : K) ^ m * (ratioAt (lines W m P) Q / ratioAt (lines W m Q) P)

private theorem chainDiv (W : WeierstrassCurve.Affine K) (m : ℕ) (P : W.Point) :
    ratioDivisor (lines W m P) = millerDivisor W m P := linesDivisor_lines m P

private theorem torsionDiv (ht : m • Q = 0) :
    millerDivisor W m Q = (m : ℤ) • (Finsupp.single Q 1 - Finsupp.single 0 1) := by
  rw [millerDivisor, ht, smul_sub, sub_smul, one_smul]
  abel

private theorem compareRatios {M N : LineRatio W} (hM : LinesIn G M) (hN : LinesIn G N)
    (hp : P ∈ G → P = 0) (hd : ratioDivisor M = ratioDivisor N) :
    ratioAt M P = ratioAt N P :=
  ratioAt_eq_of_ratioDivisor hd (hM.linesAt_snd_ne_zero hp) (hN.linesAt_snd_ne_zero hp)

private def pushLines (φ : W.Point → W.Point) (A : Multiset (W.Point × W.Point)) :=
  A.map fun l => (φ l.1, φ l.2)

private def pushRatio (φ : W.Point → W.Point) (M : LineRatio W) : LineRatio W :=
  (pushLines φ M.1, pushLines φ M.2)

private theorem pushChain (φ : W.Point →+ W.Point) (s : ℕ) (R : W.Point) :
    pushRatio φ (lines W s R) = lines W s (φ R) := by
  have step (n : ℕ) (T : W.Point) (M : LineRatio W) :
      pushRatio φ (lineSteps W s R n T M) =
        lineSteps W s (φ R) n (φ T) (pushRatio φ M) := by
    induction n generalizing T M with
    | zero => rfl
    | succ n ih =>
      rw [lineSteps, lineSteps]
      split_ifs <;> rw [ih] <;>
        simp only [pushRatio, pushLines, map_add, map_neg, Multiset.map_nsmul,
          Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  exact step s.log2 R (0, 0)

variable (σ : K →+* K) (hW : W.map σ = W)

private theorem pushValue (M : LineRatio W) (R : W.Point) :
    ratioAt (pushRatio (mapPoint σ hW) M) (mapPoint σ hW R) = σ (ratioAt M R) := by
  have val (A : Multiset (W.Point × W.Point)) :
      linesAt (pushLines (mapPoint σ hW) A) (mapPoint σ hW R) = σ (linesAt A R) := by
    induction A using Multiset.induction_on with
    | empty => simp [linesAt, pushLines]
    | cons l A ih =>
      simp only [linesAt, pushLines, Multiset.map_cons, Multiset.prod_cons, map_mul,
        lineAt_mapPoint σ hW] at ih ⊢
      rw [ih]
  rw [ratioAt, ratioAt, map_div₀, pushRatio, val, val]

private theorem pushDiv (φ : W.Point →+ W.Point) (M : LineRatio W) :
    ratioDivisor (pushRatio φ M) = Finsupp.mapDomain φ (ratioDivisor M) := by
  have div (A : Multiset (W.Point × W.Point)) :
      linesDivisor W (pushLines φ A) = Finsupp.mapDomain φ (linesDivisor W A) := by
    induction A using Multiset.induction_on with
    | empty => simp [linesDivisor, pushLines]
    | cons l A ih =>
      simp only [linesDivisor, pushLines, Multiset.map_cons, Multiset.sum_cons,
        Finsupp.mapDomain_add] at ih ⊢
      rw [ih]
      simp only [lineDivisor, Finsupp.mapDomain_sub, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, map_zero, map_neg, map_add]
  rw [ratioDivisor, ratioDivisor, Finsupp.mapDomain_sub, pushRatio, div, div]

private theorem pushIn {φ : W.Point → W.Point} (hg : ∀ R ∈ G, φ R ∈ G)
    {M : LineRatio W} (hm : LinesIn G M) : LinesIn G (pushRatio φ M) := by
  intro l hl
  simp only [pushRatio, pushLines, ← Multiset.map_add] at hl
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hl
  exact ⟨hg _ (hm k hk).1, hg _ (hm k hk).2⟩

private theorem chainValue (m : ℕ) (P Q : W.Point) :
    σ (ratioAt (lines W m P) Q) = ratioAt (lines W m (mapPoint σ hW P)) (mapPoint σ hW Q) := by
  rw [← pushValue σ hW, pushChain]

variable {σ} {hW} {q : ℕ}

private theorem translated (hs : ∀ z, σ z = z ^ q) (hg : ∀ R ∈ G, mapPoint σ hW R ∈ G)
    (hp : mapPoint σ hW P = P) (D : W.Point → W.Point →₀ ℤ)
    (hD : ∀ R, Finsupp.mapDomain (mapPoint σ hW) (D R) = D (mapPoint σ hW R))
    {M : LineRatio W} (hm : LinesIn G M) (hd : ratioDivisor M = D Q) (j : ℕ) :
    ∃ N : LineRatio W, LinesIn G N ∧ ratioDivisor N = D ((mapPoint σ hW)^[j] Q) ∧
      ratioAt N P = ratioAt M P ^ q ^ j := by
  induction j with
  | zero => exact ⟨M, hm, hd, by rw [pow_zero, pow_one]⟩
  | succ j ih =>
    obtain ⟨N, hn, hd', hv⟩ := ih
    refine ⟨_, pushIn hg hn, ?_, ?_⟩
    · rw [pushDiv, hd', hD, Function.iterate_succ_apply']
    · have h := pushValue σ hW N P
      rwa [hp, hs, hv, ← pow_mul, ← pow_succ] at h

private theorem orbitProduct
    -- Frobenius acts as `q`-th power and preserves `G`.
    (hs : ∀ z, σ z = z ^ q) (hg : ∀ R ∈ G, mapPoint σ hW R ∈ G)
    -- `P` is fixed by Frobenius and meets `G` only at infinity.
    (hp : mapPoint σ hW P = P) (hpG : P ∈ G → P = 0)
    -- Divisor family `D` on curve points.
    (D : W.Point → W.Point →₀ ℤ)
    -- `D` is equivariant under Frobenius.
    (hD : ∀ R, Finsupp.mapDomain (mapPoint σ hW) (D R) = D (mapPoint σ hW R))
    -- Base line ratio `M` with divisor `D Q` and orbit polynomial `A`.
    {M : LineRatio W} (hm : LinesIn G M) (hd : ratioDivisor M = D Q) (A : List (ℕ × ℤ)) :
    -- Some ratio `N` in `G` realizes the `A`-weighted divisor sum and `ateExponent q A` power.
    ∃ N : LineRatio W, LinesIn G N ∧
      ratioDivisor N = (A.map fun a => a.2 • D ((mapPoint σ hW)^[a.1] Q)).sum ∧
      ratioAt N P = ratioAt M P ^ ateExponent q A := by
  induction A with
  | nil =>
    refine ⟨0, LinesIn.zero G, by simp, ?_⟩
    simp [ratioAt, linesAt, ateExponent]
  | cons a A ih =>
    obtain ⟨N, hn, hd', hv⟩ := ih
    obtain ⟨T, ht, hdt, hvt⟩ := translated hs hg hp D hD hm hd a.1
    refine ⟨_, (ht.zpowRatio a.2).add hn, ?_, ?_⟩
    · rw [ratioDivisor_add, ratioDivisor_zpowRatio, hdt, hd', List.map_cons, List.sum_cons]
    · rw [ratioAt_add, ratioAt_zpowRatio, hvt, hv, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (hm.ratioAt_ne_zero hpG)]
      simp only [ateExponent, List.map_cons, List.sum_cons, Nat.cast_pow, mul_comm]

/-- Direct Frobenius power identity from an ate-type quotient to the `m`-torsion chain. -/
theorem ratioAt_pow_eq_lines_zpow
    -- The field endomorphism acts as the `q`-th power map.
    (hs : ∀ z, σ z = z ^ q)
    -- Frobenius preserves `G`.
    (hg : ∀ R ∈ G, mapPoint σ hW R ∈ G)
    -- `P` is fixed by Frobenius.
    (hp : mapPoint σ hW P = P)
    -- `P` meets `G` only at infinity.
    (hpG : P ∈ G → P = 0)
    -- `Q` lies in `G`.
    (hq : Q ∈ G)
    -- `Q` is `m`-torsion.
    (ht : m • Q = 0)
    -- Lines of `M` lie in `G` and `M` has the ate divisor for `L`.
    {L : List (ℕ × ℤ)} {M : LineRatio W} (hm : LinesIn G M)
    -- The divisor of `M` equals the ate divisor for `Q` and `L`.
    (hd : ratioDivisor M = ateDivisor (mapPoint σ hW) Q L) :
    -- The `m`-th power of `M(P)` equals the `ateExponent q L` power of the `m`-torsion chain.
    ratioAt M P ^ m = ratioAt (lines W m Q) P ^ ateExponent q L := by
  let D (R : W.Point) := (m : ℤ) • (Finsupp.single R (1 : ℤ) - Finsupp.single 0 1)
  have hD (R : W.Point) : Finsupp.mapDomain (mapPoint σ hW) (D R) = D (mapPoint σ hW R) := by
    simp only [D, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      map_zero]
  obtain ⟨N, hn, hd', hv⟩ := orbitProduct hs hg hp hpG D hD (LinesIn.lines hq m)
    ((chainDiv W m Q).trans (torsionDiv ht)) L
  rw [← hv, ← zpow_natCast, ← ratioAt_zpowRatio]
  apply compareRatios (hm.zpowRatio _) hn hpG
  rw [ratioDivisor_zpowRatio, hd, hd', ateDivisor]
  clear hd hd' hv
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, smul_add, ih, List.map_cons, List.sum_cons, smul_comm]

/-- Multiplier Frobenius power identity from a divisor relation to the `m`-torsion chain. -/
theorem ratioAt_zpow_eq_lines_zpow
    -- The field endomorphism acts as the `q`-th power map.
    (hs : ∀ z, σ z = z ^ q)
    -- Frobenius preserves `G`.
    (hg : ∀ R ∈ G, mapPoint σ hW R ∈ G)
    -- `P` is fixed by Frobenius.
    (hp : mapPoint σ hW P = P)
    -- `P` meets `G` only at infinity.
    (hpG : P ∈ G → P = 0)
    -- `Q` lies in `G`.
    (hq : Q ∈ G)
    -- Lines of `M` lie in `G`.
    {L : List (ℕ × ℤ)} {M : LineRatio W} (hm : LinesIn G M)
    -- The divisor of `M` equals the ate divisor for `Q` and `L`.
    (hd : ratioDivisor M = ateDivisor (mapPoint σ hW) Q L)
    -- Frobenius multiplier polynomial `A` and target exponent `d`.
    (A : List (ℕ × ℤ)) (d : ℤ)
    -- Multiplying the ate divisor by `A` gives `d` times the `m`-torsion Miller divisor.
    (he : (A.map fun a => a.2 • ateDivisor (mapPoint σ hW) ((mapPoint σ hW)^[a.1] Q) L).sum =
      d • millerDivisor W m Q) :
    -- Raising `M(P)` to `ateExponent q A` equals raising the `m`-torsion chain to `d`.
    ratioAt M P ^ ateExponent q A = ratioAt (lines W m Q) P ^ d := by
  let D (R : W.Point) := ateDivisor (mapPoint σ hW) R L
  have hD (R : W.Point) : Finsupp.mapDomain (mapPoint σ hW) (D R) = D (mapPoint σ hW R) := by
    simp only [D, ateDivisor]
    clear hd he D
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.mapDomain_add, ih, List.map_cons, List.sum_cons,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, map_zero, ← Function.iterate_succ_apply' (mapPoint σ hW),
        Function.iterate_succ_apply]
  obtain ⟨N, hn, hd', hv⟩ := orbitProduct hs hg hp hpG D hD hm hd A
  rw [← hv, ← ratioAt_zpowRatio]
  apply compareRatios hn ((LinesIn.lines hq m).zpowRatio d) hpG
  rw [ratioDivisor_zpowRatio, chainDiv]
  exact hd'.trans he

private noncomputable def normalized (m : ℕ) (P Q : W.Point) : K :=
  (-1 : K) ^ (-(ratioDivisor (lines W m P) 0)) *
    (ratioAt (lines W m P) Q / ratioAt (lines W m Q) P)

private theorem chainAtZero (m : ℕ) (Q : W.Point) : ratioAt (lines W m 0) Q = 1 := by
  have h := compareRatios (LinesIn.lines (⊥ : AddSubgroup W.Point).zero_mem m)
    (LinesIn.zero _) (P := Q) (fun h => h) (by
      rw [chainDiv, torsionDiv (nsmul_zero _), sub_self, smul_zero, ratioDivisor_zero])
  simpa [ratioAt] using h

private theorem normZero (m : ℕ) (Q : W.Point) : normalized m 0 Q = 1 := by
  rw [normalized, chainAtZero, ratioAt_zero, chainDiv, torsionDiv (nsmul_zero _),
    sub_self, smul_zero]
  simp

private theorem orderAtInfinity (ht : m • Q = 0) (hn : Q ≠ 0) :
    ratioDivisor (lines W m Q) 0 = -(m : ℤ) := by
  rw [chainDiv, torsionDiv ht, smul_sub, Finsupp.smul_single_one,
    Finsupp.smul_single_one, Finsupp.sub_apply, Finsupp.single_eq_of_ne hn.symm,
    Finsupp.single_eq_same, zero_sub]

private theorem evalChainDiv {M : LineRatio W} (ht : m • Q = 0) (hn : ratioAt M Q ≠ 0) :
    evalDivisor (ratioAt M) (ratioDivisor (lines W m Q)) = ratioAt M Q ^ m := by
  rw [chainDiv, torsionDiv ht, smul_sub, Finsupp.smul_single_one,
    Finsupp.smul_single_one, sub_eq_add_neg, ← Finsupp.single_neg, evalDivisor_add,
    evalDivisor_single, evalDivisor_single, ratioAt_zero, one_zpow, mul_one, zpow_natCast]
  intro R hR
  rcases Finset.mem_union.mp hR with h | h <;>
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
  · exact hn
  · rw [ratioAt_zero]
    exact one_ne_zero

variable {A B : W.Point}

private theorem chordReciprocity (sep : ∀ R ∈ G, R ∈ H → R = 0)
    (ha : A ∈ G) (hb : B ∈ G) (hq : Q ∈ H) (ht : m • Q = 0) (hn : Q ≠ 0) :
    ratioAt (lines W m Q) A * ratioAt (lines W m Q) B =
      (-1 : K) ^ (-(m : ℤ) * ratioDivisor (chordRatio A B) 0) *
        ratioAt (lines W m Q) (A + B) * ratioAt (chordRatio A B) Q ^ m := by
  let C := chordRatio A B
  let M := lines W m Q
  have hc : LinesIn G C := LinesIn.chordRatio ha hb
  have hm : LinesIn H M := LinesIn.lines hq m
  have nz (R : W.Point) (hr : R ∈ G) : ratioAt M R ≠ 0 := hm.ratioAt_ne_zero (sep R hr)
  have hw : evalDivisor (ratioAt M) (ratioDivisor C) =
      (-1 : K) ^ (ratioDivisor M 0 * ratioDivisor C 0) *
        evalDivisor (ratioAt C) (ratioDivisor M) :=
    weil_reciprocity (N₁ := M.1) (D₁ := M.2) (N₂ := C.1) (D₂ := C.2)
      fun R h1 h2 => sep R (hc.mem R h2) (hm.mem R h1)
  have he : evalDivisor (ratioAt M) (ratioDivisor C) =
      ratioAt M A * ratioAt M B / ratioAt M (A + B) := by
    rw [ratioDivisor, evalDivisor_sub_linesDivisor (ratioAt_zero M)
      fun R hr => nz R (hc.mem R (by rwa [linesZeros_add]))]
    simp only [C, chordRatio, linesZeros, Multiset.singleton_bind, lineZeros, add_neg_cancel,
      neg_zero, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, ratioAt_zero, mul_one]
    have hz := nz _ (G.neg_mem (G.add_mem ha hb))
    field_simp
  rw [he, orderAtInfinity ht hn, evalChainDiv ht (hc.ratioAt_ne_zero fun h => sep Q h hq),
    div_eq_iff (nz _ (G.add_mem ha hb)), mul_right_comm] at hw
  exact hw

private theorem normAdd (sep : ∀ R ∈ G, R ∈ H → R = 0) (tg : ∀ R ∈ G, m • R = 0)
    (hq : Q ∈ H) (ht : m • Q = 0) (hn : Q ≠ 0) (ha : A ∈ G) (hb : B ∈ G) :
    normalized m (A + B) Q = normalized m A Q * normalized m B Q := by
  have hs := G.add_mem ha hb
  have hc := LinesIn.chordRatio ha hb
  have hp : Q ∈ G → Q = 0 := fun h => sep Q h hq
  have hd : ratioDivisor (lines W m A + lines W m B) =
      ratioDivisor (lines W m (A + B) + zpowRatio (chordRatio A B) m) := by
    rw [ratioDivisor_add, ratioDivisor_add, ratioDivisor_zpowRatio, ratioDivisor_chordRatio,
      chainDiv, chainDiv, chainDiv, torsionDiv (tg A ha),
      torsionDiv (tg B hb), torsionDiv (tg _ hs)]
    simp only [smul_add, smul_sub]
    abel
  have hv := compareRatios ((LinesIn.lines ha m).add (LinesIn.lines hb m))
    ((LinesIn.lines hs m).add (hc.zpowRatio m)) hp hd
  rw [ratioAt_add, ratioAt_add, ratioAt_zpowRatio, zpow_natCast] at hv
  rw [ratioDivisor_add, ratioDivisor_add, ratioDivisor_zpowRatio] at hd
  have ho := congrArg (fun D : W.Point →₀ ℤ => D 0) hd
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ho
  have hz := hc.ratioAt_ne_zero hp
  rw [normalized, normalized, normalized, mul_mul_mul_comm, ← zpow_add₀ (neg_ne_zero.mpr
    (one_ne_zero : (1 : K) ≠ 0)), ← neg_add, ho, neg_add, ← neg_mul,
    zpow_add₀ (neg_ne_zero.mpr one_ne_zero), div_mul_div_comm, hv,
    chordReciprocity sep ha hb hq ht hn]
  field_simp

private theorem normNeg (sep : ∀ R ∈ G, R ∈ H → R = 0) (tg : ∀ R ∈ G, m • R = 0)
    (hq : Q ∈ H) (ht : m • Q = 0) (hn : Q ≠ 0) (hp : P ∈ G) :
    normalized m (-P) Q = (normalized m P Q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← normAdd sep tg hq ht hn (G.neg_mem hp) hp, neg_add_cancel, normZero]

private theorem normScalar (sep : ∀ R ∈ G, R ∈ H → R = 0) (tg : ∀ R ∈ G, m • R = 0)
    (hq : Q ∈ H) (ht : m • Q = 0) (hn : Q ≠ 0) (hp : P ∈ G) (a : ℤ) :
    normalized m (a • P) Q = normalized m P Q ^ a := by
  have nat (n : ℕ) : normalized m (n • P) Q = normalized m P Q ^ n := by
    induction n with
    | zero => rw [zero_smul, normZero, pow_zero]
    | succ n ih =>
      rw [succ_nsmul, normAdd sep tg hq ht hn (G.nsmul_mem hp n) hp, ih, pow_succ]
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, nat]
  | negSucc n =>
    rw [zpow_negSucc, Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul,
      normNeg sep tg hq ht hn (G.nsmul_mem hp _), nat]

private theorem weilPairing_eq_normalized (ht : m • P = 0) (hn : P ≠ 0) (Q : W.Point) :
    weilPairing W m P Q = normalized m P Q := by
  rw [weilPairing, normalized, orderAtInfinity ht hn, neg_neg, zpow_natCast]

/-- The Weil pairing is skew-symmetric: `e(P, Q) = e(Q, P)⁻¹`. -/
theorem weilPairing_skew (P Q : W.Point) :
    weilPairing W m P Q = (weilPairing W m Q P)⁻¹ := by
  rw [weilPairing, weilPairing, mul_inv, inv_div, ← inv_pow, inv_neg, inv_one]

/-- The Weil pairing of points in disjoint subgroups is nonzero. -/
theorem weilPairing_ne_zero
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- `P` lies in `G`.
    (hp : P ∈ G)
    -- `Q` lies in `H`.
    (hq : Q ∈ H) :
    -- The Weil pairing is nonzero.
    weilPairing W m P Q ≠ 0 := by
  have rev : ∀ R ∈ H, R ∈ G → R = 0 := fun R hr hr' => sep R hr' hr
  rw [weilPairing]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (div_ne_zero
    ((LinesIn.lines hp m).ratioAt_ne_zero (rev Q hq))
    ((LinesIn.lines hq m).ratioAt_ne_zero (sep P hp)))

/-- The Weil pairing is additive in the first argument on nonzero `m`-torsion points. -/
theorem weilPairing_add_left
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `G` is `m`-torsion.
    (tg : ∀ R ∈ G, m • R = 0)
    -- `Q` lies in `H` and is nonzero `m`-torsion.
    (hq : Q ∈ H) (ht : m • Q = 0) (hnq : Q ≠ 0)
    -- `A` and `B` lie in `G` with `A`, `B`, and `A + B` nonzero.
    (ha : A ∈ G) (hb : B ∈ G) (hna : A ≠ 0) (hnb : B ≠ 0) (hs : A + B ≠ 0) :
    -- Additivity in the first argument.
    weilPairing W m (A + B) Q = weilPairing W m A Q * weilPairing W m B Q := by
  rw [weilPairing_eq_normalized (tg _ (G.add_mem ha hb)) hs,
    weilPairing_eq_normalized (tg _ ha) hna, weilPairing_eq_normalized (tg _ hb) hnb]
  exact normAdd sep tg hq ht hnq ha hb

/-- Negating the first argument inverts the Weil pairing. -/
theorem weilPairing_neg_left
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `G` is `m`-torsion.
    (tg : ∀ R ∈ G, m • R = 0)
    -- `Q` lies in `H` and is `m`-torsion.
    (hq : Q ∈ H) (ht : m • Q = 0)
    -- `P` lies in `G`.
    (hp : P ∈ G) :
    -- Negation in the first argument inverts the value.
    weilPairing W m (-P) Q = (weilPairing W m P Q)⁻¹ := by
  by_cases hp0 : P = 0
  · subst P
    simp only [neg_zero, weilPairing, chainAtZero, ratioAt_zero, div_one, mul_one, ← inv_pow,
      inv_neg, inv_one]
  by_cases hq0 : Q = 0
  · subst Q
    simp only [weilPairing, chainAtZero, ratioAt_zero, div_one, mul_one, ← inv_pow,
      inv_neg, inv_one]
  rw [weilPairing_eq_normalized (tg _ (G.neg_mem hp)) (neg_ne_zero.mpr hp0),
    weilPairing_eq_normalized (tg P hp) hp0]
  exact normNeg sep tg hq ht hq0 hp

/-- The Weil pairing is additive in the second argument on nonzero `m`-torsion points. -/
theorem weilPairing_add_right
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `H` is `m`-torsion.
    (th : ∀ R ∈ H, m • R = 0)
    -- `P` lies in `G` and is nonzero `m`-torsion.
    (hp : P ∈ G) (ht : m • P = 0) (hnp : P ≠ 0)
    -- `A` and `B` lie in `H` with `A`, `B`, and `A + B` nonzero.
    (ha : A ∈ H) (hb : B ∈ H) (hna : A ≠ 0) (hnb : B ≠ 0) (hs : A + B ≠ 0) :
    -- Additivity in the second argument.
    weilPairing W m P (A + B) = weilPairing W m P A * weilPairing W m P B := by
  have rev : ∀ R ∈ H, R ∈ G → R = 0 := fun R hr hr' => sep R hr' hr
  rw [weilPairing_skew P (A + B), weilPairing_add_left rev th hp ht hnp ha hb hna hnb hs,
    mul_inv, ← weilPairing_skew P A, ← weilPairing_skew P B]

/-- Negating the second argument inverts the Weil pairing. -/
theorem weilPairing_neg_right
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `H` is `m`-torsion.
    (th : ∀ R ∈ H, m • R = 0)
    -- `P` lies in `G` and is `m`-torsion.
    (hp : P ∈ G) (ht : m • P = 0)
    -- `Q` lies in `H`.
    (hq : Q ∈ H) :
    -- Negation in the second argument inverts the value.
    weilPairing W m P (-Q) = (weilPairing W m P Q)⁻¹ := by
  have rev : ∀ R ∈ H, R ∈ G → R = 0 := fun R hr hr' => sep R hr' hr
  rw [weilPairing_skew P (-Q), weilPairing_neg_left rev th hp ht hq, ← weilPairing_skew P Q]

/-- Integer scalar multiplication pulls out as exponentiation in both arguments. -/
theorem weilPairing_zsmul
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `G` is `m`-torsion.
    (tg : ∀ R ∈ G, m • R = 0)
    -- Every point of `H` is `m`-torsion.
    (th : ∀ R ∈ H, m • R = 0)
    -- `P ∈ G`, `Q ∈ H`, and integer scalars `a` and `b`.
    (hp : P ∈ G) (hq : Q ∈ H) (a b : ℤ)
    -- Both points and their scalar multiples are nonzero.
    (hp0 : P ≠ 0) (hq0 : Q ≠ 0) (ha : a • P ≠ 0) (hb : b • Q ≠ 0) :
    -- Bilinearity under integer scalar multiplication.
    weilPairing W m (a • P) (b • Q) = weilPairing W m P Q ^ (a * b) := by
  have rev : ∀ R ∈ H, R ∈ G → R = 0 := fun R hr hr' => sep R hr' hr
  have left : weilPairing W m (a • P) (b • Q) = weilPairing W m P (b • Q) ^ a := by
    rw [weilPairing_eq_normalized (tg _ (G.zsmul_mem hp a)) ha,
      weilPairing_eq_normalized (tg _ hp) hp0]
    exact normScalar sep tg (H.zsmul_mem hq b) (th _ (H.zsmul_mem hq b)) hb hp a
  have right : weilPairing W m (b • Q) P = weilPairing W m Q P ^ b := by
    rw [weilPairing_eq_normalized (th _ (H.zsmul_mem hq b)) hb,
      weilPairing_eq_normalized (th _ hq) hq0]
    exact normScalar rev th hp (tg _ hp) hp0 hq b
  rw [left, weilPairing_skew P (b • Q), right, ← inv_zpow, ← weilPairing_skew P Q,
    ← zpow_mul, mul_comm b a]

/-- The Weil pairing of nonzero `m`-torsion points is an `m`-th root of unity. -/
theorem weilPairing_pow_eq_one
    -- The two subgroups meet only at infinity.
    (sep : ∀ R ∈ G, R ∈ H → R = 0)
    -- Every point of `G` is `m`-torsion.
    (tg : ∀ R ∈ G, m • R = 0)
    -- `P ∈ G` and `Q ∈ H` are nonzero, with `Q` `m`-torsion.
    (hp : P ∈ G) (hq : Q ∈ H) (ht : m • Q = 0) (hp0 : P ≠ 0) (hq0 : Q ≠ 0) :
    -- The `m`-th power of the pairing is `1`.
    weilPairing W m P Q ^ m = 1 := by
  rw [weilPairing_eq_normalized (tg _ hp) hp0, ← zpow_natCast,
    ← normScalar sep tg hq ht hq0 hp, natCast_zsmul, tg _ hp, normZero]

/-- The Weil pairing is Galois equivariant under every curve-fixing field endomorphism. -/
theorem weilPairing_map (σ : K →+* K) (hW : W.map σ = W) (P Q : W.Point) :
    σ (weilPairing W m P Q) = weilPairing W m (mapPoint σ hW P) (mapPoint σ hW Q) := by
  rw [weilPairing, weilPairing, map_mul, map_pow, map_neg, map_one, map_div₀,
    chainValue σ hW, chainValue σ hW]

end General

section Cyclic

/-- Coefficient `k` of `t^i L` modulo `t^12 - 1`. -/
def shiftCoeff12 (i : ℕ) (L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (L.map fun b => if (b.1 + i) % 12 = k then b.2 else 0).sum

/-- Coefficient `k` of `A * L` modulo `t^12 - 1`. -/
def productCoeff12 (A L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (A.map fun a => a.2 * shiftCoeff12 a.1 L k).sum

/-- Decidable certificate that `A * L ≡ d * r (mod t^12 - 1)`. -/
def isCertificate12 (A L : List (ℕ × ℤ)) (d : ℤ) (r : ℕ) : Prop :=
  (List.range 12).map (productCoeff12 A L) =
    (List.range 12).map fun k => if 0 = k then d * (r : ℤ) else 0

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
variable {π : W.Point → W.Point} {Q : W.Point}

private noncomputable def basisDiv (π : W.Point → W.Point) (Q : W.Point) (k : ℕ) :
    W.Point →₀ ℤ := Finsupp.single (π^[k] Q) 1 - Finsupp.single 0 1

omit [DecidableEq K] in
private theorem shiftDiv (h : π^[12] Q = Q) (i : ℕ) (L : List (ℕ × ℤ)) :
    ateDivisor π (π^[i] Q) L =
      ∑ k ∈ Finset.range 12, shiftCoeff12 i L k • basisDiv π Q k := by
  induction L with
  | nil => simp [ateDivisor, shiftCoeff12]
  | cons b L ih =>
    have horb : π^[(b.1 + i) % 12] Q = π^[b.1] (π^[i] Q) := by
      rw [Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt π 12 Q from h),
        Function.iterate_add_apply]
    rw [ateDivisor, List.map_cons, List.sum_cons, ← ateDivisor, ih]
    have hlt : (b.1 + i) % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [shiftCoeff12, List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hlt, basisDiv, horb]

/-- A 12-periodic integer polynomial certificate yields the ate-to-Tate divisor identity. -/
theorem ateDivisor_sum_eq_of_certificate12
    -- `Q` has period dividing 12 under `π`.
    (h : π^[12] Q = Q)
    -- `Q` is `r`-torsion.
    {r : ℕ} (ht : r • Q = 0)
    -- Polynomials `A`, `L` and integer factor `d` satisfying the modulo `t^12 - 1` certificate.
    {A L : List (ℕ × ℤ)} {d : ℤ} (hc : isCertificate12 A L d r) :
    -- The `A`-weighted orbit sum of ate divisors equals `d` times the `r`-torsion Miller divisor.
    (A.map fun a => a.2 • ateDivisor π (π^[a.1] Q) L).sum = d • millerDivisor W r Q := by
  have expand (B : List (ℕ × ℤ)) :
      (B.map fun a => a.2 • ateDivisor π (π^[a.1] Q) L).sum =
        ∑ k ∈ Finset.range 12, productCoeff12 B L k • basisDiv π Q k := by
    induction B with
    | nil => simp [productCoeff12]
    | cons b B ih =>
      rw [List.map_cons, List.sum_cons, ih, shiftDiv h, Finset.smul_sum]
      simp only [productCoeff12, List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib,
        mul_smul]
  rw [expand, torsionDiv ht, ← mul_smul]
  calc
    _ = ∑ k ∈ Finset.range 12, (if 0 = k then d * (r : ℤ) else 0) • basisDiv π Q k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [List.map_inj_left.mp hc k (List.mem_range.mpr (Finset.mem_range.mp hk))]
    _ = _ := by simp [ite_smul, basisDiv]

end Cyclic

section Powers

variable {K : Type} [Field K]

/-- Two integer powers congruent modulo `r` agree on an `r`-th root of unity. -/
theorem zpow_eq_of_modEq {x : K} {r : ℕ} (hx : x ≠ 0) (hr : x ^ r = 1)
    {a b : ℤ} (h : a ≡ b [ZMOD (r : ℤ)]) : x ^ a = x ^ b := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [← sub_add_cancel b a, hk, zpow_add₀ hx, zpow_mul, zpow_natCast, hr, one_zpow, one_mul]

/-- Invert a divisor-level power relation `x^a = y^d` after final exponentiation `^ N`. -/
theorem reduced_pow_eq_of_zpow_eq
    -- Nonzero unreduced values `x` and `y`.
    {x y : K} {r N c ci : ℕ} {a d : ℤ}
    -- Both unreduced values are nonzero.
    (hx : x ≠ 0) (hy : y ≠ 0)
    -- Raising any nonzero field element to `N` lands in the `r`-th roots of unity.
    (hkill : ∀ z : K, z ≠ 0 → (z ^ N) ^ r = 1)
    -- Unreduced power relation `x^a = y^d`.
    (hrel : x ^ a = y ^ d)
    -- Integer inverse witness `u` for `d` modulo `r`.
    (u : ℤ)
    -- `u` inverts `d` modulo `r`.
    (hu : d * u ≡ 1 [ZMOD (r : ℤ)])
    -- `c` equals `a * u` modulo `r`.
    (hc : a * u ≡ c [ZMOD (r : ℤ)])
    -- `ci` inverts `c` modulo `r`.
    (hi : (c : ℤ) * ci ≡ 1 [ZMOD (r : ℤ)]) :
    -- Both reduced power laws hold.
    y ^ N = (x ^ N) ^ c ∧ x ^ N = (y ^ N) ^ ci := by
  have step (z : K) (b : ℤ) : (z ^ N) ^ b = (z ^ b) ^ N := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h1 := zpow_eq_of_modEq (pow_ne_zero N hy) (hkill y hy) hu
  have h2 := zpow_eq_of_modEq (pow_ne_zero N hx) (hkill x hx) hc
  rw [zpow_one, zpow_mul, step, ← hrel] at h1
  rw [zpow_mul, step, zpow_natCast] at h2
  have he := h1.symm.trans h2
  refine ⟨he, ?_⟩
  have h3 := zpow_eq_of_modEq (pow_ne_zero N hx) (hkill x hx) hi
  rw [zpow_one, zpow_mul, zpow_natCast, zpow_natCast, ← he] at h3
  exact h3.symm

end Powers

end EthLib.Cryptography.Miller
