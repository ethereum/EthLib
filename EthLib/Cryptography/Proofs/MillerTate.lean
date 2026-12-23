module

public import EthLib.Cryptography.Proofs.MillerAte

/-!
# Proofs: an ate-type value is a power of the Tate value

Take a quotient of lines with the ate divisor `sum_j c_j ((pi^j Q) - (O))`.

See [Vercauteren](https://eprint.iacr.org/2008/096), "Optimal pairings", for such divisors.

A polynomial multiplier may turn that divisor into a multiple of Miller's divisor of `r`.

Then a power of its value at `P` is a power of the Tate value `f_{r,Q}(P)`.

A check of polynomial coefficients modulo `t^12 - 1` certifies such a multiplier.
-/

@[expose] public section

namespace EthLib.Cryptography.Miller

open WeierstrassCurve WeierstrassCurve.Affine

section General

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
variable {G : AddSubgroup W.Point} {P Q : W.Point} {m : ℕ}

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
    -- Some ratio `N` with lines in `G` has the `A`-weighted divisor sum and the power `A(q)`.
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

/-- An ate-type value to the power `A(q)` is Miller's function of `m` to the power `d`.

It holds when the multiplier `A(t) = sum_i a_i t^i` turns the ate divisor into `d` times Miller's.
-/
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
    -- The multiplier `A`, as pairs `(i, a_i)`, and the factor `d`.
    (A : List (ℕ × ℤ)) (d : ℤ)
    -- Multiplying the ate divisor by `A` gives `d` times the divisor of Miller's function of `m`.
    (he : (A.map fun a => a.2 • ateDivisor (mapPoint σ hW) ((mapPoint σ hW)^[a.1] Q) L).sum =
      d • millerDivisor W m Q) :
    -- Raising `M(P)` to `A(q)` equals raising Miller's function of `m` at `P` to `d`.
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

end General

section Cyclic

/-- Coefficient `k` of `t^i L` modulo `t^12 - 1`. -/
def shiftCoeff12 (i : ℕ) (L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (L.map fun b => if (b.1 + i) % 12 = k then b.2 else 0).sum

/-- Coefficient `k` of `A * L` modulo `t^12 - 1`. -/
def productCoeff12 (A L : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (A.map fun a => a.2 * shiftCoeff12 a.1 L k).sum

/-- The check that `A L = d r` modulo `t^12 - 1`, coefficient by coefficient. -/
def isCertificate12 (A L : List (ℕ × ℤ)) (d : ℤ) (r : ℕ) : Prop :=
  (List.range 12).map (productCoeff12 A L) =
    (List.range 12).map fun k => if 0 = k then d * (r : ℤ) else 0

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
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

/-- Let `pi^12` fix `Q`, and let `A L = d r` modulo `t^12 - 1`.

Then `A` turns the ate divisor of `L` into `d` times Miller's divisor of `r`. -/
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

variable {K : Type*} [Field K]

/-- Two integer powers congruent modulo `r` agree on an `r`-th root of unity. -/
private theorem zpow_eq_of_modEq {x : K} {r : ℕ} (hr : x ^ r = 1)
    {a b : ℤ} (h : a ≡ b [ZMOD (r : ℤ)]) : x ^ a = x ^ b := by
  -- At `x = 0`, the hypothesis forces `r = 0`, so `a = b`.
  by_cases hx : x = 0
  · subst hx
    obtain rfl : r = 0 := by
      by_contra h0
      simp [zero_pow h0] at hr
    rw [Int.ModEq, Nat.cast_zero, Int.emod_zero, Int.emod_zero] at h
    rw [h]
  obtain ⟨k, hk⟩ := h.dvd
  rw [← sub_add_cancel b a, hk, zpow_add₀ hx, zpow_mul, zpow_natCast, hr, one_zpow, one_mul]

/-- From `x^a = y^d`, the values raised to `N` are powers of each other. -/
theorem reduced_pow_eq_of_zpow_eq
    -- Values `x` and `y` before the final exponentiation, and the exponents.
    {x y : K} {r N c ci : ℕ} {a d : ℤ}
    -- Both unreduced values are nonzero.
    (hx : x ≠ 0) (hy : y ≠ 0)
    -- Raising any nonzero field element to `N` lands in the `r`-th roots of unity.
    (hkill : ∀ z : K, z ≠ 0 → (z ^ N) ^ r = 1)
    -- Unreduced power relation `x^a = y^d`.
    (hrel : x ^ a = y ^ d)
    -- An integer `dInv`.
    (dInv : ℤ)
    -- `dInv` inverts `d` modulo `r`.
    (hu : d * dInv ≡ 1 [ZMOD (r : ℤ)])
    -- `c` equals `a * dInv` modulo `r`.
    (hc : a * dInv ≡ c [ZMOD (r : ℤ)])
    -- `ci` inverts `c` modulo `r`.
    (hi : (c : ℤ) * ci ≡ 1 [ZMOD (r : ℤ)]) :
    -- Both reduced power laws hold.
    y ^ N = (x ^ N) ^ c ∧ x ^ N = (y ^ N) ^ ci := by
  have step (z : K) (b : ℤ) : (z ^ N) ^ b = (z ^ b) ^ N := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h1 := zpow_eq_of_modEq (hkill y hy) hu
  have h2 := zpow_eq_of_modEq (hkill x hx) hc
  rw [zpow_one, zpow_mul, step, ← hrel] at h1
  rw [zpow_mul, step, zpow_natCast] at h2
  have he := h1.symm.trans h2
  refine ⟨he, ?_⟩
  have h3 := zpow_eq_of_modEq (hkill x hx) hi
  rw [zpow_one, zpow_mul, zpow_natCast, zpow_natCast, ← he] at h3
  exact h3.symm

end Powers

end EthLib.Cryptography.Miller
