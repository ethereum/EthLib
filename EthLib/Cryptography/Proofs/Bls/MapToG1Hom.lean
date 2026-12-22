module

public import EthLib.Cryptography.Proofs.Bls.G1Group
public import EthLib.Cryptography.Proofs.Bls.MapToG1

/-!
# Proofs: the RFC 9380 G1 11-isogeny is a group homomorphism with a dual

The 11-isogeny of RFC 9380 Appendix E.2 lifts `MapToCurve.isoMapG1` to a group homomorphism.

It maps `E' : y^2 = x^3 + A' * x + B'` to `E : y^2 = x^3 + 4`, with an explicit Vélu dual.

Both compositions are multiplication by 11, and both rational kernels have exact order 11.
-/

namespace EthLib.Cryptography.Bls.MapToCurve

open EthLib.Cryptography.Bls
open WeierstrassCurve.Affine

noncomputable section

-- Both maps have the form (n / g^2, y * m / g^3), with poles at the roots of g.
--
-- The proof first extends a finite table of translates by polynomial interpolation.
--
-- It then uses the resulting group laws to compare the two composites with [11].
private abbrev K := ZMod Fp.modulus

private def curve (A B : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, A, B⟩

private abbrev Pt (A B : K) := (curve A B).Point

variable {A B a b x y z t : K}

private def px : Pt A B → K
  | .zero => 0
  | .some x _ _ => x

private def py : Pt A B → K
  | .zero => 0
  | .some _ y _ => y

private theorem eqn (h : (curve A B).Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  simpa only [equation_iff, curve, zero_mul, add_zero] using h.1

private theorem smooth (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (e : y ^ 2 = x ^ 3 + A * x + B) : (curve A B).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp only [curve, zero_mul, mul_zero, add_zero, sub_zero]
  refine ⟨e, or_iff_not_imp_left.mpr ?_⟩
  intro hx hy
  have ha : A = -3 * x ^ 2 := by linear_combination -(not_not.mp hx)
  have hb : B = y ^ 2 + 2 * x ^ 3 := by rw [ha] at e; linear_combination -e
  apply hd
  rw [ha, hb]
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by decide)
  linear_combination 27 * y * (y ^ 2 + 4 * x ^ 3) * hy

private theorem negOrd (A B x y : K) : (curve A B).negY x y = -y := by
  simp only [negY, curve, zero_mul, sub_zero]

private theorem samePt {h : (curve A B).Nonsingular x y} {j : (curve A B).Nonsingular z t}
    (hx : x = z) (hy : y = t) : Point.some x y h = Point.some z t j := by
  subst z t
  rfl

private theorem abscissa {P Q : Pt A B} (hp : P ≠ 0) (hq : Q ≠ 0) :
    px P = px Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some _ _ _ => exact Point.X_eq_iff

private theorem opposite {P : Pt A B} : px (-P) = px P ∧ py (-P) = -py P := by
  cases P with
  | zero => exact ⟨rfl, (neg_zero : -(0 : K) = 0).symm⟩
  | some x y h => exact ⟨rfl, negOrd A B x y⟩

private theorem onCurve {P : Pt A B} (hp : P ≠ 0) :
    py P ^ 2 = px P ^ 3 + A * px P + B := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ h => exact eqn h

private def ev (l : List K) (x : K) := l.foldr (fun c r => c + x * r) 0

private theorem ev_cons (a : K) (l : List K) (x : K) :
    ev (a :: l) x = a + x * ev l x := rfl

private theorem ev_nil (x : K) : ev [] x = 0 := rfl

private structure Formula (A B a b : K) where
  n : List K
  m : List K
  g : List K
  dn : n.length = 12
  dm : m.length = 16
  dg : g.length = 6
  hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  cop : ∀ x, ev g x = 0 → ev n x ≠ 0
  valid : ∀ x, (x ^ 3 + A * x + B) * ev m x ^ 2 =
    ev n x ^ 3 + a * ev n x * ev g x ^ 4 + b * ev g x ^ 6

namespace Formula

variable (f : Formula A B a b)

private theorem lands (h : (curve A B).Nonsingular x y) (hg : ev f.g x ≠ 0) :
    (curve a b).Nonsingular (ev f.n x / ev f.g x ^ 2) (y * ev f.m x / ev f.g x ^ 3) := by
  apply smooth f.hd
  field_simp
  rw [eqn h]
  linear_combination f.valid x

private def send : Pt A B → Pt a b
  | .zero => 0
  | .some x _ h => if hg : ev f.g x = 0 then 0 else .some _ _ (f.lands h hg)

private theorem pole (h : (curve A B).Nonsingular x y) (hg : ev f.g x = 0) :
    f.send (.some x y h) = 0 := by rw [send, dite_eq_left hg]

private theorem regular (h : (curve A B).Nonsingular x y) (hg : ev f.g x ≠ 0) :
    f.send (.some x y h) = .some _ _ (f.lands h hg) := by rw [send, dite_eq_right hg]

private theorem neg (P : Pt A B) : f.send (-P) = -f.send P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    by_cases hg : ev f.g x = 0
    · rw [f.pole _ hg, f.pole _ hg, neg_zero]
    rw [f.regular _ hg, f.regular _ hg, Point.neg_some]
    apply samePt rfl
    rw [negOrd, negOrd, neg_mul, neg_div]

end Formula

-- Restricted polynomials on the affine curve, with weights two and three for x and y.
section
open Polynomial

private def Low (n k : ℕ) (p : Polynomial K) := p = 0 ∨ 2 * p.natDegree + k ≤ n

private def Wt (n : ℕ) (f : Pt A B → K) :=
  ∃ p q : Polynomial K, Low n 0 p ∧ Low n 3 q ∧
    ∀ P, P ≠ 0 → f P = p.eval (px P) + py P * q.eval (px P)

namespace Low
variable {n m i j : ℕ} {p q : Polynomial K}

private theorem up (h : Low n i p) (hn : n ≤ m) : Low m i p :=
  h.imp_right (fun e => e.trans hn)

private theorem sum (hp : Low n i p) (hq : Low n i q) : Low n i (p + q) := by
  rcases hp with hp | hp
  · rwa [hp, zero_add]
  rcases hq with hq | hq
  · rw [hq, add_zero]; exact Or.inr hp
  have := natDegree_add_le p q
  right; omega

private theorem neg (hp : Low n i p) : Low n i (-p) := by
  simp only [Low, neg_eq_zero, natDegree_neg] at hp ⊢
  exact hp

private theorem prod (hp : Low n i p) (hq : Low m j q) : Low (n + m) (i + j) (p * q) := by
  rcases hp with hp | hp
  · left; rw [hp, zero_mul]
  rcases hq with hq | hq
  · left; rw [hq, mul_zero]
  have := natDegree_mul_le (p := p) (q := q)
  right; omega

private theorem cubic (hp : Low n 6 p) (A B : K) :
    Low n 0 (p * (X ^ 3 + C A * X + C B)) := by
  rcases hp with hp | hp
  · left; rw [hp, zero_mul]
  have hc : (X ^ 3 + C A * X + C B).natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    apply natDegree_add_le_of_degree_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  have := natDegree_mul_le (p := p) (q := X ^ 3 + C A * X + C B)
  right; omega

end Low

namespace Wt
variable {n m : ℕ} {f g : Pt A B → K}

private theorem up (h : Wt n f) (hn : n ≤ m) : Wt m f := by
  obtain ⟨p, q, hp, hq, he⟩ := h
  exact ⟨p, q, hp.up hn, hq.up hn, he⟩

private theorem const (c : K) : Wt 0 (fun _ : Pt A B => c) :=
  ⟨C c, 0, Or.inr (by simp), Or.inl rfl, by intros; simp⟩

private theorem xw : Wt 2 (px (A := A) (B := B)) :=
  ⟨X, 0, Or.inr (by simp), Or.inl rfl, by intros; simp⟩

private theorem yw : Wt 3 (py (A := A) (B := B)) :=
  ⟨0, 1, Or.inl rfl, Or.inr (by simp), by intros; simp⟩

private theorem add (h : Wt n f) (k : Wt m g) : Wt (max n m) (fun P => f P + g P) := by
  obtain ⟨p, q, hp, hq, he⟩ := h.up (le_max_left n m)
  obtain ⟨r, s, hr, hs, hj⟩ := k.up (le_max_right n m)
  refine ⟨_, _, hp.sum hr, hq.sum hs, fun P hz => ?_⟩
  simp only [he P hz, hj P hz, eval_add]
  ring

private theorem neg (h : Wt n f) : Wt n (fun P => -f P) := by
  obtain ⟨p, q, hp, hq, he⟩ := h
  refine ⟨_, _, hp.neg, hq.neg, fun P hz => ?_⟩
  simp only [he P hz, eval_neg]
  ring

private theorem sub (h : Wt n f) (k : Wt m g) : Wt (max n m) (fun P => f P - g P) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

private theorem mul (h : Wt n f) (k : Wt m g) : Wt (n + m) (fun P => f P * g P) := by
  obtain ⟨p, q, hp, hq, he⟩ := h
  obtain ⟨r, s, hr, hs, hj⟩ := k
  refine ⟨_, _, (hp.prod hr).sum ((hq.prod hs).cubic A B),
    (hp.prod hs).sum (hq.prod hr), fun P hz => ?_⟩
  simp only [he P hz, hj P hz, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination q.eval (px P) * s.eval (px P) * onCurve hz

private theorem pow (h : Wt n f) (k : ℕ) : Wt (n * k) (fun P => f P ^ k) := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_zero]; exact const 1
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul h

end Wt

-- A long orbit supplies distinct abscissas and both signs at every test value.
private def Long {G : Type} [AddCommGroup G] (T : G) :=
  ∀ ⦃i j : ℕ⦄, i < 52437899 → j < 52437899 → i • T = j • T → i = j

private theorem Long.nz {G : Type} [AddCommGroup G] {T : G} (h : Long T)
    {i : ℕ} (hi : 0 < i) (hk : i < 52437899) : i • T ≠ 0 := by
  intro e
  exact hi.ne' (h hk (j := 0) (by decide) (e.trans (zero_smul ℕ T).symm))

private theorem Long.opp {G : Type} [AddCommGroup G] {T : G} (h : Long T)
    {i j : ℕ} (hi : 0 < i + j) (hk : i + j < 52437899) : i • T ≠ -(j • T) := by
  intro e
  exact h.nz hi hk (by rw [add_smul, e, neg_add_cancel])

private theorem interpolate {T : Pt A B} (ht : Long T) {r n d : ℕ}
    (hs : 2 * (r + n) < 52437899) (hd : d < 2 * n) {f : Pt A B → K} (hf : Wt d f)
    (h : ∀ i : ℕ, r < i → i ≤ r + n → f (i • T) = 0 ∧ f (-(i • T)) = 0) :
    ∀ P, P ≠ 0 → f P = 0 := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  let u (i : Fin n) := r + i.val + 1
  have hu (i : Fin n) : r < u i ∧ u i ≤ r + n := by unfold u; omega
  have nz (i : Fin n) : u i • T ≠ 0 := ht.nz (by have := hu i; omega) (by have := hu i; omega)
  let w (i : Fin n) := px (u i • T)
  have hw : Function.Injective w := by
    intro i j e
    have := hu i
    have := hu j
    rcases (abscissa (nz i) (nz j)).mp e with eq | eq
    · have hij := ht (by omega) (by omega) eq
      unfold u at hij
      exact Fin.ext (by omega)
    exact (ht.opp (by omega) (by omega) eq).elim
  have z (i : Fin n) : p.eval (w i) = 0 ∧ q.eval (w i) = 0 := by
    obtain ⟨hi, hj⟩ := hu i
    obtain ⟨e, k⟩ := h _ hi hj
    have ho := opposite (P := u i • T)
    have hy : py (u i • T) ≠ 0 := by
      intro hy
      apply ht.opp (i := u i) (j := u i) (by omega) (by omega)
      have hn := nz i
      generalize u i • T = R at hn hy ⊢
      cases R with
      | zero => exact (hn rfl).elim
      | some x y j =>
        change y = 0 at hy
        rw [Point.neg_some]
        exact samePt rfl (by rw [negOrd, hy, neg_zero])
    rw [he _ (nz i)] at e
    rw [he _ (neg_ne_zero.mpr (nz i)), ho.1, ho.2] at k
    unfold w
    have h2 : (2 : K) ≠ 0 := by decide
    constructor
    · apply mul_left_cancel₀ h2; linear_combination e + k
    apply mul_left_cancel₀ (mul_ne_zero h2 hy)
    linear_combination e - k
  have ep : p = 0 := hp.elim id fun hp =>
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hw (fun i => (z i).1)
      (by rw [Fintype.card_fin]; omega)
  have eq : q = 0 := hq.elim id fun hq =>
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hw (fun i => (z i).2)
      (by rw [Fintype.card_fin]; omega)
  intro P hP
  rw [he _ hP, ep, eq, eval_zero, mul_zero, add_zero]

end

private def form (u v : K) : List K → K
  | [] => 0
  | a :: l => a * v ^ l.length + u * form u v l

private theorem form_eq (u : K) {v : K} (hv : v ≠ 0) (l : List K) :
    form u v l = ev l (u / v) * v ^ (l.length - 1) := by
  induction l with
  | nil => rw [form, ev_nil, zero_mul]
  | cons c l ih =>
    rw [form, ih, ev_cons, List.length_cons, Nat.add_sub_cancel]
    cases l with
    | nil => simp only [ev_nil, zero_mul, mul_zero, add_zero]
    | cons e l =>
      rw [List.length_cons, Nat.add_sub_cancel, pow_succ]
      field_simp

private theorem wt_form {d : ℕ} {u v : Pt A B → K} (hu : Wt d u) (hv : Wt d v)
    (l : List K) : Wt (d * (l.length - 1)) (fun P => form (u P) (v P) l) := by
  induction l with
  | nil => simpa only [form, List.length_nil, Nat.zero_sub, Nat.mul_zero] using
      (Wt.const (A := A) (B := B) 0)
  | cons c l ih =>
    simp only [form, List.length_cons, Nat.add_sub_cancel]
    cases l with
    | nil =>
      simp only [form, mul_zero, add_zero, List.length_nil, pow_zero, mul_one]
      exact Wt.const _
    | cons e l =>
      rw [List.length_cons, Nat.add_sub_cancel] at ih
      exact (((Wt.const _).mul (hv.pow _)).add (hu.mul ih)).up (by
        simp only [List.length_cons, Nat.mul_succ, Nat.zero_add]; omega)

private theorem wt_ev (l : List K) : Wt (2 * (l.length - 1))
    (fun P : Pt A B => ev l (px P)) := by
  have h := wt_form (Wt.xw (A := A) (B := B)) ((Wt.const 1).up (by decide)) l
  simpa only [form_eq _ one_ne_zero, div_one, one_pow, mul_one] using h

private def shift (A B z t n m g : K) :=
  (n + z * g ^ 2) * (n * z + A * g ^ 2) + 2 * B * g ^ 4 - 2 * m * t * g

private def gap (z n g : K) := (n - z * g ^ 2) ^ 2

private theorem translated {P S : Pt A B} (hp : P ≠ 0) (hs : S ≠ 0)
    (hx : px P ≠ px S) : P + S ≠ 0 ∧
    px (P + S) = shift A B (px S) (py S) (px P) (py P) 1 / gap (px S) (px P) 1 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases S with
    | zero => exact (hs rfl).elim
    | some z t k =>
      change x ≠ z at hx
      rw [Point.add_of_X_ne hx]
      refine ⟨Point.some_ne_zero _, ?_⟩
      simp only [px, py, addX, slope_of_X_ne hx, shift, gap, curve, zero_mul, add_zero,
        sub_zero, one_pow, mul_one]
      field_simp
      linear_combination eqn h + eqn k

private def Away {G : Type} [AddCommGroup G] (P Q : G) := P ≠ Q ∧ P ≠ -Q

private theorem diffX {P S : Pt A B} (hp : P ≠ 0) (hs : S ≠ 0) (h : Away P S) :
    px P ≠ px S := fun e => ((abscissa hp hs).mp e).elim h.1 h.2

private theorem shifted {P S : Pt A B} (hs : S ≠ 0) (h : Away P S)
    {n m g : K} (hg : g ≠ 0) (hp : P ≠ 0) (hx : px P = n / g ^ 2)
    (hy : py P = m / g ^ 3) : gap (px S) n g ≠ 0 ∧ P + S ≠ 0 ∧
    px (P + S) = shift A B (px S) (py S) n m g / gap (px S) n g := by
  have hn := diffX hp hs h
  have hz : n - px S * g ^ 2 ≠ 0 := sub_ne_zero.mpr fun e =>
    hn (hx.trans ((div_eq_iff (pow_ne_zero 2 hg)).mpr e))
  obtain ⟨ha, he⟩ := translated hp hs hn
  refine ⟨pow_ne_zero 2 hz, ha, ?_⟩
  rw [he, hx, hy, shift, gap, shift, gap]
  simp only [one_pow, mul_one]
  field_simp

namespace Formula
variable (f : Formula A B a b)

private theorem coords {P : Pt A B} (hp : P ≠ 0) (hf : f.send P ≠ 0) :
    ev f.g (px P) ≠ 0 ∧ px (f.send P) = ev f.n (px P) / ev f.g (px P) ^ 2 ∧
    py (f.send P) = py P * ev f.m (px P) / ev f.g (px P) ^ 3 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hg : ev f.g x ≠ 0 := fun e => hf (f.pole h e)
    rw [f.regular h hg]
    exact ⟨hg, rfl, rfl⟩

private theorem shiftedImage {P : Pt A B} {S : Pt a b} (hp : P ≠ 0) (hs : S ≠ 0)
    (h : Away (f.send P) S) :
    gap (px S) (ev f.n (px P)) (ev f.g (px P)) ≠ 0 ∧ f.send P + S ≠ 0 ∧
    px (f.send P + S) = shift a b (px S) (py S) (ev f.n (px P))
      (py P * ev f.m (px P)) (ev f.g (px P)) / gap (px S) (ev f.n (px P)) (ev f.g (px P)) := by
  by_cases hz : f.send P = 0
  · have hg : ev f.g (px P) = 0 := by
      cases P with
      | zero => exact (hp rfl).elim
      | some x y j =>
        by_contra he
        rw [f.regular j he] at hz
        exact Point.some_ne_zero _ hz
    have hn := f.cop _ hg
    rw [hz, zero_add, shift, gap, hg]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero]
    refine ⟨pow_ne_zero 2 hn, hs, ?_⟩
    field_simp
  obtain ⟨hg, hx, hy⟩ := f.coords hp hz
  exact shifted hs h hg hz hx hy

end Formula

private theorem wt_shift {d : ℕ} {n m g : Pt A B → K} (hn : Wt (2 * d) n)
    (hm : Wt (3 * d) m) (hg : Wt d g) (a b z t : K) :
    Wt (4 * d) (fun P => shift a b z t (n P) (m P) (g P)) ∧
    Wt (4 * d) (fun P => gap z (n P) (g P)) := by
  have hz := (Wt.const z).mul (hg.pow 2)
  have hu := (hn.add hz).mul ((hn.mul (Wt.const z)).add ((Wt.const a).mul (hg.pow 2)))
  have hv := ((Wt.const (2 * b)).mul (hg.pow 4))
  have hw := (((Wt.const 2).mul hm).mul (Wt.const t)).mul hg
  exact ⟨((hu.add hv).sub hw).up (by omega), ((hn.sub hz).pow 2).up (by omega)⟩

namespace Formula
variable (f : Formula A B a b)

-- Cross product for the abscissas of f(P + S) and f(P) + f(S).
private def test (S P : Pt A B) :=
  let u := shift A B (px S) (py S) (px P) (py P) 1
  let v := gap (px S) (px P) 1
  let w := shift a b (px (f.send S)) (py (f.send S)) (ev f.n (px P))
    (py P * ev f.m (px P)) (ev f.g (px P))
  let r := gap (px (f.send S)) (ev f.n (px P)) (ev f.g (px P))
  form u v f.n * r - w * (v * form u v f.g ^ 2)

private theorem testWeight (S : Pt A B) : Wt 88 (f.test S) := by
  obtain ⟨hu, hv⟩ := wt_shift (A := A) (B := B) (d := 1) Wt.xw Wt.yw
    ((Wt.const 1).up (by decide)) A B (px S) (py S)
  obtain ⟨hw, hr⟩ := wt_shift (A := A) (B := B) (d := 11)
    ((wt_ev f.n).up (by rw [f.dn]))
    ((Wt.yw.mul (wt_ev f.m)).up (by rw [f.dm]))
    ((wt_ev f.g).up (by rw [f.dg]; decide)) a b (px (f.send S)) (py (f.send S))
  exact (((wt_form hu hv f.n).mul hr).sub
    (hw.mul (hv.mul ((wt_form hu hv f.g).pow 2)))).up (by rw [f.dn, f.dg]; decide)

private theorem testZero {P S : Pt A B} (hp : P ≠ 0) (hs : S ≠ 0) (hfs : f.send S ≠ 0)
    (h : Away P S) (k : Away (f.send P) (f.send S)) : f.test S P = 0 ↔
    f.send (P + S) = f.send P + f.send S ∨ f.send (P + S) = -(f.send P + f.send S) := by
  obtain ⟨hr, hb, hw⟩ := f.shiftedImage hp hfs k
  have hd := diffX hp hs h
  obtain ⟨ha, hu⟩ := translated hp hs hd
  have hv : gap (px S) (px P) 1 ≠ 0 := by
    rw [gap, one_pow, mul_one]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hd)
  unfold test
  dsimp only
  rw [form_eq _ hv, form_eq _ hv, ← hu, f.dn, f.dg]
  generalize gap (px S) (px P) 1 = v at hv ⊢
  generalize P + S = R at ha ⊢
  by_cases hj : f.send R = 0
  · have hg : ev f.g (px R) = 0 := by
      cases R with
      | zero => exact (ha rfl).elim
      | some x y h =>
        by_contra e
        rw [f.regular h e] at hj
        exact Point.some_ne_zero _ hj
    have hn := f.cop _ hg
    rw [hj, hg, zero_mul, zero_pow (by decide), mul_zero, mul_zero, sub_zero]
    exact iff_of_false (mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hv)) hr)
      (not_or.mpr ⟨hb.symm, (neg_ne_zero.mpr hb).symm⟩)
  obtain ⟨hg, he, _⟩ := f.coords ha hj
  rw [← abscissa hj hb, he, hw, div_eq_div_iff (pow_ne_zero _ hg) hr, sub_eq_zero]
  generalize ev f.n (px R) = n
  generalize ev f.g (px R) = g
  generalize gap (px (f.send S)) (ev f.n (px P)) (ev f.g (px P)) = r
  generalize shift a b (px (f.send S)) (py (f.send S)) (ev f.n (px P))
    (py P * ev f.m (px P)) (ev f.g (px P)) = w
  change n * v ^ 11 * r = w * (v * (g * v ^ 5) ^ 2) ↔ _
  rw [show n * v ^ 11 * r = n * r * v ^ 11 by ring,
    show w * (v * (g * v ^ 5) ^ 2) = w * g ^ 2 * v ^ 11 by ring]
  exact mul_left_inj' (pow_ne_zero _ hv)

private def TestAt (S : Pt A B) := ∀ P, P ≠ 0 → f.test S P = 0

private theorem testAt {S T : Pt A B} (ht : Long T) (hs : S ≠ 0) (hfs : f.send S ≠ 0)
    {r : ℕ} (hr : r ≤ 1000)
    (hh : ∀ i : ℕ, r < i → i ≤ r + 45 → Away (i • T) S ∧ Away (f.send (i • T)) (f.send S) ∧
      f.send (i • T + S) = f.send (i • T) + f.send S ∧
      f.send (-(i • T) + S) = -(f.send (i • T)) + f.send S) : f.TestAt S := by
  apply interpolate (r := r) (n := 45) (d := 88) ht (by omega) (by decide) (f.testWeight S)
  intro i hi hj
  have hp := ht.nz (i := i) (by omega) (by omega)
  obtain ⟨h, k, e, j⟩ := hh i hi hj
  have hn : Away (-(i • T)) S := ⟨fun q => h.2 (neg_eq_iff_eq_neg.mp q),
    fun q => h.1 (neg_injective q)⟩
  have kn : Away (f.send (-(i • T))) (f.send S) := by
    rw [f.neg]
    exact ⟨fun q => k.2 (neg_eq_iff_eq_neg.mp q), fun q => k.1 (neg_injective q)⟩
  exact ⟨(f.testZero hp hs hfs h k).mpr (Or.inl e),
    (f.testZero (neg_ne_zero.mpr hp) hs hfs hn kn).mpr (Or.inl (by rw [j, f.neg]))⟩

end Formula

-- Each forbidden equality removes at most one index, so twelve suffice for all chords.
private def Most (n : ℕ) (p : ℕ → Prop) :=
  ∃ s : Finset ℕ, s.card ≤ n ∧ ∀ i : ℕ, 0 < i → i ≤ 12 → i ∉ s → p i

namespace Most
variable {n m : ℕ} {p q : ℕ → Prop} {G : Type} [AddCommGroup G] {T : G}

private theorem both (h : Most n p) (k : Most m q) : Most (n + m) (fun i => p i ∧ q i) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, k⟩ := k
  refine ⟨s ∪ t, (Finset.card_union_le s t).trans (Nat.add_le_add hs ht), ?_⟩
  exact fun i a b e => ⟨h i a b (fun u => e (Finset.mem_union_left _ u)),
    k i a b (fun u => e (Finset.mem_union_right _ u))⟩

private theorem pick (h : Most n p) (hn : n < 12) : ∃ i : ℕ, 0 < i ∧ i ≤ 12 ∧ p i := by
  obtain ⟨s, hs, h⟩ := h
  by_contra he
  have sub : Finset.Icc 1 12 ⊆ s := by
    intro i hi
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp hi
    exact by_contra fun e => he ⟨i, a, b, h i a b e⟩
  have := Finset.card_le_card sub
  rw [Nat.card_Icc] at this
  omega

private theorem single (h : ∀ i j : ℕ, 0 < i → i ≤ 12 → 0 < j → j ≤ 12 →
    ¬p i → ¬p j → i = j) : Most 1 p := by
  classical
  refine ⟨(Finset.Icc 1 12).filter (fun i => ¬p i), Finset.card_le_one.mpr ?_, ?_⟩
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
    exact h i j hi.1.1 hi.1.2 hj.1.1 hj.1.2 hi.2 hj.2
  exact fun i a b e => by_contra fun he => e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a, b⟩, he⟩)

private theorem avoid (ht : Long T) (S P : G) : Most 1 (fun i => S + i • T ≠ P) := by
  apply single
  intro i j _ hi _ hj hi' hj'
  exact ht (by omega) (by omega) (add_left_cancel ((not_not.mp hi').trans (not_not.mp hj').symm))

private theorem away (ht : Long T) (P S : G) : Most 2 (fun i => Away P (S + i • T)) := by
  obtain ⟨s, hs, h⟩ := (avoid ht S P).both (avoid ht S (-P))
  refine ⟨s, hs, fun i hi hj e => ?_⟩
  obtain ⟨a, b⟩ := h i hi hj e
  exact ⟨a.symm, fun k => b (neg_eq_iff_eq_neg.mp k.symm)⟩

private theorem refl (ht : Long T) (P S : G) :
    Most 1 (fun i => P + i • T ≠ -(S + i • T)) := by
  apply single
  intro i j _ hi _ hj e k
  have he := not_not.mp e
  have hk := not_not.mp k
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  apply ht (by omega) (by omega)
  rw [mul_smul, mul_smul, two_smul, two_smul]
  have eq (m : G) (h : P + m = -(S + m)) : m + m = -(P + S) := by
    rw [← add_eq_zero_iff_eq_neg, show m + m + (P + S) = P + m + (S + m) by abel,
      h, neg_add_cancel]
  exact (eq _ he).trans (eq _ hk).symm

private theorem block (ht : Long T) (S : G) : Most 1
    (fun i => ∀ j : ℕ, 45 * i < j → j ≤ 45 * i + 45 → j • T ≠ S) := by
  apply single
  intro i j _ hi _ hj h k
  push Not at h k
  obtain ⟨m, a, b, e⟩ := h
  obtain ⟨n, c, d, g⟩ := k
  have := ht (by omega) (by omega) (e.trans g.symm)
  omega

end Most

namespace Formula
variable (f : Formula A B a b) {T : Pt A B} {U : Pt a b}

private theorem signTest {P S : Pt A B} (hp : P ≠ 0) (hs : S ≠ 0) (hf : f.send S ≠ 0)
    (hw : f.TestAt S) (h : Away P S) (k : Away (f.send P) (f.send S)) :
    f.send (P + S) = f.send P + f.send S ∨ f.send (P + S) = -(f.send P + f.send S) :=
  (f.testZero hp hs hf h k).mp (hw _ hp)

-- Comparing (P, S + iT) and (P + S, iT) matches image sums up to sign, with at most one flip.
private theorem checkShift (ht : Long T) (hu : Long U) (S : Pt A B)
    (h : ∀ i : ℕ, 0 < i → i ≤ 12 → f.send (i • T) = i • U ∧ f.TestAt (i • T) ∧
      f.send (S + i • T) = f.send S + i • U ∧
      (S + i • T ≠ 0 → f.send (S + i • T) ≠ 0 → f.TestAt (S + i • T))) (P : Pt A B) :
    f.send (P + S) = f.send P + f.send S := by
  by_cases hp : P = 0
  · rw [hp, zero_add, show f.send 0 = 0 from rfl, zero_add]
  by_cases hk : P + S = 0
  · rw [add_eq_zero_iff_eq_neg.mp hk, neg_add_cancel, f.neg, neg_add_cancel]; rfl
  have h1 := (Most.avoid ht S 0).both (Most.avoid hu (f.send S) 0)
  have h2 := (Most.away ht P S).both (Most.away hu (f.send P) (f.send S))
  have h3 := (Most.away ht (P + S) 0).both (Most.away hu (f.send (P + S)) 0)
  have h4 := Most.refl hu (f.send (P + S)) (f.send P + f.send S)
  obtain ⟨i, hi, hj, ⟨hs, hv⟩, ⟨a, b⟩, ⟨c, d⟩, he⟩ :=
    (h1.both (h2.both (h3.both h4))).pick (by decide)
  obtain ⟨e, t, g, k⟩ := h i hi hj
  have hz : f.send (S + i • T) ≠ 0 := by rw [g]; exact hv
  rw [zero_add] at c d
  rw [← g] at b
  rw [← e] at d
  have l := f.signTest hp hs hz (k hs hz) a b
  have r := f.signTest hk (ht.nz hi (by omega)) (by rw [e]; exact hu.nz hi (by omega)) t c d
  rw [g, ← add_assoc, ← add_assoc] at l
  rw [e] at r
  rcases l with l | l <;> rcases r with r | r
  · exact add_right_cancel (r.symm.trans l)
  · exact (he (neg_eq_iff_eq_neg.mp (r.symm.trans l))).elim
  · exact (he (r.symm.trans l)).elim
  exact add_right_cancel (neg_injective (r.symm.trans l))

private def Start (T : Pt A B) (U : Pt a b) :=
  ∀ i : ℕ, 0 < i → i ≤ 71 → f.send (i • T) = i • U

-- Testing iT uses 45 pairs at i+1..i+45, needing indices at most 2i+45 <= 71 for i <= 13.
private theorem firstTests (ht : Long T) (hu : Long U) (e : f.Start T U)
    (i : ℕ) (hi : 0 < i) (hj : i ≤ 13) : f.TestAt (i • T) := by
  have h := e i hi (by omega)
  apply f.testAt ht (ht.nz hi (by omega)) (by rw [h]; exact hu.nz hi (by omega))
    (r := i) (by omega)
  intro j hji hj'
  have away {G : Type} [AddCommGroup G] {R : G} (w : Long R) : Away (j • R) (i • R) :=
    ⟨fun k => hji.ne' (w (by omega) (by omega) k), w.opp (by omega) (by omega)⟩
  rw [h, e j (by omega) (by omega)]
  refine ⟨away ht, away hu, ?_, ?_⟩
  · rw [← add_smul, ← add_smul, e _ (by omega) (by omega)]
  rw [neg_add_eq_sub, neg_add_eq_sub, ← neg_sub, ← neg_sub (j • U),
    sub_eq_add_neg, sub_eq_add_neg, ← sub_nsmul _ hji.le, ← sub_nsmul _ hji.le,
    f.neg, e _ (by omega) (by omega)]

private theorem along (ht : Long T) (hu : Long U) (e : f.Start T U) (P : Pt A B) (n : ℕ) :
    f.send (P + n • T) = f.send P + n • U := by
  have hT : f.send T = U := by simpa only [one_smul] using e 1 (by decide) (by decide)
  have step (Q : Pt A B) : f.send (Q + T) = f.send Q + f.send T := by
    apply f.checkShift ht hu T _ Q
    intro i hi hj
    refine ⟨e i hi (by omega), f.firstTests ht hu e i hi (by omega), ?_, fun _ _ => ?_⟩
    · rw [add_comm T, hT, add_comm U, ← succ_nsmul, ← succ_nsmul, e _ (by omega) (by omega)]
    rw [add_comm T, ← succ_nsmul]
    exact f.firstTests ht hu e _ (by omega) (by omega)
  induction n with
  | zero => rw [zero_smul ℕ T, zero_smul ℕ U, add_zero, add_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← add_assoc, step, ih, hT, add_assoc]

-- Once translation by T holds everywhere, pick a block avoiding equal-abscissa chords.
private theorem allTests (ht : Long T) (hu : Long U) (e : f.Start T U)
    (S : Pt A B) (hs : S ≠ 0) (hf : f.send S ≠ 0) : f.TestAt S := by
  have h1 := (Most.block ht S).both (Most.block ht (-S))
  have h2 := (Most.block hu (f.send S)).both (Most.block hu (-f.send S))
  obtain ⟨i, hi, hj, ⟨a, b⟩, c, d⟩ := (h1.both h2).pick (by decide)
  apply f.testAt ht hs hf (r := 45 * i) (by omega)
  intro j j1 j2
  have he : f.send (j • T) = j • U := by
    simpa only [zero_add, show f.send 0 = 0 from rfl] using f.along ht hu e 0 j
  rw [he]
  refine ⟨⟨a j j1 j2, b j j1 j2⟩, ⟨c j j1 j2, d j j1 j2⟩, ?_, ?_⟩
  · rw [add_comm, f.along ht hu e, add_comm]
  have g := f.along ht hu e (-S) j
  rw [f.neg] at g
  rw [show -(j • T) + S = -(-S + j • T) by abel, f.neg, g]
  abel

private def hom (ht : Long T) (hu : Long U) (e : f.Start T U) : Pt A B →+ Pt a b where
  toFun := f.send
  map_zero' := rfl
  map_add' P S := by
    apply f.checkShift ht hu S _ P
    intro i hi hj
    exact ⟨e i hi (by omega), f.firstTests ht hu e i hi (by omega),
      f.along ht hu e S i, f.allTests ht hu e _⟩

end Formula

-- Keep denominators unexpanded, requiring nonvanishing only on the common affine domain.
private def RatOn (D : Pt A B → Prop) (n : ℕ) (f : Pt A B → K) :=
  ∃ u v : Pt A B → K, Wt n u ∧ Wt n v ∧ ∀ P, D P → v P ≠ 0 ∧ f P = u P / v P

private def PairOn (D : Pt A B → Prop) (n : ℕ) (f : Pt A B → Pt a b) :=
  RatOn D n (fun P => px (f P)) ∧ RatOn D n (fun P => py (f P))

namespace RatOn
variable {D : Pt A B → Prop} {n m : ℕ} {f g : Pt A B → K}

private theorem up (h : RatOn D n f) (hn : n ≤ m) : RatOn D m f := by
  obtain ⟨u, v, a, b, e⟩ := h
  exact ⟨u, v, a.up hn, b.up hn, e⟩

private theorem cong (h : RatOn D n f) (e : ∀ P, D P → g P = f P) : RatOn D n g := by
  obtain ⟨u, v, a, b, k⟩ := h
  exact ⟨u, v, a, b, fun P hp => ⟨(k P hp).1, (e P hp).trans (k P hp).2⟩⟩

private theorem basic (h : Wt n f) : RatOn D n f :=
  ⟨f, fun _ => 1, h, (Wt.const 1).up (Nat.zero_le _), fun _ _ => ⟨one_ne_zero, (div_one _).symm⟩⟩

private theorem const (c : K) : RatOn D 0 (fun _ => c) := basic (Wt.const c)

private theorem neg (h : RatOn D n f) : RatOn D n (fun P => -f P) := by
  obtain ⟨u, v, a, b, e⟩ := h
  refine ⟨_, _, a.neg, b, fun P hp => ⟨(e P hp).1, ?_⟩⟩
  simp only [(e P hp).2, neg_div]

private theorem add (h : RatOn D n f) (k : RatOn D m g) : RatOn D (n + m) (fun P => f P + g P) := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨r, s, c, d, j⟩ := k
  refine ⟨_, _, ((a.mul d).add (b.mul c)).up (by omega), b.mul d, fun P hp => ?_⟩
  obtain ⟨hv, he⟩ := e P hp
  obtain ⟨hs, hj⟩ := j P hp
  exact ⟨mul_ne_zero hv hs, by simp only [he, hj]; field_simp⟩

private theorem sub (h : RatOn D n f) (k : RatOn D m g) :
    RatOn D (n + m) (fun P => f P - g P) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

private theorem mul (h : RatOn D n f) (k : RatOn D m g) :
    RatOn D (n + m) (fun P => f P * g P) := by
  obtain ⟨u, v, a, b, e⟩ := h
  obtain ⟨r, s, c, d, j⟩ := k
  refine ⟨_, _, a.mul c, b.mul d, fun P hp => ?_⟩
  exact ⟨mul_ne_zero (e P hp).1 (j P hp).1,
    by simp only [(e P hp).2, (j P hp).2, div_mul_div_comm]⟩

private theorem div (h : RatOn D n f) (k : RatOn D m g) (hz : ∀ P, D P → g P ≠ 0) :
    RatOn D (n + m) (fun P => f P / g P) := by
  obtain ⟨r, s, c, d, j⟩ := k
  simp only [div_eq_mul_inv]
  apply h.mul
  refine ⟨_, _, d, c, fun P hp => ?_⟩
  have he := hz P hp
  rw [(j P hp).2] at he
  exact ⟨fun e => he (by rw [e, zero_div]), by simp only [(j P hp).2, inv_div]⟩

private theorem pow (h : RatOn D n f) (k : ℕ) : RatOn D (n * k) (fun P => f P ^ k) := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_zero]; exact const 1
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul h

private theorem horner (h : RatOn D n f) (l : List K) :
    RatOn D (n * l.length) (fun P => ev l (f P)) := by
  induction l with
  | nil => simp only [ev_nil, List.length_nil, Nat.mul_zero]; exact const 0
  | cons a l ih =>
    simp only [ev_cons, List.length_cons, Nat.mul_succ]
    exact ((const a).add (h.mul ih)).up (by omega)

private theorem unique {T : Pt A B} (ht : Long T) (h : RatOn D n f) (k : RatOn D m g)
    (hd : n + m < 1200000)
    (e : ∀ i : ℕ, 0 < i → i ≤ 600000 → ∀ P, P = i • T ∨ P = -(i • T) → D P ∧ f P = g P) :
    ∀ P, P ≠ 0 → D P → f P = g P := by
  obtain ⟨u, v, a, b, j⟩ := h.sub k
  have he (i : ℕ) (hi : 0 < i) (hj : i ≤ 600000) (P : Pt A B)
      (hp : P = i • T ∨ P = -(i • T)) : u P = 0 := by
    obtain ⟨hz, eq⟩ := e i hi hj P hp
    obtain ⟨hv, hu⟩ := j P hz
    exact (div_eq_zero_iff.mp (hu.symm.trans (sub_eq_zero.mpr eq))).resolve_right hv
  have zero := interpolate (r := 0) (n := 600000) ht (by decide) hd a
    (fun i hi hj => ⟨he i hi hj _ (Or.inl rfl), he i hi hj _ (Or.inr rfl)⟩)
  intro P hp hz
  exact sub_eq_zero.mp ((j P hz).2.trans (by rw [zero P hp, zero_div]))

end RatOn

namespace PairOn
variable {D : Pt A B → Prop} {n m : ℕ} {f g : Pt A B → Pt a b}

private theorem ident (D : Pt A B → Prop) : PairOn D 3 (fun P => P) :=
  ⟨(RatOn.basic Wt.xw).up (by decide), RatOn.basic Wt.yw⟩

private theorem image (h : PairOn D n f) {c d : K} (q : Formula a b c d)
    (hp : ∀ P, D P → f P ≠ 0) (hq : ∀ P, D P → q.send (f P) ≠ 0) :
    PairOn D (35 * n) (fun P => q.send (f P)) := by
  have e := fun P hP => q.coords (hp P hP) (hq P hP)
  have hg := h.1.horner q.g
  constructor
  · apply RatOn.cong (((h.1.horner q.n).div (hg.pow 2)
      (fun P hP => pow_ne_zero _ (e P hP).1)).up (by rw [q.dn, q.dg]; omega))
    exact fun P hP => (e P hP).2.1
  apply RatOn.cong (((h.2.mul (h.1.horner q.m)).div (hg.pow 3)
    (fun P hP => pow_ne_zero _ (e P hP).1)).up (by rw [q.dm, q.dg]; omega))
  exact fun P hP => (e P hP).2.2

private theorem sum (h : PairOn D n f) (k : PairOn D m g) {l : ℕ} {s : Pt A B → K}
    (hs : RatOn D l s) (e : ∀ P, D P →
      px (f P + g P) = s P ^ 2 - px (f P) - px (g P) ∧
      py (f P + g P) = -(s P * (px (f P + g P) - px (f P)) + py (f P))) :
    PairOn D (3 * l + 3 * n + m) (fun P => f P + g P) := by
  have hx := (((hs.pow 2).sub h.1).sub k.1).cong (g := fun P => px (f P + g P))
    (fun P hp => (e P hp).1)
  exact ⟨hx.up (by omega), (((hs.mul (hx.sub h.1)).add h.2).neg.cong
    (fun P hp => (e P hp).2)).up (by omega)⟩

private theorem dbl (h : PairOn D n f) (hp : ∀ P, D P → f P ≠ 0)
    (hd : ∀ P, D P → f P + f P ≠ 0) : PairOn D (16 * n) (fun P => f P + f P) := by
  have nz (P : Pt A B) (hz : D P) : py (f P) - -py (f P) ≠ 0 := by
    have u := hp P hz
    have v := hd P hz
    cases he : f P with
    | zero => exact (u he).elim
    | some x y j =>
      rw [he] at v
      exact sub_ne_zero.mpr fun e => v (Point.add_self_of_Y_eq (e.trans (negOrd a b x y).symm))
  have s := (((RatOn.const 3).mul (h.1.pow 2)).add (RatOn.const a)).div
    (h.2.sub h.2.neg) nz
  have r := h.sum h (s := fun P => (3 * px (f P) ^ 2 + a) / (py (f P) - -py (f P))) s
  specialize r (by
    intro P hz
    have v := hd P hz
    have u := hp P hz
    cases he : f P with
    | zero => exact (u he).elim
    | some x y j =>
      rw [he] at v
      have hn : y ≠ (curve a b).negY x y := fun e => v (Point.add_self_of_Y_eq e)
      rw [Point.add_self_of_Y_ne hn]
      simp only [px, py, addY, negOrd, negAddY, addX, slope_of_Y_ne rfl hn]
      simp only [curve, zero_mul, mul_zero, add_zero, sub_zero, and_self])
  exact ⟨r.1.up (by omega), r.2.up (by omega)⟩

private theorem chord (h : PairOn D n f) (k : PairOn D m g)
    (hp : ∀ P, D P → f P ≠ 0) (hq : ∀ P, D P → g P ≠ 0)
    (he : ∀ P, D P → Away (f P) (g P)) :
    PairOn D (9 * (n + m)) (fun P => f P + g P) := by
  have s := (h.2.sub k.2).div (h.1.sub k.1) (fun P hz =>
    sub_ne_zero.mpr (diffX (hp P hz) (hq P hz) (he P hz)))
  have r := h.sum k s
  specialize r (by
    intro P hz
    have u := hp P hz
    have v := hq P hz
    have hx := diffX u v (he P hz)
    generalize f P = L at u hx ⊢
    generalize g P = R at v hx ⊢
    cases L with
    | zero => exact (u rfl).elim
    | some x y j =>
      cases R with
      | zero => exact (v rfl).elim
      | some z t m =>
        change x ≠ z at hx
        rw [Point.add_of_X_ne hx]
        simp only [px, py, addY, negOrd, negAddY, addX, slope_of_X_ne hx]
        simp only [curve, zero_mul, add_zero, sub_zero, and_self])
  exact ⟨r.1.up (by omega), r.2.up (by omega)⟩

end PairOn

section
variable {G : Type} [AddCommGroup G]

private def clear (P : G) := ∀ i : ℕ, 0 < i → i ≤ 11 → i • P ≠ 0

private theorem clear.one {P : G} (h : clear P) : P ≠ 0 := by
  simpa only [one_smul] using h 1 (by decide) (by decide)

private theorem clear.apart {P : G} (h : clear P) {i j : ℕ} (hi : j < i) (hj : i + j ≤ 11) :
    Away (i • P) (j • P) := by
  refine ⟨fun e => h (i - j) (by omega) (by omega) ?_, fun e => h (i + j) (by omega) hj ?_⟩
  · rw [sub_nsmul _ hi.le, e, add_neg_cancel]
  rw [add_smul, e, neg_add_cancel]

private theorem clear.neg {P : G} (h : clear P) : clear (-P) := by
  intro i hi hj
  rw [smul_neg]
  exact neg_ne_zero.mpr (h i hi hj)

private theorem clear.mult {P : G} (h : 27720 • P ≠ 0) : clear P := by
  intro i hi hj e
  have hd : ∀ j : Fin 12, 0 < j.val → j.val ∣ 27720 := by decide
  obtain ⟨k, hk⟩ := hd ⟨i, by omega⟩ hi
  change 27720 = i * k at hk
  apply h
  rw [hk, Nat.mul_comm, mul_smul, e, smul_zero]

private def eleven (P : G) :=
  let p2 := P + P
  let p4 := p2 + p2
  let p8 := p4 + p4
  p8 + p2 + P

private theorem eleven_eq (P : G) : eleven P = 11 • P := by
  unfold eleven
  simp only [← two_smul ℕ, smul_smul]
  rw [← add_smul, ← succ_nsmul]
  rfl

end

private theorem boundEleven {D : Pt A B → Prop} (hd : ∀ P, D P → clear P) :
    PairOn D 999243 (fun P => 11 • P) := by
  have h := PairOn.ident D
  have h2 : PairOn D 48 (fun P => 2 • P) := by
    simp only [two_smul]
    exact h.dbl (fun P e => (hd P e).one) (fun P e => by
      rw [← two_smul ℕ]; exact hd P e 2 (by decide) (by decide))
  have h4 : PairOn D 768 (fun P => 4 • P) := by
    have e (P : Pt A B) : 4 • P = 2 • P + 2 • P := (add_smul 2 2 P)
    simp only [e]
    exact h2.dbl (fun P k => hd P k _ (by decide) (by decide)) (fun P k => by
      rw [← e]; exact hd P k _ (by decide) (by decide))
  have h8 : PairOn D 12288 (fun P => 8 • P) := by
    have e (P : Pt A B) : 8 • P = 4 • P + 4 • P := (add_smul 4 4 P)
    simp only [e]
    exact h4.dbl (fun P k => hd P k _ (by decide) (by decide)) (fun P k => by
      rw [← e]; exact hd P k _ (by decide) (by decide))
  have h10 : PairOn D 111024 (fun P => 10 • P) := by
    have e (P : Pt A B) : 10 • P = 8 • P + 2 • P := (add_smul 8 2 P)
    simp only [e]
    exact h8.chord h2 (fun P k => hd P k _ (by decide) (by decide))
      (fun P k => hd P k _ (by decide) (by decide))
      (fun P k => (hd P k).apart (by decide) (by decide))
  have e (P : Pt A B) : 11 • P = 10 • P + P := succ_nsmul P 10
  simp only [e]
  exact h10.chord h (fun P k => hd P k _ (by decide) (by decide))
    (fun P k => (hd P k).one) (fun P k => by
      simpa only [one_smul] using (hd P k).apart (i := 10) (j := 1) (by decide) (by decide))

-- Cross products have weight at most 999243 + 3675, interpolated on 600000 signed multiples.
--
-- For an exceptional input, move into the common domain by a short translate.
private theorem extendEleven (q : Pt A B →+ Pt A B) {T : Pt A B} (ht : Long T)
    (he : q T = 11 • T) (hb : PairOn (fun P => clear P ∧ q P ≠ 0) 3675 q) (P : Pt A B) :
    q P = eleven P := by
  let D := fun R => clear R ∧ q R ≠ 0
  have hn := boundEleven (D := D) (fun _ h => h.1)
  have onOrbit (i : ℕ) (hi : 0 < i) (hj : i ≤ 600000) (R : Pt A B)
      (hr : R = i • T ∨ R = -(i • T)) : D R ∧ q R = 11 • R := by
    have hc : clear (i • T) := by
      intro k a b
      rw [smul_smul]
      exact ht.nz (Nat.mul_pos a hi) ((Nat.mul_le_mul b hj).trans_lt (by decide))
    have h : q (i • T) = 11 • (i • T) := by
      rw [map_nsmul, he, smul_smul, smul_smul, Nat.mul_comm]
    rcases hr with rfl | rfl
    · exact ⟨⟨hc, by rw [h]; exact hc _ (by decide) (by decide)⟩, h⟩
    rw [map_neg, h]
    exact ⟨⟨hc.neg, by rw [map_neg, h]; exact neg_ne_zero.mpr (hc _ (by decide) (by decide))⟩,
      (smul_neg (11 : ℕ) (i • T)).symm⟩
  have off (R : Pt A B) (hr : D R) : q R = 11 • R := by
    have hx := hb.1.unique ht hn.1 (by decide) (fun i hi hj R h =>
      (onOrbit i hi hj R h).imp_right (congrArg px)) R hr.1.one hr
    have hy := hb.2.unique ht hn.2 (by decide) (fun i hi hj R h =>
      (onOrbit i hi hj R h).imp_right (congrArg py)) R hr.1.one hr
    dsimp only at hx hy
    have h1 := hr.2
    have h2 := hr.1 11 (by decide) (by decide)
    generalize q R = L at h1 hx hy ⊢
    generalize 11 • R = M at h2 hx hy ⊢
    cases L with
    | zero => exact (h1 rfl).elim
    | some _ _ _ =>
      cases M with
      | zero => exact (h2 rfl).elim
      | some _ _ _ => exact samePt hx hy
  have avoid (k : ℕ) (hk : 0 < k) (hl : k ≤ 27720) (S : Pt A B) :
      Most 1 (fun i => S + k • (i • T) ≠ 0) := by
    apply Most.single
    intro i j _ hi _ hj e h
    have v := add_left_cancel ((not_not.mp e).trans (not_not.mp h).symm)
    rw [smul_smul, smul_smul] at v
    exact Nat.eq_of_mul_eq_mul_left hk (ht ((Nat.mul_le_mul hl hi).trans_lt (by decide))
      ((Nat.mul_le_mul hl hj).trans_lt (by decide)) v)
  obtain ⟨i, hi, hj, a, b⟩ := ((avoid 27720 (by decide) (by decide) (27720 • P)).both
    (avoid 11 (by decide) (by decide) (q P))).pick (by decide)
  have h := off (P + i • T) ⟨clear.mult (by rw [nsmul_add]; exact a), by
    rw [map_add, (onOrbit i hi (by omega) _ (Or.inl rfl)).2]; exact b⟩
  rw [map_add, (onOrbit i hi (by omega) _ (Or.inl rfl)).2, nsmul_add] at h
  rw [eleven_eq]
  exact add_right_cancel h

private theorem composition (f : Formula A B a b) (g : Formula a b A B)
    (u : Pt A B →+ Pt a b) (v : Pt a b →+ Pt A B)
    (hu : ∀ P, u P = f.send P) (hv : ∀ Q, v Q = g.send Q)
    {T : Pt A B} (ht : Long T) (he : v (u T) = 11 • T) (P : Pt A B) : v (u P) = eleven P := by
  apply extendEleven (v.comp u) ht he _ P
  let D := fun R => clear R ∧ v (u R) ≠ 0
  have h (R) (e : D R) : f.send R ≠ 0 := by
    rw [← hu]
    exact fun hz => e.2 (by rw [hz, map_zero])
  have k := (PairOn.ident D).image f (fun _ e => e.1.one) h
  have l := k.image g h (fun R e => by rw [← hu, ← hv]; exact e.2)
  exact ⟨l.1.cong (fun R _ => by rw [AddMonoidHom.comp_apply, hv, hu]),
    l.2.cong (fun R _ => by rw [AddMonoidHom.comp_apply, hv, hu])⟩

private abbrev Coord := K × K

private def AtPt (P : Pt A B) (v : Coord) :=
  ∃ h : (curve A B).Nonsingular v.1 v.2, P = .some _ _ h

private theorem AtPt.nz {P : Pt A B} {v : Coord} (h : AtPt P v) : P ≠ 0 := by
  obtain ⟨j, rfl⟩ := h
  exact Point.some_ne_zero j

private theorem AtPt.horiz {P : Pt A B} {v : Coord} (h : AtPt P v) : px P = v.1 := by
  obtain ⟨j, rfl⟩ := h
  rfl

private def Roots (x p q r s t : K) := x = p ∨ x = q ∨ x = r ∨ x = s ∨ x = t

private def Cycle {G : Type} [AddCommGroup G] (Q P : G) :=
  let q2 := Q + Q
  let q3 := q2 + Q
  let q4 := q3 + Q
  let q5 := q4 + Q
  P = 0 ∨ P = Q ∨ P = -Q ∨ P = q2 ∨ P = -q2 ∨ P = q3 ∨ P = -q3 ∨
    P = q4 ∨ P = -q4 ∨ P = q5 ∨ P = -q5

private theorem kernel (f : Formula A B a b) (u : Pt A B →+ Pt a b)
    (hu : ∀ P, u P = f.send P) {Q : Pt A B} {p q r s t : Coord}
    (h1 : AtPt Q p) (h2 : AtPt (Q + Q) q) (h3 : AtPt (Q + Q + Q) r)
    (h4 : AtPt (Q + Q + Q + Q) s) (h5 : AtPt (Q + Q + Q + Q + Q) t)
    (hg : ∀ x, ev f.g x = 0 ↔ Roots x p.1 q.1 r.1 s.1 t.1) (P : Pt A B) :
    u P = 0 ↔ Cycle Q P := by
  by_cases hp : P = 0
  · exact iff_of_true (hp ▸ map_zero u) (Or.inl hp)
  have eq : u P = 0 ↔ ev f.g (px P) = 0 := by
    rw [hu]
    cases P with
    | zero => exact (hp rfl).elim
    | some x y j =>
      refine ⟨fun e => ?_, f.pole j⟩
      by_contra hn
      rw [f.regular j hn] at e
      exact Point.some_ne_zero _ e
  rw [eq, hg, Roots, ← h1.horiz, ← h2.horiz, ← h3.horiz, ← h4.horiz, ← h5.horiz,
    abscissa hp h1.nz,
    abscissa hp h2.nz, abscissa hp h3.nz, abscissa hp h4.nz, abscissa hp h5.nz]
  simp only [Cycle, hp, false_or, or_assoc]

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {Q : G} {u : G →+ H}

private theorem kernelCard (ho : Q ≠ 0 ∧ eleven Q = 0) (h : ∀ P, u P = 0 ↔ Cycle Q P) :
    Nat.card {P // u P = 0} = 11 := by
  let K := AddSubgroup.zmultiples Q
  have e : u.ker = K := by
    apply le_antisymm
    · have h1 : Q ∈ K := AddSubgroup.mem_zmultiples Q
      have h2 := K.add_mem h1 h1
      have h3 := K.add_mem h2 h1
      have h4 := K.add_mem h3 h1
      have h5 := K.add_mem h4 h1
      intro P hp
      have hc := (h P).mp hp
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact K.zero_mem
      · exact h1
      · exact K.neg_mem h1
      · exact h2
      · exact K.neg_mem h2
      · exact h3
      · exact K.neg_mem h3
      · exact h4
      · exact K.neg_mem h4
      · exact h5
      exact K.neg_mem h5
    exact AddSubgroup.zmultiples_le.mpr ((h Q).mpr (Or.inr (Or.inl rfl)))
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  change Nat.card u.ker = 11
  rw [e, Nat.card_zmultiples]
  exact addOrderOf_eq_prime ((eleven_eq Q).symm.trans ho.2) ho.1

private theorem fibers (hc : Nat.card {P // u P = 0} = 11) (R : H) :
    Finite {P // u P = R} ∧ Nat.card {P // u P = R} ≤ 11 ∧
    ((∃ P, u P = R) → Nat.card {P // u P = R} = 11) := by
  by_cases he : ∃ P, u P = R
  · obtain ⟨P, rfl⟩ := he
    have h : Nat.card {X // u X = u P} = 11 := (Nat.card_congr (u.fiberEquivKer P)).trans hc
    exact ⟨Nat.finite_of_card_ne_zero (by rw [h]; decide), h.le, fun _ => h⟩
  have hem : IsEmpty {P // u P = R} := ⟨fun P => he ⟨P.val, P.property⟩⟩
  exact ⟨inferInstance, (Nat.card_eq_zero.mpr (Or.inl hem)).le.trans (Nat.zero_le _),
    fun e => (he e).elim⟩

end

-- Affine addition certificates keep slopes as ratios, checking products without inversion.
private def step (A : K) (p q r : Coord) : Bool :=
  let d := if p.1 = q.1 then p.2 - -p.2 else p.1 - q.1
  let m := if p.1 = q.1 then 3 * p.1 ^ 2 + A else p.2 - q.2
  decide ((p.1 = q.1 → p.2 = q.2) ∧ d ≠ 0 ∧
    d ^ 2 * (r.1 + p.1 + q.1) = m ^ 2 ∧ d * (r.2 + p.2) = m * (p.1 - r.1))

private theorem verifyStep {p q r : Coord} (h : (curve A B).Nonsingular p.1 p.2)
    (k : (curve A B).Nonsingular q.1 q.2) (e : step A p q r = true) :
    AtPt (Point.some _ _ h + Point.some _ _ k) r := by
  let d := if p.1 = q.1 then p.2 - -p.2 else p.1 - q.1
  let m := if p.1 = q.1 then 3 * p.1 ^ 2 + A else p.2 - q.2
  have w : (p.1 = q.1 → p.2 = q.2) ∧ d ≠ 0 ∧ d ^ 2 * (r.1 + p.1 + q.1) = m ^ 2 ∧
      d * (r.2 + p.2) = m * (p.1 - r.1) := of_decide_eq_true e
  obtain ⟨he, hd, hx, hy⟩ := w
  have hn : ¬(p.1 = q.1 ∧ p.2 = (curve A B).negY q.1 q.2) := by
    rintro ⟨eq, t⟩
    rw [negOrd, ← he eq] at t
    exact hd (by rw [show d = p.2 - -p.2 from ite_eq_left eq, sub_eq_zero]; exact t)
  have hl : (curve A B).slope p.1 q.1 p.2 q.2 = m / d := by
    by_cases eq : p.1 = q.1
    · rw [slope_of_Y_ne eq (fun e => hn ⟨eq, e⟩), negOrd]
      simp only [m, d, ite_eq_left eq, curve, zero_mul, mul_zero, add_zero, sub_zero]
    rw [slope_of_X_ne eq]
    simp only [m, d, ite_eq_right eq]
  have hu : (curve A B).addX p.1 q.1 ((curve A B).slope p.1 q.1 p.2 q.2) = r.1 := by
    rw [addX, hl]
    simp only [curve, zero_mul, add_zero, sub_zero]
    field_simp
    linear_combination -hx
  have hv : (curve A B).addY p.1 q.1 p.2 ((curve A B).slope p.1 q.1 p.2 q.2) = r.2 := by
    rw [addY, negOrd, negAddY, hu, hl]
    field_simp
    linear_combination -hy
  rw [Point.add_some hn]
  exact ⟨hu ▸ hv ▸ nonsingular_add h k hn, samePt hu hv⟩

private theorem AtPt.next {P Q : Pt A B} {p q r : Coord} (h : AtPt P p) (k : AtPt Q q)
    (e : step A p q r = true) : AtPt (P + Q) r := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨l, rfl⟩ := k
  exact verifyStep j l e

private theorem AtPt.mult {P : Pt A B} {p q r : Coord} {i j : ℕ} (h : AtPt (i • P) p)
    (k : AtPt (j • P) q) (e : step A p q r = true) : AtPt ((i + j) • P) r := by
  rw [add_smul]
  exact h.next k e

private theorem AtPt.minus {P Q : Pt A B} {p q : Coord} (h : AtPt P p) (k : AtPt Q q)
    (e : p.1 = q.1 ∧ p.2 = -q.2) : P = -Q := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨l, rfl⟩ := k
  rw [Point.neg_some]
  exact samePt e.1 (e.2.trans (negOrd _ _ _ _).symm)

private theorem primeLong : Nat.Prime 52437899 := by norm_num

private theorem longOfOrder {G : Type} [AddCommGroup G] {P : G} (h : P ≠ 0)
    (e : 52437899 • P = 0) : Long P := by
  have : Fact (Nat.Prime 52437899) := ⟨primeLong⟩
  have ho := addOrderOf_eq_prime e h
  intro i j hi hj k
  apply nsmul_injOn_Iio_addOrderOf _ _ k
  · exact (show i < addOrderOf P by rwa [ho])
  exact (show j < addOrderOf P by rwa [ho])

private theorem longEleven {G : Type} [AddCommGroup G] {P : G} (h : P ≠ 0)
    (e : 52437899 • P = 0) : Long (11 • P) := by
  apply longOfOrder ((longOfOrder h e).nz (by decide) (by decide))
  rw [smul_smul, Nat.mul_comm, ← smul_smul, e, smul_zero]

namespace Formula

private def link (f : Formula A B a b) (p q : Coord) : Bool :=
  let v := ev f.g p.1
  decide (v ≠ 0 ∧ q.1 * v ^ 2 = ev f.n p.1 ∧ q.2 * v ^ 3 = p.2 * ev f.m p.1)

private theorem linked {f : Formula A B a b} {P : Pt A B} {Q : Pt a b} {p q : Coord}
    (h : AtPt P p) (k : AtPt Q q) (e : f.link p q = true) : f.send P = Q := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨l, rfl⟩ := k
  unfold link at e
  dsimp only at e
  obtain ⟨v, x, y⟩ := of_decide_eq_true e
  rw [f.regular j v]
  exact samePt ((div_eq_iff (pow_ne_zero _ v)).mpr x.symm)
    ((div_eq_iff (pow_ne_zero _ v)).mpr y.symm)

end Formula

private abbrev Row := Coord × Coord × Coord

private def tracked (T : Pt A B) (U : Pt a b) (i : ℕ) (r : Row) :=
  AtPt (i • T) r.1 ∧ AtPt (i • U) r.2.1 ∧ AtPt (i • (11 • T)) r.2.2

private def agrees (f : Formula A B a b) (g : Formula a b A B) (T : Pt A B) (U : Pt a b)
    (i : ℕ) := f.send (i • T) = i • U ∧ g.send (i • U) = i • (11 • T)

private def rowTest (f : Formula A B a b) (g : Formula a b A B) (r : Row) :=
  f.link r.1 r.2.1 && g.link r.2.1 r.2.2

private def runTest (f : Formula A B a b) (g : Formula a b A B) (base p : Row) :
    List Row → Bool
  | [] => true
  | q :: l => (step A p.1 base.1 q.1 && step a p.2.1 base.2.1 q.2.1 &&
      step A p.2.2 base.2.2 q.2.2 && rowTest f g q) && runTest f g base q l

private theorem matchRow {f : Formula A B a b} {g : Formula a b A B} {T : Pt A B}
    {U : Pt a b} {i : ℕ} {r : Row} (h : tracked T U i r) (e : rowTest f g r = true) :
    agrees f g T U i := by
  obtain ⟨k, l⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨Formula.linked h.1 h.2.1 k, Formula.linked h.2.1 h.2.2 l⟩

private theorem trackRun {f : Formula A B a b} {g : Formula a b A B} {T : Pt A B}
    {U : Pt a b} {base p : Row} (hb : tracked T U 1 base) {i : ℕ} (hp : tracked T U i p)
    {l : List Row} (e : runTest f g base p l = true) :
    ∀ j : ℕ, i < j → j ≤ i + l.length → agrees f g T U j := by
  induction l generalizing i p with
  | nil => simp only [List.length_nil]; intros; omega
  | cons q l ih =>
    rw [runTest] at e
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨k, m⟩, n⟩, r⟩, s⟩ := e
    have hq : tracked T U (i + 1) q :=
      ⟨hp.1.mult hb.1 k, hp.2.1.mult hb.2.1 m, hp.2.2.mult hb.2.2 n⟩
    intro j hj hk
    rw [List.length_cons] at hk
    by_cases he : j = i + 1
    · subst j; exact matchRow hq r
    exact ih hq s j (by omega) (by omega)

-- Low-degree coefficient certificates, least significant coefficient first.
--
-- Multiplication retains the exact length for nonempty inputs.
private def plus : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

private def shiftX : List K → List K
  | [] => []
  | a :: l => 0 :: a :: l

private def times : List K → List K → List K
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (shiftX (times p q))

open Polynomial in
private def pol (p : List K) : Polynomial K := p.foldr (fun c r => C c + X * r) 0

section
open Polynomial

private theorem pol_nil : pol [] = 0 := rfl

private theorem pol_cons (c : K) (p : List K) : pol (c :: p) = C c + X * pol p := rfl

private theorem pol_plus (p q : List K) : pol (plus p q) = pol p + pol q := by
  induction p, q using plus.induct with
  | case1 q => rw [plus, pol_nil, zero_add]
  | case2 p h => cases p with
    | nil => exact (h rfl).elim
    | cons _ _ => rw [plus, pol_nil, add_zero]; exact h
  | case3 a p b q ih => rw [plus, pol_cons, ih, pol_cons, pol_cons, map_add]; ring

private theorem pol_scale (c : K) (q : List K) : pol (q.map (c * ·)) = C c * pol q := by
  induction q with
  | nil => rw [List.map_nil, pol_nil, mul_zero]
  | cons a q ih => rw [List.map_cons, pol_cons, ih, pol_cons, map_mul]; ring

private theorem pol_shift (p : List K) : pol (shiftX p) = X * pol p := by
  cases p with
  | nil => rw [shiftX, pol_nil, mul_zero]
  | cons a p => rw [shiftX, pol_cons, map_zero, zero_add]

private theorem pol_times (p q : List K) : pol (times p q) = pol p * pol q := by
  induction p with
  | nil => rw [times, pol_nil, zero_mul]
  | cons a p ih => rw [times, pol_plus, pol_scale, pol_shift, ih, pol_cons]; ring

private theorem pol_ev (p : List K) (x : K) : (pol p).eval x = ev p x := by
  induction p with
  | nil => rw [pol_nil, eval_zero, ev_nil]
  | cons a p ih => rw [pol_cons, eval_add, eval_mul, eval_C, eval_X, ih, ev_cons]

private theorem pol_top (p : List K) : pol (p ++ [1]) = pol p + X ^ p.length := by
  induction p with
  | nil => rw [List.nil_append, pol_cons, pol_nil, mul_zero, add_zero, map_one,
      List.length_nil, pow_zero, zero_add]
  | cons a p ih => rw [List.cons_append, pol_cons, ih, pol_cons, List.length_cons, pow_succ]; ring

end

private theorem ev_plus (p q : List K) (x : K) : ev (plus p q) x = ev p x + ev q x := by
  rw [← pol_ev, pol_plus, Polynomial.eval_add, pol_ev, pol_ev]

private theorem ev_times (p q : List K) (x : K) : ev (times p q) x = ev p x * ev q x := by
  rw [← pol_ev, pol_times, Polynomial.eval_mul, pol_ev, pol_ev]

private def line (x : K) := [-x, 1]

private def quintic (p q r s t : K) :=
  times (times (times (times (line p) (line q)) (line r)) (line s)) (line t)

private theorem ev_line (p x : K) : ev (line p) x = x - p := by
  rw [line, ev_cons, ev_cons, ev_nil]; ring

private theorem rootsEq {g : List K} {p q r s t : K} (e : g = quintic p q r s t) (x : K) :
    ev g x = 0 ↔ Roots x p q r s t := by
  simp only [e, quintic, ev_times, ev_line, mul_eq_zero, sub_eq_zero, Roots, or_assoc]

private theorem noCancel {n g : List K} {p q r s t : K} (e : g = quintic p q r s t)
    (h : ev n p ≠ 0 ∧ ev n q ≠ 0 ∧ ev n r ≠ 0 ∧ ev n s ≠ 0 ∧ ev n t ≠ 0)
    (x : K) (hx : ev g x = 0) : ev n x ≠ 0 := by
  rcases (rootsEq e x).mp hx with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  exact h.2.2.2.2

private theorem curveCert {n m g : List K}
    (e : times [B, A, 0, 1] (times m m) = plus (times n (times n n))
      (times (plus (times [a] n) (times [b] (times g g)))
        (times (times g g) (times g g)))) (x : K) :
    (x ^ 3 + A * x + B) * ev m x ^ 2 = ev n x ^ 3 + a * ev n x * ev g x ^ 4 + b * ev g x ^ 6 := by
  have h := congrArg (fun p => ev p x) e
  simp only [ev_times, ev_plus, ev_cons, ev_nil] at h
  linear_combination h

-- The dual is accumulated one pair of opposite kernel points at a time.
private def vx (z x : K) :=
  let d := (x - z)⁻¹
  6 * (z * z) * d + 4 * (z * z * z + 4) * (d * d)

private def vy (z x : K) :=
  let d := (x - z)⁻¹
  6 * (z * z) * (d * d) + 8 * (z * z * z + 4) * (d * d * d)

private abbrev Triple := List K × List K × List K

private def startV : Triple := ([0, 1], [1], [1])

private def bump (p : Triple) (z : K) : Triple :=
  let l := line z
  let v := 6 * (z * z)
  let u := 4 * (z * z * z + 4)
  let s := times p.2.2 p.2.2
  let w := times l l
  (plus (times p.1 w) (times s (plus (times [v] l) [u])),
   plus (times p.2.1 (times w l)) (times (times s p.2.2) (plus (times [-v] l) [-(2 * u)])),
   times p.2.2 l)

private def Holds (p : Triple) (x X Y : K) := ev p.2.2 x ≠ 0 ∧
  ev p.1 x = X * ev p.2.2 x ^ 2 ∧ ev p.2.1 x = Y * ev p.2.2 x ^ 3

private theorem startHolds (x : K) : Holds startV x x 1 := by
  simp only [Holds, startV, ev_cons, ev_nil, mul_zero, add_zero, mul_one, zero_add,
    one_pow, ne_eq, one_ne_zero, not_false_eq_true, and_self]

private theorem Holds.more {p : Triple} {x X Y z : K} (h : Holds p x X Y) (hz : x ≠ z) :
    Holds (bump p z) x (X + vx z x) (Y - vy z x) := by
  obtain ⟨hg, hn, hm⟩ := h
  have hd := sub_ne_zero.mpr hz
  simp only [Holds, bump, ev_plus, ev_times, ev_line, ev_cons, ev_nil, hn, hm,
    mul_zero, add_zero, vx, vy]
  exact ⟨mul_ne_zero hg hd, by field_simp, by field_simp; ring⟩

private def fiveV (p q r s t : K) := bump (bump (bump (bump (bump startV p) q) r) s) t

private theorem fiveHolds {x p q r s t : K} (hp : x ≠ p) (hq : x ≠ q) (hr : x ≠ r)
    (hs : x ≠ s) (ht : x ≠ t) : Holds (fiveV p q r s t) x
    (x + (vx p x + vx q x + vx r x + vx s x + vx t x))
    (1 - (vy p x + vy q x + vy r x + vy s x + vy t x)) := by
  have h := (((((startHolds x).more hp).more hq).more hr).more hs).more ht
  simp only [fiveV, sub_eq_add_neg, neg_add, add_assoc] at h ⊢
  exact h

private def word (hi lo : ℕ) : K := ((Nat.add (Nat.mul hi (Nat.pow 2 192)) lo : ℕ) : K)

private def ca : K :=
  word 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8
    0xd8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d

private def cb : K :=
  word 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070
    0xa0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

private def fn : List K :=
  [word 0x11a05f2b1e833340b809101dd99815856b303e88a2d7005f
     0xf2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
   word 0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417
     0xf565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
   word 0xd54005db97678ec1d1048c5d10a9a1bce032473295983e5
     0x6878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
   word 0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25
     0xf1b33289f1b330835336e25ce3107193c5b388641d9b6861,
   word 0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f
     0x86eeb65982fac18985a286f301e77c451154ce9ac8895d9,
   word 0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b
     0x9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
   word 0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce1
     0x9008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
   word 0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1
     0xa682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
   word 0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574
     0xa2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
   word 0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99
     0x676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
   word 0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96
     0xd50af36003b14866f69b771f8c285decca67df3f1605fb7b,
   word 0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc
     0x23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]

private def fm : List K :=
  [word 0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a86952
     0x2b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
   word 0x134996a104ee5811d51036d776fb46831223e96c254f383d
     0xf906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
   word 0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2
     0xc344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
   word 0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c
     0x9e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
   word 0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b8
     0x79833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
   word 0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd
     0x76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
   word 0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb
     0x5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
   word 0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81f
     0xfd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
   word 0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c
     0x1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
   word 0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe
     0x6985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
   word 0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493f
     0xd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
   word 0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c246
     0x2e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
   word 0xb182cac101b9399d155096004f53f447aa7b12a3426b08e
     0xc02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
   word 0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c1580
     0x13e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
   word 0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568
     0xd9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
   word 0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a39
     0x57add4fa95af01b2b665027efec01c7704b456be69c8b604]

private def fg : List K :=
  [word 0x133341fb0962a34cb0504a9c4fada0a5090d38679b4c040d
     0x5d1c3afb023a3409fcc0815fea66d8b02bbef9c8b5a66e07,
   word 0x264908af037bcede00d054cf5d4775e83eb6cf63c76b969
     0xf8ed174fb59fcff78d201f46f6cfc4ed6552e59ce75177b0,
   word 0x1335c502c1f54c49aceea65e87fd7203ba0f626f305fc0cf
     0xd606a5dae9f3c8e81a4b3b69600129fabd307c69bf319d39,
   word 0x94440f65f408a6e930e16e3e92dd17bf60d6e9679a8d3d5
     0x8593de55ac23703042d609537eb3549aac234d896ca82944,
   word 0x4afe09d5cf4956a23b6b71f59d2b3407b415a774b7be81b
     0xbb6fa99cbc798e0ac98ba725a5bc328016b1c268b4766e85,
   1]

private def dn : List K :=
  [word 0x637b13c2c4546a5ac6a1f5f715f8c6483fb9fba41a2be47
     0xcba95f12277664400554f3b9075894ddf2bde4ef24269850,
   word 0x16e5c9878879d36a8144bc61ac249c801d2396163e7d69bc
     0x793b0e97887c3d3ecd433bc728a5f3de02d7818e665aa0b8,
   word 0x113f72b34467d186343c8c99876b79beb190fed4dc326605
     0x4841bad146e138dda9ea783d700328f8fb591b4f01bf7fce,
   word 0xebba7f1e0c692fbceb0bc0b77385822ab43cb67ec42433b
     0xf61aaed0d47a42697c1d556aac5eb834988ec91baadb1c0f,
   word 0x17a0fd6b428685cde648d15ac1d8f1345f2ea29e9034648f
     0xead1a1fc07305dac25c28acd3338043406bfea4ff2fe59b5,
   word 0x135644bcc1abab2d8e87f7c5f6424a4e21f7d9a41486b496
     0xf4d29ae7e9fb80b37686465e69ceb6334edd5a35628ef0d4,
   word 0xcbdae2566c21f686c5068d6cfcab2f4f28985bd85fc6792
     0x4b7a0074e25bb85bc5ca61c80526022785779ff64eed1788,
   word 0x12a2712f86976a8b32b11abc83a72ad0bd7d843096604945
     0xad514f68dce0bacbb04776f95401c9acc74cfcc7fc289b40,
   word 0x11a7351e042650b75db47559f142f1824beece176d7b3acb
     0xddd9586d55900156492ff5c719bf270bc0ecd7b16567c9b1,
   word 0xf7fdf49bfd0f8a525abb9366beb0cd05bcc55640e311646
     0x80e5a85b9d1da984f35af6e6eb7d85bf815509207029160d,
   word 0x3e0378256a4f77d1e6f718fcd5bd049fbdb4319c17607c0
     0xaadd4d4696389e903e05e19bd38ff6d16382684a0dbbdc64,
   1]

private def dm : List K :=
  [word 0x0
     0x100000,
   word 0x8eff43903bc2de5858fdbad322cbc636a73e54eecf95cc0
     0x52e3add7a4f985b2a6fe1c17e5c723f4992855e09a43f1f7,
   word 0x18073a2eb8692d5eb2a0780c5c822ec62d57a0544ac91035
     0x4cc37f4eac4197e174c608295fde24e9f7aa1499dda99797,
   word 0x1878044f45d6adb5f9da6ebd74158e5a54810a067493a374
     0xe888f38ab148275da69c3d5094ffe041d3973961468170dd,
   word 0x776e325f00df36fec99f331f28758828c0bcf88047ba3d
     0x37da06426a8227b385282c25cb4846f9aad61a55e29518a,
   word 0x1282f8a8609d58b2f7eb545469467ceb93dd668a56d57dab
     0x526b1dcc9333d7f9b6ed17db0e77c160cbaba8c3966a35a1,
   word 0x16773d1fe4a02f1c327bf810d408118504ea35cc9d472b89
     0x828b3e78aad7309a64538b7e35d9ba0c278baac23d360a7f,
   word 0x16326b349dc45137bebdff8e4c92835d63c9e96d595757bb
     0xdd46e113f7a7a869627892e43163513226a36a3d0dc4b0c4,
   word 0x4419f6c8136a7991ce316f6076a58ac2bd37f4c973e2c1f
     0x57907b745fda19c2281463f73586677656f4b5158ee10295,
   word 0x647a72de911fe2eb13ceef339deb180b3250185b77d663c
     0x7b81db65b8eea1306c0578b7a49d5ba0b5588aac23d428a8,
   word 0x10a45184c39bde3767db0a767ffc336f2dc3d7b4b01f530
     0xdfcdccd4a545461725eb24eac48300aea4c354f914c903ae,
   word 0x2e2741de73667a8b029939174c7db4260e8cfea1c3d3c34
     0xc911dcbcb8aa71531da1ea687afaf1fa9aac3a8b2893525c,
   word 0x15cd0d1424c5a0218cf2fb679e9e5e662cc9844c3ec181c0
     0xc33b6418416dc5cf1bcf7282bc89473dc97102e396141ee2,
   word 0x5ab2e5dd539ddd006a5084f250008542c182a5fc06dbd30
     0xd57f2ce9e1e2f98e606751418ee888decbd90d8e18b4012f,
   word 0x5d0534381f7733bada72a57b409b86ef9c8e4a6a2310ba1
     0x4bf3e9e154edd85d08d269bd57f23a15439c6f1499ca96,
   1]

private def dg : List K :=
  [word 0x5b1eca3b09eec659298aa8d9b2c770e03df73d0f0eb43f4
     0x3ef8d4ea7f75727b27e845b7ef4305434b2ee0c73c3361e4,
   word 0x17a9b09bda97ed69ceb3fea5507f8bafef04870251ae5b0b
     0x4de554c84f207469bbd75a9ac46df0b740a794aa303f85fa,
   word 0x1703209da887e42bbeb22a7ee0188b447d60a52fe64263a1
     0xd646bee477fa036c41ac3bdaa425123c0b0083f095610e06,
   word 0x6b25558fb778d48974521b8fad1de7b94afd336f48efea7
     0xad63bcfafaa95968d1985ff72eef3441f15f2059a737eb60,
   word 0x1f01bc12b527bbe8f37b8c7e6ade824fdeda18ce0bb03e0
     0x556ea6a34b1c4f481f02f0cde9c7fb68b1c1342506ddee32,
   1]

private def q1 : Coord :=
  (word 0x10ef325dd1e98bdf0d97a4c6b7f968ed7f31f2fbff088ac
     0xb39d5319cfc261ea18773405f325612742f0c5d90634bcf4,
   word 0xb4d22299126c5339d6985c18a361f3773a5eab68958511c
     0xe67ce6783698852a0ae18320d9998708ecaa01c9c8a2d4ae)

private def q2 : Coord :=
  (word 0x1665a9c648e78314490a94f654d9b1039ab85847223bfaed
     0x9aa54f0f07736d122d1ceca1ac0e9123e753fde16e97c3d7,
   word 0x209f905ca78f41caa785024278ad0c8fcfac9fb6742de86
     0x84d972c14045cdd04a93a072eaf883a50b3c6484c456d56c)

private def q3 : Coord :=
  (word 0x140d41735b10ce710727cd9356905701a2b866b803baa468
     0x948b7f423ddcc560c9a8f1cd5f8ed4297c37464fb8bfe4a7,
   word 0xc0c613ff8e82b2580de88e1046b82583dab0ed606266db3
     0xe2a868825e36864dcb524d7a561f72a06a52b589ee15d242)

private def q4 : Coord :=
  (word 0x105249b4cac630ce5aa18e6c1189a18c82019b4e12e491fb
     0xac012c259ca3a67f638560b8bb416af02a4724385ed0fc8e,
   word 0x1923e831e21a455d62ea044b16561a8a0631cdc6e47899e4
     0x638354895f4648dca18024ae43587b2125898a8b15312e2a)

private def q5 : Coord :=
  (word 0xd7f2d0d03ae035321eed4c1479d13251abf0e9a96479623
     0xeb5380b575e319851fb5e5a8b43b9c1a46880f54bf2b2f7c,
   word 0x1462c75d2960da4877c9f42ec6fa14e6e76efa6b7a8bc991
     0xba57caa972b9a0238f1580e95a5f61e6b6d3b133c0be4f6b)

private def r1 : Coord :=
  (word 0x2a8a12041f28b5dca9b311ed1c66271b5972c3811bd5807
     0xbe506087be75e84d12b849978a32559323a27f61ced5fbb9,
   word 0x8c71c4d3fb3aa99d147bb004a01dc3963393fbf75d6c85e
     0xb8e7bd211f9c19ee216084b79589fdb587449da548e9040d)

private def r2 : Coord :=
  (word 0x70a8161e85c9d333f09dfe81832951b49e8b370b2db7320
     0x43d511a76eb3f53d0507297a79687f369f3089eb05f7531e,
   word 0x2cdf47fb92a680a62150700cbdb816ab2cbfb9889e1213e
     0x41e70001e5214c02d1c5ffa95eafe61438f5128b05378713)

private def r3 : Coord :=
  (word 0x176453223f6e552ba89ef7d714f4a1af42a606054986b375
     0x606501c96069c030b9b58ecda0035a2b7fbcabc7df755577,
   word 0x13963b009f8ec5af91fb2a5925085da1590e84ebeb35d438
     0xe7306490d597a366114f16298397ddb2580002889a36c442)

private def r4 : Coord :=
  (word 0x19b3e2c8c6bbf59d3c326b531fc1e639d29200c28624ac60
     0x4f251a12908c9b7f735318617f625954cc71cdf03229b1ef,
   word 0x42fcc94d6c6440d3c0a01177616b72eb6972d90e36e88b5
     0x981a05a52ab48ce3e22fa88d10f6de85a7d386aad66c0ca8)

private def r5 : Coord :=
  (word 0x1147c19050b3c4b663a4ca29c4859eeb1ac05a9165900960
     0x2e7443347ad659e9f838f4ed07337c4c6d3a48d612b4bb92,
   word 0x8d7c25237c7dcea6ea0c6c37053882c59cc0ee424b3545b
     0xb25116d53e383574063149edb438b959dd169d0e01b2d3bc)

private theorem qFactors : fg = quintic q1.1 q2.1 q3.1 q4.1 q5.1 := by
  decide +kernel

private def forward : Formula ca cb 0 4 where
  n := fn
  m := fm
  g := fg
  dn := rfl
  dm := rfl
  dg := rfl
  hd := by decide +kernel
  cop := noCancel qFactors (by decide +kernel)
  valid := curveCert (by decide +kernel)

private theorem rFactors : dg = quintic r1.1 r2.1 r3.1 r4.1 r5.1 := by
  decide +kernel

private def dual : Formula 0 4 ca cb where
  n := dn
  m := dm
  g := dg
  dn := rfl
  dm := rfl
  dg := rfl
  hd := by decide +kernel
  cop := noCancel rFactors (by decide +kernel)
  valid := curveCert (by decide +kernel)

private theorem dualTerms : fiveV r1.1 r2.1 r3.1 r4.1 r5.1 = (dn, dm, dg) := by
  decide +kernel

private theorem nsq1 : (curve ca cb).Nonsingular q1.1 q1.2 :=
  smooth (by decide +kernel) (by decide +kernel)

private theorem nsr1 : (curve 0 4).Nonsingular r1.1 r1.2 :=
  smooth (by decide +kernel) (by decide +kernel)


-- Ladders certify prime-order periods independently of either rational map.
private def t1 : Coord :=
  (word 0x1779646c9ca43198777ab828f015b4130ff5ee73c650a03a
     0x71ea864f0f555aa7968eb564b8717729775d37f2c331e2ff,
   word 0x115886b91d7da392bcfa9eb3215ad76d7307fe5307879389
     0xb048d712c522a4b40f3bd056a21129e5596e9d9e052b222f)

private def t2 : Coord :=
  (word 0x6b90ea3801635c8c472eca70aaf5f9db692fc634564eeaf
     0x434f58e9ca4325a1d4af80a22b53bd79d6748c938a690f66,
   word 0x2439a05dc3dad8c63e02585b315637214a02adf7e6e116e
     0x5cbe7ee1b79cffa9cf96d85d6261e3ff487e22cd59fb49c6)

private def t3 : Coord :=
  (word 0x19b1b3f15f9fb8075a0d78fa8f6e8e14ed67311e31c3a536
     0x9eb49a1ee3cc7075d6da85dffa78d813d4dd059953e6d2e7,
   word 0xcfb13b0c765938c1362ca2ae97a73f06da00fdb1c7ae2e6
     0x799e65c15fcb02d3807a76593bad90f474b85b5caac08f6b)

private def t6 : Coord :=
  (word 0xf86a1b261e0b2427741419681f87976fbd456cdde81141a
     0xf418cc2758c78f2a15f7a2030242c4cc74490e6cec8ec536,
   word 0x141398ca86c83b5084abfe6098bd0274ee0315a17d67fc9b
     0xf77c08a0289d02366612a9357c63ba433fc9b3399cb852b0)

private def t12 : Coord :=
  (word 0x16d55d32eca063afac980443b1bca94f0d338eef93d0358a
     0x276844b013eb970188a7d240aa455bbee95f480d56ad0e48,
   word 0x19ca2c3495af98d462d2b08fed29363c690979c1a94e6cac
     0x732c59ffa623569a40ae8cf0cec267fdfa2caf23e9acabf5)

private def t24 : Coord :=
  (word 0x6d7c30e721d24a02b54d0f6fcd0986cf3330e6c7db660e2
     0xb51ff34c80e2169df98ced350709354277c06baf4604e236,
   word 0x368593ceb975df190237b3131a1a4750ea80998c537195c
     0xf852b7664c87a964fb112bc4f2a9f0f1267554ca248f38a9)

private def t25 : Coord :=
  (word 0x19fa998bb0b46bb3527b867356f86cd702a249296e5391b4
     0xfe077f18836efa1c364f655076f575708d29eb48a07a909,
   word 0xb1a1a20497bb240f86c229f373ea340f5377df97cd69996
     0xcfe29cad445b27772ec0f164b4d4c650287ff349a4b4bc57)

private def t50 : Coord :=
  (word 0x140d5cc06e824b3e716cd8d5bbfc52b44f620d81fed6cef4
     0xe5cb9c5ce3060aa259ac9de4c8aeb7756802b8973c1b43bc,
   word 0xefea34bf1fe15630d7afcb3f3fbf1db1e6f61b273c32260
     0x2f47c05cdbebe79e843ad2a964dec5a764705eb42a73f902)

private def t100 : Coord :=
  (word 0x2b895f6a59580eb757062a48a8f69eab80d79fc8d4a2e4d
     0xc5ce38169f7c2d66b3ad5931aed8fcf86c6fd32018d6e913,
   word 0x19ccefaa6a6aa62c6094fa7ec9b677fba835d9d62953a739
     0xb540037a249cee3f8e1ceb167f343ef708e821bdb098eeba)

private def t200 : Coord :=
  (word 0xc9f7d79b56e3bee17b22026481cf26b72e248d0ce625e1a
     0x5a2912ebbba793f4b5ef3689c5132e7bd4c3ed8fb7eb797f,
   word 0x426877473d74d3ab4e25e7646eb6584669090f21f764f2e
     0x59b771ba8ef862e6fd2b1f19ce80c7d7cd4af3ef47b6b648)

private def t400 : Coord :=
  (word 0x1528ad1163a483dd8f9d10b945b70bbfbda9bb31f3eb1089
     0xcf81a9d65cb24e615ccc8a2840f67d3076f541f811619558,
   word 0x908e416844e41129d7051509becde29582bb3fd6b2fbc6a
     0xb6b5d3a76c75576a5e09232096d7d4d04195c4014bfbd532)

private def t800 : Coord :=
  (word 0x185831793b1c3d959e0ead147e41469f4812d6908022dd75
     0x546b37fbbfad1509d1351028e915d101173f6e6eed59eff1,
   word 0x13e6655197c80c605095be9ed9c19a8a0c715b16ed962062
     0xe47534973fa39c3910b2d475a8378e3ae4fa950559d8949f)

private def t1600 : Coord :=
  (word 0xe04f34c319fbe35646ec43478b550d6ab2e02ff9432d364
     0x87a5a7177d3dc4f6f58651155e409999bedc9dc4facb9faf,
   word 0x7a2bf7fc5ceb73c6ed16af1886e9a965153b6b195f42774
     0xe5785139c6bc945950d366762ec29eba421f0e5d226182cf)

private def t3200 : Coord :=
  (word 0x16a17c181a588d49a4fcc719c2b3722b32d0252c84098a5e
     0x4fd49a5ea3902b0122f7211ca294c04238f9ff97e3f5a81d,
   word 0x198efe9cfdcd4f60b923d7ac488be4d974b7b08f1414f7ae
     0x5319936819fac47384469d5179da0f6315922506f9a0ccfa)

private def t6400 : Coord :=
  (word 0x12cfaa52df43f4576bd0c1734e4cdfb72c80b16f203511b6
     0x1717e93a0eca2d6d76fa2304f22f914f8f752fcb56df7677,
   word 0xe28eea9102ccfce236bd7c96e685754aea47ca7d866552d
     0xd8ff766bcd3edf029ccbdadf244860630301a8459ea5d2b7)

private def t6401 : Coord :=
  (word 0xdb6b0fcf50d13e7d3e805320b4380789cec591feff3d95b
     0x3310663f6383c2fd038649cad46fc64f9ea91d86377e4658,
   word 0x19900680ccbb7628cb6d2778e7537b3d543b4e43bef3b37d
     0xedaabc5bd9f6f2a4aa81719630cdb8503d52aa0e6a84838a)

private def t12802 : Coord :=
  (word 0xcea8ef2830601d8626f48698b996bc8aa6e688c622cb6ad
     0x804b692a791955ebf7cfdd852ef267d1346b1bf05bbcc411,
   word 0xee398e2a911d952fdfdfc458459269cf7813d02efddf84c
     0xb4fb8599d328adae652b991f59b1e74a99bd1c8dcf3a59f4)

private def t25604 : Coord :=
  (word 0xbc21b6bc8391cb1d3fbbd3900845bb2a9d17fc93a0ef687
     0x4c1ef86a27078c4de17bd9c35cc9fe516e8d9da69fcbe4ec,
   word 0x6e4dedeff0747c21f75380ab1f5e985c1be4096a5e27fe3
     0xe3912f655222a32cc34cdbb7ec4d1d840325bc0ee46d5e9b)

private def t51208 : Coord :=
  (word 0x9a64e32a44edd44aba9a9c853e87339edbe57c6a008a338
     0xdc7a01fa97e8984c05efdeb442afddcd7789b2bea5a93abf,
   word 0xdba4b839908daa4829934fde692f4b4107736741617c0eb
     0x9345bf97ac6c2e3811108dd82f862d0217d898d7749f900c)

private def t102416 : Coord :=
  (word 0x1791633dcf7038bd2fdd76119fa929f582e96659f8a6b7c9
     0xeb96dc0cebee7655c1ea79fc7bdc1e697ead078d3c294a5f,
   word 0x1150b1ad97e46b78307dcc86d5fa18fd571af22e0c77d970
     0x9f705f092ff9f21901e41d50fabb149c00d2c6e65464a04c)

private def t102417 : Coord :=
  (word 0x481b85c98687d26ef08d829d04c37b6df5608b2ab1a2887
     0x726a0e43269be1e47d73887aa50a9fdc2d4d330fec34d79b,
   word 0x13e87fd56a8ed82a9782e1f4e84f8cf425201e3a309e4de7
     0xac5f777d472a5800cf148f7a6b1054412023fd467e16f613)

private def t204834 : Coord :=
  (word 0x2a2a447997c6d1aa40613a5e5f32cb9b992003564ab939a
     0x5b41147eee01c762e675a28f1a75cdf69699c6fc2ad582d4,
   word 0x89bd8e97be6663877d84e7aa525f2a37ac89598e0901696
     0x9592ff66431ca46fa4f01e653388e977354ba3d4411f99b6)

private def t204835 : Coord :=
  (word 0x172720b46b154454d12ce707d6203b6f1b826d7d25678fb6
     0xa3d52d8549607abad18c8eab440a4192e3f616ec0da192b3,
   word 0x11d27f30c06da32bd1b6fcc6ec3e326397e08f2dab292edc
     0xdd799260d78660ddcfb6ca475c9683d710c09691e7428e84)

private def t409670 : Coord :=
  (word 0x12a2d05dfae9229a578910a0b101a6fb79eee8b938648654
     0x1dcea25f98b12d448e1a9bd53703ef4d76eff4884df2213b,
   word 0x3b8c5553b127d8d4abe7c8b60d84c0f3e7e0df68fc43a38
     0x754d7c420180c8e931c89207b3c0814ac374e1ac819f51c0)

private def t409671 : Coord :=
  (word 0x170a3b63421452f5d4038cfd06cafff5f308efce8d49fa4e
     0x9c998d3eb7aea15052ef18c97c59f6d7f6b8fae604517d88,
   word 0xfdb49f11e7d9fbba4865707bb9703358f6baa5943af826b
     0x29b0c517bbb9a559ad6ac00f26602521d26182929eceaa7b)

private def t819342 : Coord :=
  (word 0x7109043e413deb0df18cdf6bcea9135b20c10b4411e9bb5
     0xc9f17d7c127ab2e4135fad1c3759edb3d29716260685a968,
   word 0x18fceb97b3e2debd9eca9d2cc7d21af888bb06f7f78cbd54
     0xf1e9016df50a0c9fdfcd2cd652754b606bf17cb85a25af62)

private def t1638684 : Coord :=
  (word 0x92f85d2a568e5e3e2c5674cc9a20ab6f68d6ce5e12cad30
     0x586bd20b5328df06b2506041d79861d09285335f7056aaaf,
   word 0x18a74c475ed890de1d1b673a1bf0988f26fd54bb72856f60
     0xfb74d0baf290b47cddf7da23f99c32cb820f3c3a9e0f7a4f)

private def t3277368 : Coord :=
  (word 0xa73f0cd90a03b9982bcd0dc292212b662a0641555c6b6b8
     0xa0ec46cd3aff99e1b74118865f4deacdac96155d06e02f49,
   word 0x604a636caed74f9967abcedd13e5e4ff5ba06520af32cf
     0x242361097fab5da601aa9ea35bcd165cb05c968a22ff371)

private def t6554736 : Coord :=
  (word 0x126102b534334e214edde1581842dcb49fc139abae5185e7
     0xcc2e72e9542eeaac0051b5c7a1c16736d921165b10222b10,
   word 0x199831fffab2344a11165189e578651cd6dc889ff1be89bd
     0xad7a4610d806eaa55ca765b0f4f088d2fb41d5de8984425f)

private def t6554737 : Coord :=
  (word 0x6817a617ade9471decb7893ea6432e5ce9b5a8f7d88ffef
     0xb53d8b261f9508bedf48b284a52b1d6c19f9c066837691b6,
   word 0x1373dd6bb7a05d6400566fecfbc4a87a5f931ed79d4f43f8
     0xa3db1b276d67aa49fd8572930a455e75137e7b32f5cbf358)

private def t13109474 : Coord :=
  (word 0x17c9689a7eedd7823a009567b676d243d12d8320de3d9ad9
     0x32a2247b3ca9ffd55c23fe6d297beda5892a5264cfe51680,
   word 0x1918c56de1696167c92ce1c92c683efed898d7eed6b56268
     0x94280d973c2060fa0486bd6d0d83fb4c440927fae60e4908)

private def t26218948 : Coord :=
  (word 0x916c54b2b0e9ccac3ea72298a4783d37bb81987afe64ccf
     0xe4767fa4677c41a41f46afe1f318e591a869f400f366a92e,
   word 0x839f6eaa5cc86d2230b3ed953846234972d102ac4b68db7
     0x47e2a723ce50011f0c07fb3af0c72c40da25ea73c551e2cb)

private def t26218949 : Coord :=
  (word 0x15160e05a3bcb1d428c49ce57f3a2c2467191b9c93f611dd
     0x9c134569b2d1fbfecc50b5b46175cdd1a3260195a54d0dc8,
   word 0x14ee30b8466ad011326b5be26d01b3d8b4a63afa856cc5d7
     0xe9c54ccb4851eaae43e0a6d51508dcc1ffbbe429af451625)

private def t52437898 : Coord :=
  (word 0x1779646c9ca43198777ab828f015b4130ff5ee73c650a03a
     0x71ea864f0f555aa7968eb564b8717729775d37f2c331e2ff,
   word 0x8a88b311c0243078e21090321f0d569f16f4d31ebfd7f35
     0xb6e7fb8e318e51700f702fa80f42d61a60906261fad4887c)

private theorem nst1 : (curve ca cb).Nonsingular t1.1 t1.2 :=
  smooth (by decide +kernel) (by decide +kernel)

private def tPt : Pt ca cb := .some _ _ nst1

private theorem tPeriod : 52437899 • tPt = 0 := by
  have h1 : AtPt (1 • tPt) t1 := by rw [one_smul]; exact ⟨_, rfl⟩
  have h2 : AtPt (2 • tPt) t2 :=
    h1.mult h1 (by decide +kernel)
  have h3 : AtPt (3 • tPt) t3 :=
    h2.mult h1 (by decide +kernel)
  have h6 : AtPt (6 • tPt) t6 :=
    h3.mult h3 (by decide +kernel)
  have h12 : AtPt (12 • tPt) t12 :=
    h6.mult h6 (by decide +kernel)
  have h24 : AtPt (24 • tPt) t24 :=
    h12.mult h12 (by decide +kernel)
  have h25 : AtPt (25 • tPt) t25 :=
    h24.mult h1 (by decide +kernel)
  have h50 : AtPt (50 • tPt) t50 :=
    h25.mult h25 (by decide +kernel)
  have h100 : AtPt (100 • tPt) t100 :=
    h50.mult h50 (by decide +kernel)
  have h200 : AtPt (200 • tPt) t200 :=
    h100.mult h100 (by decide +kernel)
  have h400 : AtPt (400 • tPt) t400 :=
    h200.mult h200 (by decide +kernel)
  have h800 : AtPt (800 • tPt) t800 :=
    h400.mult h400 (by decide +kernel)
  have h1600 : AtPt (1600 • tPt) t1600 :=
    h800.mult h800 (by decide +kernel)
  have h3200 : AtPt (3200 • tPt) t3200 :=
    h1600.mult h1600 (by decide +kernel)
  have h6400 : AtPt (6400 • tPt) t6400 :=
    h3200.mult h3200 (by decide +kernel)
  have h6401 : AtPt (6401 • tPt) t6401 :=
    h6400.mult h1 (by decide +kernel)
  have h12802 : AtPt (12802 • tPt) t12802 :=
    h6401.mult h6401 (by decide +kernel)
  have h25604 : AtPt (25604 • tPt) t25604 :=
    h12802.mult h12802 (by decide +kernel)
  have h51208 : AtPt (51208 • tPt) t51208 :=
    h25604.mult h25604 (by decide +kernel)
  have h102416 : AtPt (102416 • tPt) t102416 :=
    h51208.mult h51208 (by decide +kernel)
  have h102417 : AtPt (102417 • tPt) t102417 :=
    h102416.mult h1 (by decide +kernel)
  have h204834 : AtPt (204834 • tPt) t204834 :=
    h102417.mult h102417 (by decide +kernel)
  have h204835 : AtPt (204835 • tPt) t204835 :=
    h204834.mult h1 (by decide +kernel)
  have h409670 : AtPt (409670 • tPt) t409670 :=
    h204835.mult h204835 (by decide +kernel)
  have h409671 : AtPt (409671 • tPt) t409671 :=
    h409670.mult h1 (by decide +kernel)
  have h819342 : AtPt (819342 • tPt) t819342 :=
    h409671.mult h409671 (by decide +kernel)
  have h1638684 : AtPt (1638684 • tPt) t1638684 :=
    h819342.mult h819342 (by decide +kernel)
  have h3277368 : AtPt (3277368 • tPt) t3277368 :=
    h1638684.mult h1638684 (by decide +kernel)
  have h6554736 : AtPt (6554736 • tPt) t6554736 :=
    h3277368.mult h3277368 (by decide +kernel)
  have h6554737 : AtPt (6554737 • tPt) t6554737 :=
    h6554736.mult h1 (by decide +kernel)
  have h13109474 : AtPt (13109474 • tPt) t13109474 :=
    h6554737.mult h6554737 (by decide +kernel)
  have h26218948 : AtPt (26218948 • tPt) t26218948 :=
    h13109474.mult h13109474 (by decide +kernel)
  have h26218949 : AtPt (26218949 • tPt) t26218949 :=
    h26218948.mult h1 (by decide +kernel)
  have h52437898 : AtPt (52437898 • tPt) t52437898 :=
    h26218949.mult h26218949 (by decide +kernel)
  have e := h52437898.minus h1 (by decide +kernel)
  exact (add_smul 52437898 1 tPt).trans (by rw [e, neg_add_cancel])

private theorem tLong : Long tPt := longOfOrder (Point.some_ne_zero nst1) tPeriod

private def u1 : Coord :=
  (word 0x6798c00f8d6fa0ca28e6ca72fe3bd0b3e647d97d7925c22
     0x3bd035123e3b4638fe09f5bab95a52803449767a9a282713,
   word 0x98a311bc908ea14812b96398eeb880a5dcc3797281a9a72
     0xcc2fadc651e459661e27f6d112f7228baa30516049796edd)

private def u2 : Coord :=
  (word 0xc720c2638ec7dbf49116f75dd23c8247b62926773e7770c
     0x7e3c9ce141598d625edfd10a308965043180a169edf58762,
   word 0x139852801f5a89f563f1d09b2b512a9c8794598704d456ac
     0xf2abd93340772f42d26ef334a05de80900c1ae76ad7c7f9f)

private def u3 : Coord :=
  (word 0xedbc481f7142ddc101699862a886438fc488b144d186306
     0x216e96191e48cb7a511d5c81dac53250fdceb1bffad1ee83,
   word 0x7f3cf958d262ae8ce73861f818b1bc6e74f5aae2024d21b
     0x5c1267d6aed040e6d3ead7dad1a6c3dfd808d2f3f34939a3)

private def u6 : Coord :=
  (word 0xfce079494b7e8900081ad87183eddd57936f8bd626764db
     0x31293f12a3a3a66a9a9af7b4636280839267fda33e1a454f,
   word 0x191883319507f1d73a49b7338c27b406e604c01cd928c6bf
     0x25d2c014bc25fe30e4e949e29b36fb06a486e41901a75f3a)

private def u12 : Coord :=
  (word 0x1683f4a3a94cbd0780f3d9900bab75d2f41f8409dc994baf
     0xbaf1c13e39ad01bfed496a795e82024dad0291bdb4f5c045,
   word 0x10872315d3e2ce2bba368a4ac64c6702cab4f514012a2f2
     0x39bea98033b58cf6e5130385fbda4831cc772915852ff63b)

private def u24 : Coord :=
  (word 0xfe606801f62f76d1c80293f632c1bb0f4c5aa5a491c6a37
     0x2974c9efd01bb5da643c746234a754a37c420310aee87786,
   word 0x9f6b91c477bddac822823fdb9c61aaf6306ba86b23a76ec
     0x57bc5fc2af54fb3462a0ed60c7d890f54b662cd0a27a58a1)

private def u25 : Coord :=
  (word 0x39c406171d690b488062151ba41ca8980f36bd171d5370d
     0x384d40c5e09d9c6b66951cebd013ca89300567271436bedc,
   word 0x15d4c1f1509b405e442a192535673c95b5e31d16fbe09fd7
     0xa2d11d2e4c8ab2dc4e1ed0ab2f64a09a0b87828ed0252db2)

private def u50 : Coord :=
  (word 0x1684f6a50d5861280fe435f1e11d779b0edde8afade1b089
     0x44c7bdfca81f5b071141c88f43029eb6b931fbb6541a6275,
   word 0x5f43febf9a1b260a7065357d0b08d02aec49473a4f60323
     0x1979e09f760bc867187a14a4b832c1ad214019fadcea226f)

private def u100 : Coord :=
  (word 0x11f17a85cccb0c9161d27cbaece351c070dd2e800730ca85
     0x1befb2b1574f3da3c3d461ca54a08549f306e57fa327c7ce,
   word 0x11f40c04707216869e50aaf4417c98980ef1fdcc783f3804
     0xe29ffe0abd7171975934dc80d819fb5faa4fb939d9c38e23)

private def u200 : Coord :=
  (word 0xbb44dd673e220ca8f4b7eceef9129d0be5d51f8d2728ff8
     0x95a02f17e20a56b43812b06589d517002c0e1a00fb963a4b,
   word 0x43bddb4b22bf9c42fdb72158fe845c1df92095661bd1836
     0x495da03e2559ca317d8b6c818388a009c018e7e96ecb36e9)

private def u400 : Coord :=
  (word 0xb080126e4a4a1dfebea3fae173cdfbd95f69eb3221bbf65
     0xd2b4a9357abfd10cd1b346cb47480c7b755d362fd0bbc745,
   word 0x4bc81aab0ded9e64c65477c753e3448c8fd731327c26a7b
     0xef714496760d683da59830ff1ef208375aeba88e43ee86d0)

private def u800 : Coord :=
  (word 0x1521c6be7ddc18dbfc15baeb2669da8dfe965b4b270e670a
     0x426bab06f05c23a6209f7cbf8c7645ed070f6548ab1910d9,
   word 0xdbc42862bc0bf8e9497d5a08a1d937e9e3f6036d6e842a2
     0x48b56dce2f8239e9a774db798a428e9e4c1aa50b571df673)

private def u1600 : Coord :=
  (word 0x11a5f35f1ed51696454610d55468d5812b52d1aef6f6f30f
     0x45370ad28dcd42fa55be6eb258f0e803c4c374aac3a566c,
   word 0xe0ef8cf195d2232d3fb5e71c0c02e8e71f3af92740b4b41
     0x14359aa5d3dd8e8f5dcc2fbb12f7efc975e3c93b5959d2bf)

private def u3200 : Coord :=
  (word 0x5100c94ba0fed583cd86ad85182bffb2de3a13aa6cff5d1
     0x917d1dfc13c3029163a6bd86dd0392506355f9dbdce33ab,
   word 0x8583295ccfa7a2b29d4bc5d00914ed284db83eb01e2b47d
     0x4bf8b7e7a23fa6d959d3ba03eb56f7ce5e2a1799ac6bc066)

private def u6400 : Coord :=
  (word 0x6a6a2f8cf7f3c500613c8b8a5a17ccbbee57947c48f33c5
     0x11d8338a065f7cd7e3d7fab42932b195f0956495ed5d12ee,
   word 0x9526a4bbb86712baffc3204fd427d2e68f99c7a7b0b5d12
     0x343fd7658eaf62888a561a783f6c999ad39e5e0017883cac)

private def u6401 : Coord :=
  (word 0xc5373309a2fa4a55dd921f2f433eb4463b5807845a4943d
     0xb5fafcefcc8526b46a25200d5f9b16f1776fd9993c76f2c5,
   word 0xc96f0360470c0371ba1f2ae336a79481b63ee021ef34fd7
     0x2f2c76ba7d280ce3f4c5ffa856a5f54467a8a2cca96370f8)

private def u12802 : Coord :=
  (word 0xc3227449ee0ea91223caf6980debd045a3e01f885f1309f
     0x9cefee420bb8ddc9ad8eb9217f0b10aef321c5587c64b12b,
   word 0xba806b2e647c37805fd73d0458bcceb720efe5e74977e
     0xd2c63d16a2894729d8f9e0e434cee371a7180cee4f8e9c3b)

private def u25604 : Coord :=
  (word 0xe5481390d694dc06c9d7940bf966c205799411b509394b9
     0x1fb8c442fa87c72143837751afa03dd4a62aa4ca73a069c,
   word 0x8471a1fdbb3abf0bc42db5d5280c6fb3707c5681d5fa0d2
     0x3714629f09af500097e5073c36b2ebe9efe04d1866e2c094)

private def u51208 : Coord :=
  (word 0xb93be6ef15a5f10f81f091f51113053cc8c1ad832c52455
     0x1d9d5a59b1a7720be0cdb35a2826b0d85f734aae4e8122ee,
   word 0x129bb89e00a97c67fc966a74234b574b3f3f70546cd80f60
     0xe2a7897999d8b45fa54ccb78272be1690eac531637dd3804)

private def u102416 : Coord :=
  (word 0x5682d07321a5c0a411a268c6074a82081afa6b422e8c96b
     0x95ee10d83c5413c9ddc2dec9d26487bc2c9bfa7aaa8091fb,
   word 0x1761bac298aa741da45360467f8f8951c48b3cc6a216491f
     0x9d63fa424e06b434dd99b79ed6cc81e942310053192edb4e)

private def u102417 : Coord :=
  (word 0x53c420818f458c450a8c95298f75799131a822c2070b5b1
     0x265777ff29470cc027439ed1ff31aeff0c7514956fefd80f,
   word 0x4aa14d474acffcea5d7dd20c5a0a388ea957737c2c314fb
     0x1ed67e8f9ec507e857485697c4ecdf76ff85a457f32bba43)

private def u204834 : Coord :=
  (word 0x16b72a16cce55ca6d55ec7867dfa7bd4dcad9b4b0049e6a0
     0x1d81478c80c584c20822264732cd76e5be9f41f08a121004,
   word 0x3dcfc7a7ef261c93d6d12d804ba0d27d0f72f3a46b0c355
     0x3e4ca760be6b524d21d8c4d0b7bb97fd4f66e62d8bb90984)

private def u204835 : Coord :=
  (word 0x10fd3d082b76d919c7dfa79fd7f074bffa6dc3981a02cfff
     0x82caa0244603f26f736dfbef2934fd2a0ac917e42d46c880,
   word 0x16fbca64619eac668bcbd90bf0a31d9c157469fce77b860
     0x5e2aa3b1ec708e2562079ba57d798887fe90b5d9f58a4658)

private def u409670 : Coord :=
  (word 0xb103c13bfc1668fbf8af7ba2f88b27a20e94a0ba8a57bbb
     0x684a8ce02f65243879e974ad40845f618f7b1def74f52ca4,
   word 0x559f4ac75b884cbc8a95cecb31bd0dd867ed817f406d1b2
     0xcbfa96044e0344882362dc95226cfe2127228c9ce9c265b3)

private def u409671 : Coord :=
  (word 0x6249dcc3a51977c2dceef3f9cde3495fc9bcbe2f9c8e0b5
     0x7adca329da695c1b8408320d5c568d54c02735c834f7dd2c,
   word 0xc812c3b5b6cffce4e9f7742f1480f94beb73a1ccb43477d
     0x936ff68bb93cf2bb1c57f764eec7a4268139f0a1195aff3c)

private def u819342 : Coord :=
  (word 0xa861a5096a07c28e73b4997cfd2120a1cce0ac813b95143
     0x43b7a0b9c5d658ab0cd49d9be8d397a053ca07bc6ab60d9e,
   word 0x108e37e8b1b1f9c3bf05f20e6ceb8964c7b698ee95f9bba8
     0x3d3d41f0a659d90880163e5cee93cb6ebc37ad607b698473)

private def u1638684 : Coord :=
  (word 0x115a84d25005b63157ee3ae80bd51aca038519a63222fa03
     0x75bf21bc5d03f02b22d018fa16841ae1c2e53c2ce1e9cfdf,
   word 0x181ffb2214e8fc65c309295f89478ee9b62880926f314f96
     0xa7c4b449f91ebf28a80a7003c0cb95c09f4cad1f4a22b029)

private def u3277368 : Coord :=
  (word 0x8e5d1c9d3936bc024cb0702a1bf9d3f34bd079f0f3dd08a
     0x40c597ceb3cd2d70c5bd96520a5cf1068801823f5be8ed8f,
   word 0x12889c00bad1db8ca1d64e03f356b9b4bb8d77bb4775c247
     0xfe3fee66027789d1cc94887533cdacef1f29452b5f1f24fc)

private def u6554736 : Coord :=
  (word 0x78597889b2a9b4b0875ad316338f3aaafd3ce5197f0593a
     0x347af671d506b0b8fcfdb6a4c64928d18bd3704481a18758,
   word 0x11b089f8d45af7bf93bad8e5424fb5edcfac06985c754b52
     0xcff6bd066b116e94f44cf7c81bdd7fe6c79a20e451427f10)

private def u6554737 : Coord :=
  (word 0x3f734752122c33847c82a5ca62a7f97ef385e4ead4253f3
     0xf3ebb718729647e5fb160f5ab8a6119f5864135ffa2fb3c0,
   word 0x15fcc2c95771f53898a88c7cf9fe700160b252167c7f4a52
     0xd3c5d5597f532d82b02b3cb9368744c8a026f3fc67ccff78)

private def u13109474 : Coord :=
  (word 0xac79e520d1b16836020b3789dbec96248eae9c810e130e8
     0xb2db0ef10936583f6e11b04f1e58784e6ca5a669cbbad33e,
   word 0x524dd9d314ded3abfb9adb1147bca9185dfe73aad1f419c
     0xadc3f287e24af7ff7540aed7c8d6daff5d4c9dd408165e88)

private def u26218948 : Coord :=
  (word 0x95ce65665447a8e7cf84a6508eedbdc0feb2ae4190b285c
     0x18f2acce7526bae42a0f44b02784398357c8219d84991f36,
   word 0x113765a51859142a84295b7970449fbbb415508715bf87d
     0x22cff9cd642ae6811f21bd513c9783e3442ec7a484af1aab)

private def u26218949 : Coord :=
  (word 0x3e68496776c95468327c4d728ba7cea34b8af1c4e87d90
     0x5b1e76ca058f66701638571426bd435f9581298538b151e3,
   word 0x10f38f5d367c477faeb9ad9bc4c7e72cab45f9501c0bdec4
     0x6c0a45f54e234a619e7ce4c341d438b7dcc1be39679f8ddc)

private def u52437898 : Coord :=
  (word 0x6798c00f8d6fa0ca28e6ca72fe3bd0b3e647d97d7925c22
     0x3bd035123e3b4638fe09f5bab95a52803449767a9a282713,
   word 0x1076e0ce7076fc85c9f0117cb46024cd06ab13edcb6a784c
     0x9b0124daa4cc9cbe0084092d9e5cdd740fceae9fb6863bce)

private theorem nsu1 : (curve 0 4).Nonsingular u1.1 u1.2 :=
  smooth (by decide +kernel) (by decide +kernel)

private def uPt : Pt 0 4 := .some _ _ nsu1

private theorem uPeriod : 52437899 • uPt = 0 := by
  have h1 : AtPt (1 • uPt) u1 := by rw [one_smul]; exact ⟨_, rfl⟩
  have h2 : AtPt (2 • uPt) u2 :=
    h1.mult h1 (by decide +kernel)
  have h3 : AtPt (3 • uPt) u3 :=
    h2.mult h1 (by decide +kernel)
  have h6 : AtPt (6 • uPt) u6 :=
    h3.mult h3 (by decide +kernel)
  have h12 : AtPt (12 • uPt) u12 :=
    h6.mult h6 (by decide +kernel)
  have h24 : AtPt (24 • uPt) u24 :=
    h12.mult h12 (by decide +kernel)
  have h25 : AtPt (25 • uPt) u25 :=
    h24.mult h1 (by decide +kernel)
  have h50 : AtPt (50 • uPt) u50 :=
    h25.mult h25 (by decide +kernel)
  have h100 : AtPt (100 • uPt) u100 :=
    h50.mult h50 (by decide +kernel)
  have h200 : AtPt (200 • uPt) u200 :=
    h100.mult h100 (by decide +kernel)
  have h400 : AtPt (400 • uPt) u400 :=
    h200.mult h200 (by decide +kernel)
  have h800 : AtPt (800 • uPt) u800 :=
    h400.mult h400 (by decide +kernel)
  have h1600 : AtPt (1600 • uPt) u1600 :=
    h800.mult h800 (by decide +kernel)
  have h3200 : AtPt (3200 • uPt) u3200 :=
    h1600.mult h1600 (by decide +kernel)
  have h6400 : AtPt (6400 • uPt) u6400 :=
    h3200.mult h3200 (by decide +kernel)
  have h6401 : AtPt (6401 • uPt) u6401 :=
    h6400.mult h1 (by decide +kernel)
  have h12802 : AtPt (12802 • uPt) u12802 :=
    h6401.mult h6401 (by decide +kernel)
  have h25604 : AtPt (25604 • uPt) u25604 :=
    h12802.mult h12802 (by decide +kernel)
  have h51208 : AtPt (51208 • uPt) u51208 :=
    h25604.mult h25604 (by decide +kernel)
  have h102416 : AtPt (102416 • uPt) u102416 :=
    h51208.mult h51208 (by decide +kernel)
  have h102417 : AtPt (102417 • uPt) u102417 :=
    h102416.mult h1 (by decide +kernel)
  have h204834 : AtPt (204834 • uPt) u204834 :=
    h102417.mult h102417 (by decide +kernel)
  have h204835 : AtPt (204835 • uPt) u204835 :=
    h204834.mult h1 (by decide +kernel)
  have h409670 : AtPt (409670 • uPt) u409670 :=
    h204835.mult h204835 (by decide +kernel)
  have h409671 : AtPt (409671 • uPt) u409671 :=
    h409670.mult h1 (by decide +kernel)
  have h819342 : AtPt (819342 • uPt) u819342 :=
    h409671.mult h409671 (by decide +kernel)
  have h1638684 : AtPt (1638684 • uPt) u1638684 :=
    h819342.mult h819342 (by decide +kernel)
  have h3277368 : AtPt (3277368 • uPt) u3277368 :=
    h1638684.mult h1638684 (by decide +kernel)
  have h6554736 : AtPt (6554736 • uPt) u6554736 :=
    h3277368.mult h3277368 (by decide +kernel)
  have h6554737 : AtPt (6554737 • uPt) u6554737 :=
    h6554736.mult h1 (by decide +kernel)
  have h13109474 : AtPt (13109474 • uPt) u13109474 :=
    h6554737.mult h6554737 (by decide +kernel)
  have h26218948 : AtPt (26218948 • uPt) u26218948 :=
    h13109474.mult h13109474 (by decide +kernel)
  have h26218949 : AtPt (26218949 • uPt) u26218949 :=
    h26218948.mult h1 (by decide +kernel)
  have h52437898 : AtPt (52437898 • uPt) u52437898 :=
    h26218949.mult h26218949 (by decide +kernel)
  have e := h52437898.minus h1 (by decide +kernel)
  exact (add_smul 52437898 1 uPt).trans (by rw [e, neg_add_cancel])

private theorem uLong : Long uPt := longOfOrder (Point.some_ne_zero nsu1) uPeriod

private theorem wLong : Long (11 • tPt) := longEleven (Point.some_ne_zero nst1) tPeriod

private def t4 : Coord :=
  (word 0x172e7afb583174e18dc27dc807c19f8ab2e037aa72606e6a
     0xfb023d80d859388a02920f8e4e81aac7e2cfe01b0e26e9d1,
   word 0x3837b352f3172e9f8cb6a9cbe47cc280a1e90b85ae7ae1e
     0x522dfdd0417e244d28777d209fd11d5a63cd6ce9d4ad251c)

private def t8 : Coord :=
  (word 0x16f0ddc3e12edc718b5d3d81da9b4c758b6d06d878635ef4
     0x3709365c4f50df11cea437cae975b16a551705b706f1426e,
   word 0xb1d3ff1d5e3528b37deb52ea8b3f4fa55057a8221fa45f2
     0xa33e1f00cb7e2eea94cdafa2459957cf2a531abafdfc7298)

private def t10 : Coord :=
  (word 0x8c2493492990f51187cba8bc6e7a9e46cc5e262e6821338
     0x23a68d6d797db7780674bac4f2e794ca92b236549496ef73,
   word 0x598490ef5087a8d829a9f14a143e3e46d054753fbd8c089
     0xf7aa04148c4f031cfa66b8e1b76fb94bb1f8211ec1bd31d)

private def t11 : Coord :=
  (word 0x10cee52c7acc7b6426e553e07d47188cdf3106d31ec0c2c0
     0x8986024a45db957a4568c285b04d70de8caf56948c901918,
   word 0xe813a76a0087df5f5b4597fb4f22ecd65a025f47df09415
     0xd1b8a37209bdfb4ae1e9d8a28da3b93afaef96c138ea0f03)

private def baseRow : Row := (t1, u1, t11)

private theorem baseTracked : tracked tPt uPt 1 baseRow := by
  have h1 : AtPt (1 • tPt) t1 := by rw [one_smul]; exact ⟨_, rfl⟩
  have h2 : AtPt (2 • tPt) t2 := h1.mult h1 (by decide +kernel)
  have h4 : AtPt (4 • tPt) t4 := h2.mult h2 (by decide +kernel)
  have h8 : AtPt (8 • tPt) t8 := h4.mult h4 (by decide +kernel)
  have h10 : AtPt (10 • tPt) t10 := h8.mult h2 (by decide +kernel)
  have h11 : AtPt (11 • tPt) t11 := h10.mult h1 (by decide +kernel)
  exact ⟨h1, by rw [one_smul]; exact ⟨_, rfl⟩, by rw [one_smul]; exact h11⟩

private theorem runJoin {f : Formula A B a b} {g : Formula a b A B} {base p q : Row}
    {l r : List Row} (h : runTest f g base p (l ++ [q]) = true)
    (k : runTest f g base q r = true) : runTest f g base p (l ++ q :: r) = true := by
  induction l generalizing p with
  | nil =>
    simp only [List.nil_append, runTest, Bool.and_true, k] at h ⊢
    exact h
  | cons a l ih =>
    rw [List.cons_append, runTest, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

-- Paired orbit table checked against both predecessors and rational maps.
private def row2 : Row :=
  (t2,
   u2,
   (word 0x8a7c545d85e31b8ee0901cf227af450aff4600974c0e417
     0x16bdae3b8a318751e41759d8668c31da405d5eba25a20e61,
   word 0x1980b3aafee8a00ea4c7cdea661068aef0e09ac47aa49eaf
     0x60f56bf0d99d160ab1347946ff9f3211dac841df7f8661a4))

private def row3 : Row :=
  (t3,
   u3,
   (word 0x4d1af5de82bc6d58d21f388ed75bd171e696013915dc35a
     0x8f45f237f08894da692af2f73b9b7ad67e962a3594ba0013,
   word 0xcaa1f14bf362beae6e02e17358fc4321bf126d236a1dda
     0x246cf5062772fe97d3c82a93ffbbb1d7ec019de031414d47))

private def row4 : Row :=
  (t4,
   (word 0xa976641ced260c0097cc9206ff33e217bc847069a85b8ad
     0xbf58528db956fba1553622f6fca0ed03f86cb5b8e33356c6,
   word 0x826b70f699b8b85d4d059be9009e18b74af5603ef8a473b
     0x42aa404e640f8f34dcad2f25dd80e77128d2abd1b941d6e8),
   (word 0x1fb76e9d339aae14cca9604ac746313fb47263c62385dae
     0x36e45b36c35e1bc2643d0df0ae62b208a1c4e5ee0fb4361b,
   word 0x9a384af53ab9a966125a1c019bcb6a0a5fde2f8dfcb0123
     0x8304525f9313938921aede5327a6bb4bbc7688899250e9cb))

private def row5 : Row :=
  ((word 0xe6aed28a95c4eb152084cdf825a337d4a9ae3a45f05d2ea
     0xfe5668411d58c6cb6774e34c1d0f26c6cd0f05242402701e,
   word 0x1769ca6c45a970a5844f5060643dddb3afef0868b688e582
     0xeb92cfaf7b94ca50a83e623854d0eeca003a591bd152098d),
   (word 0x34e4e27bd7c43ee0fbf2853eed91cadd3b1f4185ce4d9f7
     0xaca8be20eb58f8fadd5d7133ed699bd405c686dcb24546af,
   word 0x86526ab7168a9e10528b4bd825387408f81564329165f31
     0x67840eb93d31b7d59f66c59baeb448cfce5a74a8353b9509),
   (word 0x1944fb85fbb6fb9de7aecb5e400dd0b5f24811bdafc60c9a
     0xdad6ba84be124247dfbcc122043a66168a8ddf884458a261,
   word 0x9b1257980c3e11344712597f112a3a6cd2015434a7071b8
     0x54c59359a35fb107db71983a69738a941a58976e29530602))

private def row6 : Row :=
  (t6,
   u6,
   (word 0xed0af43d144dac091bad01d56f52a3aa4b6403edcf9037c
     0x157295fd78594afd709472141ae720548864def75879f139,
   word 0x198a2940848e1bd6af189a60fa7f9dab4b83c6a6d4cee3a1
     0x3a43af958fd593dd5ad4fe8a1676d58531c735f21e6c5882))

private def row7 : Row :=
  ((word 0x18fc1e6d27700f64666adc73e741ffbc9616470b9f7f386b
     0x355b3294962ac33686fbcca00d313708e71d30679a6481e6,
   word 0x12256f798ba0b7ad25dab5ed10f23d2d4d17d39ae74a5ab5
     0xaeb5fca4f9203c36d19c089ab0c35b16282855538e660069),
   (word 0xb5c9e70d8c4d41aeaefab437867bc65f9bc77396a721fb8
     0x686c3347b42a56a8ec089d611742c6fd3d2ebfeb9f95c416,
   word 0x97e7b3dbd215b2349c6a2337fd1b4581b1615d58f2debc9
     0xddbc6daa939e5dc753e32483cf189b09959ed962bec197f2),
   (word 0x970d180da2cfc9182a46afdfed6f642afdb6522ee6f59c0
     0xcebc8ff16c8c0e48c70f0c2ef3644891fb8a3e63f37dbc47,
   word 0x11c6addc9d771f7cd58efe579e7d58fcf59d84e807d6878
     0x790cf885ca563d017281c82b842a4a2e27d33c02db42f6e4))

private def row8 : Row :=
  (t8,
   (word 0x1912065743a8a3c1ba8fe7ba825df79b0fce70619e99756
     0x6091d80462a09954caf4a58df06fdb2cc82dbf941c8baf61,
   word 0x6a1e51879f399d9fc81e3f0d0881b146d98f3868f3b98f
     0x2707c985b50499958f6f92276e93f0053f904873da3f4b01),
   (word 0x14437279ae1b1d71959a00169e60aa6d0936b89ee2582a9e
     0x591be87526383b2bc8e8a0fdd636b3688f11cac270a067de,
   word 0x126e9204e008852b8f19d13f8718120e0265ce21459cc96e
     0x8e17ca21f908ca44c63d43eaf87952c94fb72cf59f2f9187))

private def row9 : Row :=
  ((word 0x29c9669a6b2c9c0820f72d4410718a6a3aa935c2f6a3da7
     0x9ffe0d3a35970977f7515ea2c5941866f4e905a0ce885d14,
   word 0x17bc32c48bb6fb0a823491947c345be2afe6685a18015e4d
     0x7f1ef44a64a1a3314fb5b927971b7c3990e157bbe0acbf28),
   (word 0x1506c244ddaa6e0adadc76a0305caedfa0bf54d976a28281
     0x98ffb2817e44afe5d4e889eb3f2e4421edcdb425b32aecb8,
   word 0x11004070b61886df3f1f21b35052a361ab1242a90800bede
     0xc0dbffcd0dcd013c7e21a8c6c573a5cd6ab84cfe84fb6629),
   (word 0x1ad05d66d87d0c8cb529da9e71591309a24e03ec54dff79
     0x55bfbe80efa39ad83de1b9595cdda4da231eb2d053216b4,
   word 0x5fd87419f239c72ebd5f76a423bba9b2ed65e4884233f62
     0xa1bcde99d167dc9e2f8b8c3553c2ded496b4041e67a52ab6))

private def row10 : Row :=
  (t10,
   (word 0xbfcf95daaec74da0bb3344c6eabb150c8875ea662b2a125
     0x163393d866c82f0a81e76e7aa656df652ad871f62d7486c1,
   word 0xc479a8081620a56e9b83b63e3bb9ebbd585565dc5babcd9
     0x964ea6f39948d2c6f45134e04b0f185c0688187db17bdc5e),
   (word 0x4c41c5f0c8dfeda342859d67ced872bf5df179333272813
     0xcbc557c4dfd0210e8f55138060c16299a42d8a75446bdd53,
   word 0xfc3dde0d47f5ef3985d4a308c8f7de83dc9381af19024b1
     0x62f817c8cde91ea3c7a141f836cf0b68587aee9475d95082))

private def row11 : Row :=
  (t11,
   (word 0x7897a4b4126bc8bc511bbe851a3520dad1b80611cf3a887
     0xe144ef843f8f2173ded1dba8faab043aa23df7b3fc46d780,
   word 0x968f2032d485e97ccdc530997c0c60b625931b9ab04c24d
     0x828d3b65a9f3c63b4e31b6befde79d5238c385ebf80da6c1),
   (word 0x7fbce7b28799e33bd74a4a909ecd5f2fb76e182e96a1ac9
     0x64b5c4c0ea58a90992a008d3247b521e7062f37c90c0e0fb,
   word 0x22e6e2d735cf1388d18540cbca197679f56ef5de204455c
     0x82488f8331b5c320d3fda1e0db7bdf26de129b60e3a92eec))

private def row12 : Row :=
  (t12,
   u12,
   (word 0x12bab93cf4304cf018672adc810da1e63b8f01f48b600afd
     0xa7f95a468b9559f16fef2f07ff3f32a150f3bf1a0c514003,
   word 0x18d876cb3160f08702777167eefee9103639d840d55a8e39
     0x53cc5e33afa047f405ada347ba3286c860b855be7aa275d7))

private def row13 : Row :=
  ((word 0x16553ddaae8c99ac9dd0aa6517ddc611c8e3002e033ce6b0
     0x450d24ad2f78300bb81e1173db0088c7cd5233ebd45d9142,
   word 0x11a85372075022a7c2ebc5ac28b35a4dbc85b38e63d4f92e
     0xb416bfe70f556f75b4c2525a0e1c65ef3fe4cddf72c57a84),
   (word 0xb06691f557e5c9a07a825746950a8373f8c9665798a6abb
     0xeb592845d709edb4a32c065f446f9b9e6a7b4b00c1e499dc,
   word 0xdccf2ab5342e92fdd6b3248a9737dd5e8594ae98f964612
     0xa715a76f2139c4b26d5b9e8c95465e21d7ce9bdb4f976ca2),
   (word 0x15e875db4e59b56e9b3ea01aada7b8a8baafe09b23055b8d
     0x1b48822c115c010a459b848070f1d19df4bef3b7b440fb3b,
   word 0x382a8ba51520cad1a32d9331446d3360250ec1e7e2b120d
     0x8944014ea9ca2406c82d36c2160b67a2b306ef18675da3e3))

private def row14 : Row :=
  ((word 0x105e6a5f4e31f7e5bc509a4f9d2be35b0a97a8cbcdbbdd2
     0x9e198ccac3d1d1255fca5fa413e489b41af9d5268e8ea706,
   word 0x32e0f72fca0e02c1b3b3678b58c397438fdc50f4a81907f
     0x5762bdd75971fe735e2ceb0934e6475a77d6d75e42f27545),
   (word 0x115719930b1ddc52516c034dbf76f331afca8494c8b1bbbc
     0xce07cc7db5e8acbf9c6ed13f4bedd6917c84eae5393c6fc8,
   word 0x18a4054cb3702349fbc9265b54d124001c0f0dadb6306f13
     0x4154a5251a0bb25ffb3526f26d7b0aaa5dc87bba33de7dfb),
   (word 0x2a82c19c1ab8387afd58502f1126297ea03bbad79394fab
     0xe008115fa9881a2134ae49151a383676704cd47276af9523,
   word 0x2c1cc4e42f6794d11e58887d1d6122f6fd9eb3bbfe8a5a3
     0x3b621b738f0324fa332c38f065e814ac9316e30102cd58d1))

private def row15 : Row :=
  ((word 0xd5fdde35dcd3cc229b68fc8f26e471f871e0e9c4ed7272
     0xaa3a6c01c3ae6e0c5a09c9d82b995d5e94469cd14266b2ed,
   word 0x16ba162fc4358fbe7adc18faf5f3da27dba99181b0530afc
     0xa431dffb4ef7844c245f96c024af3c941e53300c3dd2e77c),
   (word 0x2bdc01b0a452d0a4c1fefdccc9ba48b752ca9cd4ffe9d71
     0x8e18d64a374884b13db086f11e98b51b1eb091d63ffa5646,
   word 0xf0d52c6fe838931b78054c9a694c7429239ed1f4cf5c9bf
     0xf2f712d25b92f94653fa4655505a3e2621b57aeca03cf95f),
   (word 0x10b74fd1957bbb6ff99d15d4647fcd1342e2541b670478da
     0xfb482a42ce6be217648a495efed27d75ab7600cb55d5719b,
   word 0x185d291946f41d823de69a7e687204f94c6f227be237dd2f
     0x9600ffa758592bc66ab5f77b42b1611c8752a98ccf2c76af))

private def row16 : Row :=
  ((word 0x140a3e9463a668d99ffbac8f9bc6f358f85a3f1a65c9ca0f
     0x6fd62eab5587ce1589b3875fa1ece8e9511ef5df4a9a0a1e,
   word 0x82965c0e05b4ce9fe11f88ff27f2e67e10e732913678b74
     0xdfdbfe45891adc9a4fd20895d46078e4ec01c26513f98e6f),
   (word 0xa3617736d150c06d361e059b5fd296084bfdbb8a1dfff57
     0x4716ee387b09b6303f43d7db32eb23ec6910fdac2f65bc36,
   word 0x15e993cf7b3d853a53dc8f9b4a73cd2e01221cb75c25b4f2
     0xa1346b2500116e5ea08da44da9a61a9942c2e9a97e86bdad),
   (word 0x704ad20b0700aee15b0dbc24421e6a3a7b4f00fa527c34a
     0xecf22463654679ed79faadeac30d034498d9eb5db98482f2,
   word 0x85e2372f2521943599ea4f231ccd7e4c65b34ed55b7a12c
     0x3063052fa9fc57c1ae69010d26b83bdf813e60d2a477bf23))

private def row17 : Row :=
  ((word 0x8b3882c2b9fb34d336b918e8de547bcce0bf4e5cf360f2
     0x4dee4f03eebeb1c715cf720b61669f58b3a725a79c3aeea2,
   word 0x14001d1cdf20bb47120b3761e85636d5939147918dad63ea
     0x6b8e65230a9a9aba64e82a6cbf1779e02cca769cef6c4b4a),
   (word 0x20e5cdd7e49ce170b37a0a9cc3a7989b96eeb32ac356111
     0xb7c0f164dae3cff9d67be1f0a07c940b141915a9998e46b2,
   word 0x163cfbec307580028c548b7fc2429d8f5c4779ee56c2c3a1
     0xe9f65b8fd6caea54e756a99f97e9784432cdd4531b91ec0),
   (word 0xf0a889636a89b4412d51b031a65e21ae9c408e3683bc3d3
     0x7d72b36bba71e9fd1055092abb1b14748b1a54e235983c53,
   word 0x1360212915adacf6f921d0bd5c6fce80667358e4b978dda5
     0x73fe59aec1a4f4eae3b8b8a6181de4d232b1c631553c36b5))

private def row18 : Row :=
  ((word 0x13b327b9bad063fe3bff1391f1f9db205df6ad2a8873b04e
     0x6a2ed143a3e797295cceaec37b8a54935a28d9c8a5dad7d5,
   word 0xfd5e2c5911c928c56d62dcd87503daadbca81eebaf1f69d
     0x6f71d980cc6589f6eaec7e07c2c01db8d67ef0e86315f148),
   (word 0x16943dca2721b70bfbb5ca58043531d10c0e34713c83316a
     0xec39d6b34be0a8ced22900f89c7cd17728a6b937a58d82b2,
   word 0xf70afc9885049ca87a97cddd3808539ed17ca2a77cc7e26
     0x7088e473d2bc64b40915c29113e5453d47ad1b8a2ad357c8),
   (word 0x8e46920a25b18676a2e1744c66ba350e5470645004b7ad5
     0x3f6ef8605d1d37927509c9d6299bda10dc4d116dea93ce37,
   word 0x1505789919533dbbf0e707435e8acb3427bec56c80b90a17
     0xe500c8925e55849e22454f359ad228f2789e3cc00f48a0dc))

private def row19 : Row :=
  ((word 0x395f86fc0ce5b212c159991fa9f63fb74b6406bba322ae7
     0x1074f5cc72de3ee04dc86c692fb777ff5c7870af0305633b,
   word 0x16e5da63931bb14c77c9d55ebdebd62b23e4684b36e60ef
     0xe69746465b938b6fc1268c4396d7c0830a6d08a04fa161ef),
   (word 0x109c6faa004968dbe13b5add6cdeb72599facb85ef77adcf
     0x88b74e0e41c44896f8cbb7c9d8f149aa5f098e93dd33b5f,
   word 0xad1fea6a46e0784b9baf850b807691b518cb95ed8ea497d
     0x7901cc337227807a39118bc03beab28707e3027567e1cb9a),
   (word 0x18e8ba1e4a61b4ab30f1a682aea9d0b97deff6293b1f12bb
     0xbc9e76ead9f738018cf212094a18c018f05fdfbe83e9671d,
   word 0x913969dc7c18786994a637718ffc7948cdc1f70d098e983
     0x418d71eae5623fbe05df57b091ee6aa35eabe9c686c8cb4a))

private def row20 : Row :=
  ((word 0x1318baa9c5f110d78ca24cae3ba0deae143f3c0e81da76a2
     0x3864d0c88783f7f22a21ac121ee23a503ab0ee5747a7684a,
   word 0x620829806247a5f9a473a635a8b7a126cb947e15741acd
     0xec7c2906d9ba6a61d09d70468a762740dd61537ef4d4b554),
   (word 0xdecc161adaf7a45d742eaa471ee1ca91505e27a860e7611
     0x31edd721ce6ef6721b56d25acbf416f6b7d06d6e56772890,
   word 0x8cdc1845a7212a227e2737c2011d34fb3d77c12498485b6
     0x51564363a582cb303138b2553a4b81ea926bd23a6f8632b5),
   (word 0x120a327690168eab3a07200f5ebf0adeb1268574d3c885cd
     0xf26326c273b2eac427e8e5046b20a13ae81469929972fcfa,
   word 0x9e59550574c32059086d676c9f2f746f05abd0e85452655
     0xc2c364420b32a8b6a3a4ca6eea92823a3ac1de81d575046e))

private def row21 : Row :=
  ((word 0x16b2a22385e4b6f0cba412c6eea41a9c81c118ad5c993607
     0xa38675bf225beaeeaa1c06701d20d87a98942cee3ba859b7,
   word 0x9254bc7fcdd294c2196673d37116d0e801ea4503830e882
     0x3837374c74f3d093c12faaa31377930a732238ce5273eefa),
   (word 0x14849ca97da370e25ca5b07fe014fab80ab62251a19f9839
     0x1f43a82256812ce57fc262c48ea80c941372cc8e110064d9,
   word 0x196acf373fb54bbe0d78e8f3830de0c0b240d25f9d101b37
     0x1fe17e81c91cd13bbfa3bc39f2d6f2066f97f1de60228fe0),
   (word 0xa6135aa836be7f0296772674b2a0cad65fd9ad12b2bd3ba
     0x65473552be48cfac0fd47a4ff30ab22c1606122092da9bbf,
   word 0xcf5df484a68064d357f6aa8d4083157d13ee5963fcbedc9
     0x5af692c999c8ca6e4a298c94e646b2e5f17f43034f0fffe0))

private def row22 : Row :=
  ((word 0x8a7c545d85e31b8ee0901cf227af450aff4600974c0e417
     0x16bdae3b8a318751e41759d8668c31da405d5eba25a20e61,
   word 0x1980b3aafee8a00ea4c7cdea661068aef0e09ac47aa49eaf
     0x60f56bf0d99d160ab1347946ff9f3211dac841df7f8661a4),
   (word 0xdd3d518507b24e90fa91524d6269ad405321d6d610bff09
     0x22a1831a65aea799e5f0b3d51f0f5f1f07c93b195cf4a6cc,
   word 0xf364250f65cf21a389daf56b176da4a2e8227049ce05904
     0x8bb82bad7f6180bb47ebd65e19abf9a831091142e22fda87),
   (word 0xa65c4afaed4c08a64feeac56ad763051876706c9cbde08e
     0xffd8ed74c2bbd0e5b289d884ae568927eb438f90e0f2c30,
   word 0xef8be5f54556a1ffdcc09589f8d8bc5e7f971fee409c868
     0x2c15396687a0439dbecba6be7f374c694ea4c215ce4e1674))

private def row23 : Row :=
  ((word 0x3c754eba7cdf7609df3f29c50e9bf60b17f4de1270ea901
     0xf139316010b50ad54e795286398e9cc89110f9e4d983a53f,
   word 0x15b9d1dfe0afa003d4d49eadfab8c13977e6252c5bd1375d
     0x81e929711a8c15076b5e01f4b00bf7112d1b85ba09b47af4),
   (word 0x3c7788dc919308f577a209bf42e1644ee99480cd3d77de
     0xabfc81c2be3c5ef06e09317efa69ec1508a558e5a417b8ee,
   word 0x7f87fb41ceb10f6f41f2e95319f599368912109ee662e32
     0xf9d32a9fb58ec56dd8adca5e8f0c6efcd56812e45d99c687),
   (word 0x14ebba8e83fb9284494bdaa8635a9024e24e1f6983f8a9e8
     0xa5316bc79786afb08098ced0787d352c5f1849d858a8bcb6,
   word 0x131c8ff5f8a6901f17b8ba14cd038413f45425cce9468802
     0x4470c98019b4f799e6e62d3418e1b42cca99171b58c1fe56))

private def row24 : Row :=
  (t24,
   u24,
   (word 0x130e554944c09f6441b57ba17e9978f23e5c3e5b4d45ff54
     0xa0173cc0ffefc59720de1a37ebfea790e86ba427194e6a94,
   word 0xce967e956f736511a9282c7933b4a07ac232c9ad31abc2
     0x6572556ba49910ec46db7a4e893df09f054d7aaeec97b396))

private def row25 : Row :=
  (t25,
   u25,
   (word 0x6e3aa7411bf6df389d0795ee880a91bbee3b56dd674c42e
     0x776731a4afb014a0eb8ddbdcaa733b6aa64e30af6672e59d,
   word 0x1136a13c2443c45c51b81496de4b0215aa647941a8f16272
     0x483e2fce93aec81742f229f0d4f8e48e95371ddb08dddc65))

private def row26 : Row :=
  ((word 0x158743280cb3eed2671084cda8c3aaf2e25634fd315b6d72
     0x7667869233762784bd63a5e05ff1957e348008b1142582d0,
   word 0x2ccfe2153121918e11492303b91a7f92bdccf404eb4acec
     0x55dff2fcb492942b9002ae77c2d884a6db0caa121c128a31),
   (word 0x24d58e38742bace9b3b68874e4711d20d3b08f9ecf8090c
     0xab45b382b65921d3902f20dc818d1f6c006ebe0992349485,
   word 0x327bc9c9b3e473f1acbd5346376376dd7d8152863d03ae1
     0x403f44fc9fc83ffeae2e1ec8d76ea85b34589b823d0c8785),
   (word 0xd8597e25e8f7093bd932e0afdfaf1a72732e85e03bdd901
     0xb9ff254c24bdff748cddb12a4f6035b05b3652e08b314c,
   word 0xce80141b7bb2b3f64cb8b21ac130395e17e8962aeff5828
     0xffc185b69c5fd1544cf36bb026e266a9394fd24d77c703bb))

private def row27 : Row :=
  ((word 0x6c0080839b0c68b16c8085e17cd2383336052fa9a6c66aa
     0xd8797148463ee1241f1044a725f141b3a1b3bc92385e00c0,
   word 0x74871d796d00a2d9dfc259c62704a54d1ebd9dda92bb231
     0x5164a6c9567a35a56ff5fea5f85fdada670e76145cbe1e7e),
   (word 0xcebf7f83fcc69244cc780b174a000f2883a1ef47731be0c
     0x4490b7abe71dd31ed0f18d88f67f6fc5fe7d162e59391648,
   word 0x152b65b530e0900994dd8d029831529091e0ecaaf60e35f9
     0xc5403644104ed58cb1b8e7bc8ba6df9610d6b8b097432838),
   (word 0x6d5e9cf94cdb6766c5a8a76b4c6198bdc891c81867ddaab
     0x5c7fd300a32faa022b7187cbce0da1b2b840b57ff6428a71,
   word 0x799705ed8ddde43ff7f7ee4dd3c048db3339b4608cdec29
     0x5c44bade301994d1feb325dbc62dec9dfae88ccbb308bdd))

private def row28 : Row :=
  ((word 0xd3643c3b693c93b441256c7e151363de9178929bf514486
     0xa2dc2bb0d7c70cf786759387fdd7303be2b67b1d1815fede,
   word 0xaf1b3f1e55ffe5c1a391069aa049d7fa7a5cf1766e42a61
     0x567a972233ed7e8be077738fc18811aa495c4f1672000717),
   (word 0xd5fb650f7631418b6ffec1cbd5bdd8951144d059050acde
     0x92e59628f65150e243279b4314b2650d8a6a89d982b77163,
   word 0x145a36afe5f1e3ebc8e942c5acafd08f416a556970126be3
     0xd76e3aaa47a624b908460af27735d74529f043215361f906),
   (word 0x144404f3eb025f42feb439055579b50081b785986ba4cec3
     0x9adab690eaae39486ada340b7cd8d93dbbc09f2efd75bfbb,
   word 0xdc139e8588e0563b2ed6b0bcf30312bad3dbd33dc6dd0c3
     0x12f90d2a96923cefa40a0488b173abb4657acfa48ba1f8dc))

private def row29 : Row :=
  ((word 0x18522c01688c2a631599f4fbf622d9faab99423483edc893
     0x84b6855f3ed3024b410666cbe8e09c70df664ec7ababe292,
   word 0x10e6d51afee209d5b1e5ec146cee7d0a45f501d01a7a5298
     0x8352db3408b4c437ee5b5330f0a8bf083bc1b46bff43a26f),
   (word 0x9fa4506fda4ca16d9f61dc3d2f604f95b5bdce439c92213
     0xbcc7f738fc2e0a01cee8b92f07205c0798c047af3f437dfb,
   word 0x15e87e766f6b7429647e238d7bdc347e46886a9d91299582
     0xbf1659f006e5be69ba5fc081d2190cd20fa28ecefe47c739),
   (word 0xb24cf8704d019eb149fae653032ea981183161a15d0b583
     0x47c9fb866cdd676f0febfde89deaf505c17a194e1b502037,
   word 0x3a140f7582838e2fde2d0192a2d702ed18df7124240829
     0xf8a890e1d467068b768487a9864d152c44f91e2eed8ab6a6))

private def row30 : Row :=
  ((word 0x1513449d9364b7fe45053ccc51801301e6b3144b85169a39
     0x5d82f95ce9a5b114754eeebec16b6ad37b352c2a427f3444,
   word 0x14bd5df5249839793c353463bc3bdd608ed7323f741416c7
     0xdfb2fb06f9f39f1e0abde85f41b6e9384ba75e23f0c959b1),
   (word 0x4e073eecc35284339bb856e9d48966991eb60a79011f6fe
     0xda30126857692e90e09dfab18579e4b60719cdad72a85866,
   word 0x1530b37c470e463401520cdcd25be131798e413e068c92c1
     0x4ff7c9f7d6850057d3bc38da8295b4171dd5b4ea3cd6dd66),
   (word 0x107e180aa9fec068655ec18594a340c52e637d69da44728f
     0x743f5861da5f658993bc243db03379befe39c757767ad20e,
   word 0xf187dcdc135c1add4f54fb8436324044777dde00d6f4841
     0x69f7665d88f812394ccdd3eff47843baadf69fe44829310d))

private def row31 : Row :=
  ((word 0x306209becfc1e9dbdb266c16c31792a936aca520881b0fd
     0xb862fcf0ff11152402ce1db722c6aa411fd05c4f045798cd,
   word 0x1660122bbabb42b1234a94c76258a4b4e74eb8e1acdcc7d1
     0x8363ee8aa5085886c6bfea4aa948bdd700f7f18fd5367f44),
   (word 0x14c60d2e5f300c8b08064c507773fd4f99492747bf267c10
     0x3e559a98280d01ebf52fb4a0a74803d92d0052711364127,
   word 0x19b28f70f20254d8bee981fd9cdc780aa36010ce1b26a8d4
     0xc4eb1672f3f3dc11774cd2e96c3980fd2844dc28d9a77fe5),
   (word 0x15d865a86f4734f586d3f537dce24fc852edcc36f061f63b
     0xf608af8a9fbca89e9a21240ccee6cc8a22864a650ab2eca,
   word 0xa148f342093688799b72c5a58c10a46101b330aeb493351
     0x13f5d294cac3978faf26c365bd98a43132da7f78c967f684))

private def row32 : Row :=
  ((word 0xd621a04842a33742d858c25a7972b5ebce1220c92f66ed6
     0xcf0662e70f1bb5050ccc3bee3595df5494fd55229f6bba62,
   word 0x19b19319a34ea753d699bb31a1a78797489fe834bdff74e9
     0xffc85ad13af5dac9585866b58ecd82fa5fca2e07ecf9426f),
   (word 0xf1c2677cd787315562fe5bc657ffa9a2f7877add535dcbc
     0xc8ddfd846590851e3587f81e0b65eda526d44ab057354e88,
   word 0x17d716ef5a1a06fd36a5225f1bbdd05d5c70a16ae3a67c36
     0x41f3eda676326261f4da922517df74eeed55adf577d835cb),
   (word 0xf369ed45583794caf52290207313c101906afe504c56fc5
     0x9bbfa2af898824669726c8f7ac56f12a7bfd971bde5b864c,
   word 0xb61d1b554af6d900ce67149b19b30de3b80f0a124770c5
     0x12cdee1a6a6ede8b2180ada714cbf548107cf4d30ba49346))

private def row33 : Row :=
  ((word 0x4d1af5de82bc6d58d21f388ed75bd171e696013915dc35a
     0x8f45f237f08894da692af2f73b9b7ad67e962a3594ba0013,
   word 0xcaa1f14bf362beae6e02e17358fc4321bf126d236a1dda
     0x246cf5062772fe97d3c82a93ffbbb1d7ec019de031414d47),
   (word 0x20b676f23b8534a2357e5ad9bad21efb9556e0a622c6124
     0xb8279c89ac46fdebddcb56da0da5f6f4a5fe533b4e6b3738,
   word 0x56cf7eec009009615ab9135e8ad8509a36f508c9900bbc4
     0xf8eadf3d2212134120f2af00b53141042659db32715cf4ea),
   (word 0x453a7a9826ea3e77b86a4db438aa1f072f23dd8e03d4d88
     0x9a2d01c86e848ac96b25e1d1f24e766954f08959fbd90d90,
   word 0xc262ed1a64c067704f7d419bb59b7fc767f07047b0e64f2
     0xe50d8dcc454d377553ebf887d632b74d07fa3475bbd719a5))

private def row34 : Row :=
  ((word 0xd6ce2158238b9d17c75da94d150e9fbea3b99a70111941f
     0xc15a0c07e2adcedc66fc544a920df7af40e150d78c30c535,
   word 0xa8cad73d87100bf31669658eb8082ef5ef806939018e10e
     0x4a46e3b0cbb6aacc41c952efcaa2ff7ce8c0efd478910dc3),
   (word 0x1816038aa6f6c130982c38dfc85d3f0867eb465f0847002d
     0x333c8e9c522afdd62ed6c8b3c62e7f383ebbd6e528d454b2,
   word 0x10f7c9c407d02e8766482495e4680401ac4c1471c0d8759a
     0xca8a2b0def0164a3823dfbebb3fc385e8d5f32e55ad1d688),
   (word 0x161dcc1b4763e70101a309907d5391f3249c9a6339e6c13
     0x544353cae08a93cf8b9bac0af7f3ac5f060226ebc1b73d77,
   word 0x53cf69114098281da8a2a924e5c77bfcb47ea96a34ae85e
     0x8675f1f71a6589a153a056528de943a2d4d533129dcdb1b6))

private def row35 : Row :=
  ((word 0xab299a3e7f97f3cddc142bbb4641921c653e4df31113f7e
     0x2cbf999d782764582846b8d554fd22630d29581702e917ce,
   word 0xc244788d6070822dc16ff0ba8c0f9afe6f04ce09e061b93
     0x3d1c1c0d94d0f1e671bb3225f07a4d374c4b287caf02557a),
   (word 0x101af16d39d3825a94bbc09319c9c36ab20fbf8c76b2ce53
     0x1feee6b7593c94d6630905caa1a894890ed305b5741667d5,
   word 0x62e52d177cbc5d893e9f6553dacf934b4f374aec9c9b5b9
     0x699aa38df10c3af60e331b9b4e0f427c57ef35875c120f8e),
   (word 0x187f77dc49ce90f2402689762786275dc68bbce04325188b
     0x89e70ff2115f9c3dd7e9e6402a7ff713ac3540e1673d8e23,
   word 0x16fe525eba9be3da2dace037979e5a6b8bf6080c70ba34ae
     0x2db04c7b5726c433ce07ebd2ded94ca0e7d917d8dc0246af))

private def row36 : Row :=
  ((word 0xd6ab7dd874a07108f1bb40bcf540a59cba99d2840a8a594
     0x26f6aaa3b5877a6f45619b0bb6307be06d7c63fa52b62914,
   word 0xbf37e30a7a64c8a0b239c7bd8f442e6aeac4e3b9e179524
     0xb25cdc2fdf507349929421add54a5b8952c6f638dc738a86),
   (word 0x78cd32128847139e2738cecde3b862edd6cdf0bee202366
     0x1ea20f8504aedf85e571dba6800966654c543e70bb761f3,
   word 0x14f60a65533c7ed3ea8f3e57b73ff395578adf8754b7df32
     0x507be5591aa646380690a5601f5ce1a57cca54c483940501),
   (word 0x2edba1c6ae4b52aa6069b6e6ba714eecebf75be563b4108
     0xfae44341f08017ae7e6eacd6b7d81aed0c8f9be184c48b73,
   word 0x11ea62d8883a738ad728ea28197457a979895f30480a06fc
     0xd875f833db1eb2eb6e7e4018e6dd5d360d34626a78ddb126))

private def row37 : Row :=
  ((word 0xada44640fdbb4e78e00fc049dcc8bd587b9535647d8db60
     0xccbdb25f21b6868d63e148707cf8237b66723fc419b7cd31,
   word 0x87a8635905c038604447ccc68b0ca95a51bf9fd37dfb3d5
     0xf7e5a87a8c65bbaea8323e4a32e71d04b08fdc262c4c6456),
   (word 0x75f6deb43f5ddda1feaa5d7642adf2fe9553e9aff5f411d
     0x54cd66d4bd7119017b9696dbf890695f813347008e3eca21,
   word 0x19ad268820a46f4428b7b04eb6c9f82cbfafecabc3e6b17f
     0x5a693064e0bc913fd15355714db6e6fdf3de2ccfadef1d48),
   (word 0xa2332c7c02a7de32c287db98487dac480b88bcd278dca19
     0x2d9a7fe4b65bbf64e7747e2134ae80f4a946d07525d91323,
   word 0xbc7bc8b4cc441b6f4e1b62fdd751a4b60a74dc0b7819320
     0xd2b9b019a8a4501c691c3d924610e4b52bb820388d6c51d4))

private def row38 : Row :=
  ((word 0x101e00eb4bf6f84d1e946e2439e732f7d753bfd5b059ce46
     0x88358b000586fda0bd91ef9601c110fd756325ce154a31bb,
   word 0x515de23be115c0d0d4da02e34c4000690d486f7fec5e10a
     0x93be2ea4771a9c49567267644b59808b98600622a1db390c),
   (word 0x800cc1f2abcab1a029881b96dc0ea15b91bd919e4d84d66
     0xe7ac8bf382b9a44dc6bce65a151b6784a12394b7cc4b9865,
   word 0x5d94fcea9a512a35ddc3299b0622c1aa003b2f535a9a565
     0x606cfcfe3bfd6e3d4332a8bcc667cf4c303a622cd5570771),
   (word 0x4f0db5e35db804c114f6e8ea5c6030dbb30a95ddcbc8e61
     0x90abb5ddb99d9cdd8c4d2126a048440b634c3c7da99af913,
   word 0xdc82de00a0b159b5bf4e8267c73b28bd2f2a05dc4980d21
     0xfa64cd6d2f3389772fe66480d0619a5696b7a84d83bce7c6))

private def row39 : Row :=
  ((word 0x13955ce4995a74911fdc4868925e61132d01bc3782eea859
     0x63462c279d2c8481b7c5f51bc00be7b569de070caada11ca,
   word 0x143c26a69cb310d1682d38a457156f516b35b9e297124872
     0x22c1ff0228a44ad73a4821f0608b54af24dccd87c2a24bff),
   (word 0x124b8c051c5a0d17cef865591e5eb816f7cbea419c9e255d
     0xc0c4bc35e9a9b110ad83dc1c4ab77bf492ce6b16a1d86871,
   word 0x446f3d706286734353929b9f75fd3351ce563416e69ed12
     0x9b833a6ac93b3f7ad3ce0841779b1bc90bd3d1848950dd47),
   (word 0x9b17657f60167d5c868a4588453124c2000fd5911ac44b
     0x2950702151386a518c4e5ed67b18ce8f39ee840fb72152c6,
   word 0x3e7be7240a3532ca83436898404df0e8821f577a5b6fde8
     0xece3fce137343af4a320aa1fef62aa2484fbe5697bed614f))

private def row40 : Row :=
  ((word 0x139aa8e2722af0d6f4c9449035d7f9152581ac2d765bc77d
     0xe22b7ddb65492e807efb67a8d1a5aae013d62250aa00e479,
   word 0xfa114f92a6b158abd19cda29de9aae35d6211eb42000b6a
     0xd38e196175f8c29cbcc346f7c467d8d533d74f6ce9131bd),
   (word 0xe94bcb8dc796b22a1858c5a9547dcf5ae7a98375325e7ad
     0x1609e76c7828dc5b0388df5bc88577e218e2dec225a78c5a,
   word 0xf56ad468ce10ac21e1330b01fbc71df1550633ef291390e
     0x55acf2ead692a4fd19b9f2615f2ffb7e49e970413ce2b1bd),
   (word 0x1ea7983d96d949133148debe9805dea334b43d36bebb3c2
     0xefb8cb3b079b97c5d6f1a21cddbedf24cbfebf8dce6ba09,
   word 0xb88ef67d3bbb825ff9cd9551c603f2b205ea763955c9329
     0x2f0b6123537676e4a0bb8f1687eb3f0af38b11587a14cce7))

private def row41 : Row :=
  ((word 0xa7710e12631956e63aee3c25675bcc6f7267f0f454991be
     0xdec7e5444f45207b16cadc5eaa84e02e66234f1bb8373b9d,
   word 0x172e1d2497a4acb3e806ec0ecc17d1678485d3363cdddc91
     0x4a5b355caac8e6b73bd818a50e79479dbc4571a46c39918),
   (word 0x3db298e291451e0d6a30696dbab1275fb6a38e3ea0ccca5
     0x9e098ca89ec69e1a2268cc0ea07452645f2f2ccc477d2340,
   word 0x5df2b8606786e15279b8e05fafc12416898360a377eebd6
     0xfb6271fbdff30d72c523205984ee520582666c835c136723),
   (word 0x14b217bf28090912a71f411b63c64c160efaf311d7a2b09b
     0x3be69ae5b5c7d0bc13874bec9bf27ef62aa6ff7c4e499b89,
   word 0x1ccab75fb1e5cf0dff2336e264fd6c3b34c2fb1072afea9
     0x738a6cec9b78b2c8ad90620b0193e67d099b641cfb2cdb9))

private def row42 : Row :=
  ((word 0xc7f9877ce8870eb77f430060c463b979ae674342b30a24c
     0xd70d989236cae34193537a378c11bc30cb5a11621dbed790,
   word 0x17a3a50624f1ffeef37985298fe7bbbd08fbd52403564cc
     0xe22451b33bda7c402e4cd359fdaf7ee8f379e56d2daf8211),
   (word 0xd85a82038a72622df53f018e6726da7cb686b4c62eadd61
     0xb5c263b7fa6ef5847297362f3078a45ebf6c6203ed0b700d,
   word 0x4adf81d8fe6259d28303e76d3afd9f1a9164c03ade140ee
     0xb5d9425d06007fde873c0b4d6916e92ceb852c91a184313b),
   (word 0xcf7f4d760fa7b29e408178182dd82aacecf046ad9bf8c
     0x59704dd1f57cd6abe1837a38ce95c976736e44cbf0ccf1d7,
   word 0xfa02e27824497ce6000fb90f154e837fdbf03f8ac54e422
     0x9cc639eff75a7d28c2de5f5152d04ed204094581121dea90))

private def row43 : Row :=
  ((word 0x518eba98fd8abdcc6e2b3c9985994efc95ebded974afdfe
     0x6a294c84fb7c8732e663f54510ebc1619bf87c6cdc44727b,
   word 0xdf317f2e791e560d70d72872e3962ec4fc65a14fd25f0ff
     0x6fc82b6eb9a1948428a1c7b21cd6979a7c4f189a20b6a1b3),
   (word 0x1455ee803dcaf10e08d17a2c3a5629367a331e54f2a629eb
     0xaed278f5b8225f5561939c212335811e5ab7fa083aea2297,
   word 0xc4308d1fc7cd726e7b58377e17511a88bea47dcca0b5166
     0xb493d5e45f430292327d10467fa3a471ba79f18641a2d9bc),
   (word 0xfd750b68c2dbc1909423d21d88699a6bede5c0c3149b891
     0x58370a9dd157d372c835be2b368ddbb25240721d2e9525af,
   word 0x71dda1e03ee5935ca6cedb0b7c1e0ae524795ba2be2dc0b
     0xd2c274dbf9991d4465d98e0ee7b34cb4887efb543301b9e4))

private def row44 : Row :=
  ((word 0x1fb76e9d339aae14cca9604ac746313fb47263c62385dae
     0x36e45b36c35e1bc2643d0df0ae62b208a1c4e5ee0fb4361b,
   word 0x9a384af53ab9a966125a1c019bcb6a0a5fde2f8dfcb0123
     0x8304525f9313938921aede5327a6bb4bbc7688899250e9cb),
   (word 0x192181063b8826f9ac4de8334941dcde34edc8e96523ce24
     0x20927d4e484f78dbfefad1f6a3a94dd13a07a8f2c6dffdbe,
   word 0x170fa7c5fe15fc72aba6d967bb1fea6ee15f5dc72ab98375
     0xdfa3c22892e21656840ce6113e7bf5780da17ddb1df980f),
   (word 0x10e34bb3da29e94f8bf2f2d095866fedb9f02eb64b7c68ee
     0x509601759bd16eab654f52d3291bba0d3fb995debea71ec1,
   word 0xf7cb2116965e533f43ba1045f8dc39eb17688969b7605c9
     0x352fadab14d11ff02a6132ad74465def61a0dde8a29d8e18))

private def row45 : Row :=
  ((word 0x1489da1e577efb190e1a6dc0d01d6c5464854da2a6270813
     0xef4f224c5f8bf27885105fc0630549678accd106b4f35bc2,
   word 0x154c49c78a8f4fb98542c23641e68c34f0dc456824621c86
     0x6f4546f82e60238513529fead82dc95b44874f4121525d14),
   (word 0xcb7e93263fbcfc8d1e7811741e339854c68535b2369e527
     0x11bb83b12350b3d3d9f57ecadd26db089abdce272d74ee23,
   word 0x6d561adf3cc8fe60f2b62601407576e050a5b08ea908453
     0x4b60153e0bb9447466691d3a0abe2a52dc9f149b9607cf22),
   (word 0x1318354efa292ea7c76acd45113e00e0ca2b7b52f8e1c9f3
     0x22b915f4be727ee56dba75b84bd90bcd762fcb06036a5cf7,
   word 0x14ee003e7b2350b5e1f869513a564b02ef9c2ef0ea3fb78
     0xe0d8562ab186b7f1d19d2852afe33ec4f8fd553e088aa936))

private def row46 : Row :=
  ((word 0x220016752c264375cbe2eb327da84b00abe706ac013ee1f
     0xa1ef79e358cbc729d1e9aa5d2a0e8f62b0ddc371e564161f,
   word 0x39e904de1d1608875c3974da90ae8d985f5b854dd39da5
     0xa2c07e26b432b25e9bb8752844147b824a475dcc37ea6a0b),
   (word 0xbb783512a64c8fb4bdddfa5c5226afea113148b52f65e48
     0xcbbbccc97a76001f320ae4a57beb5ed51344e73757ef11e9,
   word 0x1555f1897e7843e250f279dbdf12420993bc0fb33a0eb1d3
     0x99b11a5b412453365b80d9ddad32b6dfbf8d149476f005e4),
   (word 0x662bc494fa2f35e1e5fc312d108856f8b754a3f7be2c6f6
     0x4241e802f88529c351639ff02fd24a0f730f17e078855c0d,
   word 0x12ce9e6599c1d836d03c15d712e14bb4042adeaf0761956c
     0xf014f46a0e5cae937afd1ab3bbeca59936f515f7bb73104b))

private def row47 : Row :=
  ((word 0x77380ae49eec59c098a8e55a0a021e226eff3b6de25d221
     0xf84bf3ee4e907583af9685a42dba4d83794aff2f9d5cae54,
   word 0x5a4b50f08f7e798d56325c55edfc65cc93e17ee85701050
     0x44a476f7592f18653b228a3170ffe10b0de0317699926b47),
   (word 0xa8f01200efc7a109365e55d639225c42f6c66ad580e0d64
     0x85952e62f3037e1fc54f12101513bf0ad4ed5d035ca6fdba,
   word 0x3ec7fa800cc4977be5ead77cc2d48e7facfef8ebd9b5e77
     0xe07a457b653319dd166ffb261f54fa9d8149a77bef2045e9),
   (word 0x5bd306a10e2bceee1fec6ce2bc003bbb2ed835efe834465
     0x5a492d20d6292a4b2732f78624c531427215a3f4a1358c14,
   word 0xf16c9affd872d19d2930bcc6ee52bdf6c67cfdd764de5ac
     0x6379018868e6cedb22616ee6d581635bd59cdb76d2497b30))

private def row48 : Row :=
  ((word 0x9cd02de744b0c285cfa6929dafda8d2840a8ed0e1a69f64
     0xb7d0f1798f4faacaa15c56912ba19d8ca4d57e1f65fe4743,
   word 0x107e0112967fc2e18210d6e9e6f60b48a9444565ccc12acb
     0x234e6272518eca1ebea7106268ec05f298474efa0772f729),
   (word 0x32a468109444c8ad123db9d61e50ac95b34c91f8d0468e5
     0xb61ae77771c9e0938d48a990eec4642d48f5436ab238f00f,
   word 0x46ebb9ec60ac89814b8315329029eb9cb472b51e4e8f7fe
     0xd7a0febb18f40c05a8d89ad1ef2b4a079dffbe8e4abdcff),
   (word 0x248130b2ef50ba430428117682e1aa53cbb41f92d4ad6e3
     0x6510a59f3f0fe3a4bfa54c78306fa3d68fdea6aedb64b34a,
   word 0x153184360628e337e7a49c7266cd6808cb3b594fb080e74f
     0xfed5bfa6ade6453f315f3763d44bbbf37d98625e4bcd262c))

private def row49 : Row :=
  ((word 0xcae207423d9592709101db1f451511b48b8121f9d386bf2
     0x387573e7dcb1a8efd21526f2ada8c3957e2f48b55c15d729,
   word 0xd15a2bc5d8a2c77f06e8f6cc5922649b72de86955c81d17
     0xc3e10c2faa92e14c92c80546ff66584307514f38475d492f),
   (word 0x877b0f94cbce408477d923d94c953578ddcecb38d1e6a88
     0x9acbc2038dddf5f080e3bd8bcd3f45863cb528d222b17465,
   word 0x165c6996b4f81b1aad712e9dbb6775c42a2bdb614da52085
     0x2af8b7c979405e531022367a120ae711dc474615ffd88db6),
   (word 0x1750f9aa13acfe3fcd2044b7288ccc5a0cd9f5443a9bf435
     0xbac6cacb9f3fba355aaaa5100904bbba39b9e5e3a84de766,
   word 0xe997334721344a02b1e7500652452604c5b357b81ed95
     0xfe18e7c86c909165b5e02c2c0e955270c3dfb9c609378cd))

private def row50 : Row :=
  (t50,
   u50,
   (word 0x9ba497cc39dd2028050f39ada18b9ce6914d51004db4a6b
     0xf85e980868a6ae5c0e9fb96d371d7f6b733ce68c0b71f55,
   word 0x100a2d60d2f203119c4cbb2d805f405cf66c6b8d214a81e7
     0x8cb11e80bc44a12b73c800e36c5f4a944552768d62d1fcb8))

private def row51 : Row :=
  ((word 0xa295fe5200a0aeb4762c59ab75e6bb0d3e33f604cdbea45
     0x9e38555c7ab171e6023493e02080926344e62cf48c6ea32c,
   word 0x366b432ae62faf9f9960e811a244bf8f5a64e104488e788
     0xef64320defc08423d963a9171427abdff9b4155827fff0ca),
   (word 0x12e8e375783fe891c07add9de47d66999adab7c690f11bbb
     0xb639cb3a50f359c378ed4449e675c523eb561a9b076b823e,
   word 0xaf2645ce4fd904267dcf1d00132d5ae571b38b688c98767
     0x5e35f3405e9cd7c60a15090518b1021b0b7ab550cc6d0b7),
   (word 0x18d1d172e083681fe3521306015f11be9e819c188d38e372
     0x2f066266fb28d3deafce4598fbb57517fce3d408480a0fd1,
   word 0x9b98d5e6841182e1a0bb57834d10cf4d99921bf07dca5b2
     0xf92f84caf69eb140902fb9dac89763883f49c3a234198c62))

private def row52 : Row :=
  ((word 0x1867723f12ca4305256dc4688d5abb6c6615bf3e132d9685
     0x30ad138007b3ef6295a7a0a8b4ff0bd09591afdcbef11cf5,
   word 0xa6535293a245047de48f380cd75e38006ac5196992c7b88
     0xfdfd5cf835e915960fb38c602019a2347217e2de2da0cc6f),
   (word 0xf5de0f9c05bfc5ed49f33fea214f1a4cd695e7854c088d
     0xf2e3dbc4aca23cf049064636dca9f54bdf56a18f0c96093b,
   word 0x7d45cb11f4a718a59df6dcb799b510945a3f1599fb5fa04
     0x7c873cc9ea61bbc45481b9831e69c98fbe8bc450da9d0a43),
   (word 0x1270d78d519c9f377a67684c1d0f984ab5b8639f6e9bc2cd
     0x51e9ff39e5dbb66fc6bfddc7696269022a3ef2870db58766,
   word 0x8a0bc1779663207fee4ceb889f3b9bfdcb201b55dcd436d
     0x5e98f15f611dc715d1acd61bd5ec6c2b1244242b5be602c7))

private def row53 : Row :=
  ((word 0x51c5e8e0b0841075431c132b6bf95c80c626a8343c282c5
     0x9ed1df5cf75322eba70d3d4c84234c9dd37a6c9b1086320d,
   word 0x27d694f4f1d0a6d4bbc5b6396a83f9bd9b48a1d88122749
     0xdb55ee53f3f717b778c0751ec28c1163621d97cddcf7719a),
   (word 0x19e5559a8ecdaae7659cf56fd294469a6d39a3f560aa6aac
     0x3f634e8fd39ea7256b950e8522f4e9c38a19c2abd565788c,
   word 0x860232b02628e550f2d071255bbc442e6b21156b5d2c8a7
     0x60185307e56b85583e12d891ebe69e4117128a1cacdf52c6),
   (word 0xe4863de1e4ee1e4a0c9f7219ba3f5a08a735629dce881ea
     0x110d2655a2c528bd4d6762f33de5d2b89d15c34ecda70fcf,
   word 0x7ae5e53bd108f7c8b7cc1a99f02f0390b8eb54937fb57d8
     0x1072bf5565072a48907a94532bbf38689d64ffbeafa1ff30))

private def row54 : Row :=
  ((word 0x7548bfb028ebaca6203eb7f6be365521b869521bc7e76e6
     0x3c5f28c89738398fa79e862b8cc5c3d0a9f9513729a43372,
   word 0xf22c683f840c75fe4ef790d9292b956c996d5117bd2a5d9
     0xb2dc8aa2a59f1911c846eba0100214329eccd44056e490c4),
   (word 0x978433a396dfc39cd83c88004fa15fa4d64c904fc79eed7
     0xd1a065ffc5287693be53d2268fe20227158010be1b51803e,
   word 0x7f5ab9e7fec94075a693990550f2b7a45509d61405cfcad
     0xd635baf4bb099170b02fb715d5d72487c22ea5d3d1d6bbef),
   (word 0x8897f2f9dd9c26491cd1789de888f095adb089e92a3c88e
     0xf07edce20866e9467475ed11b37ffa9fe91272f2ee8ba68f,
   word 0x4886699a61935522b5a36be028e29c96acb8c60577ed262
     0xf212658f299738f495999eef32f672e6b36c81693ef1724))

private def row55 : Row :=
  ((word 0x1944fb85fbb6fb9de7aecb5e400dd0b5f24811bdafc60c9a
     0xdad6ba84be124247dfbcc122043a66168a8ddf884458a261,
   word 0x9b1257980c3e11344712597f112a3a6cd2015434a7071b8
     0x54c59359a35fb107db71983a69738a941a58976e29530602),
   (word 0x179ee7dbce5b97c306498ca18ac47fd41543d51b68ea4db0
     0x2284e3e97675aa9965a95746b0444b637dac655554a30b9f,
   word 0xe9a14bd91292d1b5774a60a5ab0b47c62d2e76601bbb766
     0xdfdbf9d06502b86df0de99d9bd79db6c9a994a6b370d1f32),
   (word 0x40fa30bab8c2e8bb02f0f053290c5e5ef0e24b14c61e1ed
     0xb63b2bd9cb468f7a8950bfa995418db1496826de1f89c258,
   word 0x169ec1075a69a32fd8658cb348bcb9b1c618ad6fb2176a88
     0x69d7f06be1d8c2cffc97e7c0c9a11e5f20f3111df5e0ca3))

private def row56 : Row :=
  ((word 0x1442eab72782b21cd5f2f3fc208868a5d1c49c4851b7e46d
     0xaaa56555582b12d1332a4e9597dbee8b9d51e3f29221a1e5,
   word 0xedb16bcd7618c7d021ac23fbc64b8234e7c22ea64259106
     0x7bb4b3f1c2d582cd2c24eea447192ab70d1ce1221d21d291),
   (word 0x1dbac955c07eddedc572c2c01b44a0de7eacbf26fe6350
     0x82effd9e92cbf95bc2efd09f960589f63c812f4bbeb59e5b,
   word 0x97ca70ae8de9b3d78a9d11cb01270c716731808ce751ecb
     0x1ba6b9e75b5d131aac83b25893b30c70d144826cdf173b3e),
   (word 0x13eeb7ca3c14b508c47815f7376f9b70a8f8106905d3ae87
     0xb774870be250231e6c3932854dc1d3397a2780da9fc46be3,
   word 0x17c6a267f3eb0da947380be4ca251d640c55b07721fb71ad
     0x9ebab5c660bad5a0d2619d52f7188e1662192bfd818b2615))

private def row57 : Row :=
  ((word 0x72e6da8186bb07b60e3a4788737f2eb27f76e512fb183c7
     0xcc551faabdbf25c1f224bd1a287fa5823bc7ddad22509784,
   word 0x16df3f339a9a752cd446b28ed5d97857e3a5530cf69e0bd4
     0xd01d583eec347157b90e68375fd61a2748ef98f9224ebd9),
   (word 0x189c1c7e3e2af028d80663c0b303026853d75c73ba578838
     0x274f4511259e411991182c08acf75d6062c07d40ccf66727,
   word 0x125d25a8005bf75f0a31e1fcb3de9473730180eed01ddff0
     0x44d6c08d05e006f4c4b1ab6fa9b1326ec65db6fcbe2b582b),
   (word 0x8df7029b894a6f1d49fd23696732fe27269c706f3d60cb
     0x5e51397f32752877344441b5c72e87a10bc75f0191e32647,
   word 0xd21616cb76f328d3e8ada281ee56ec90d08249b557de957
     0x7eb306a4425b9f6269c58ab36d28135966fc47fcf2f74145))

private def row58 : Row :=
  ((word 0xb30f124a04c77ea6984a22d13ac33d98018ebe753de53be
     0x138747ebeeb44c11064cc5050706d0bcf1e59e02f335f3d4,
   word 0x17349a9f6ae3e357e9c1dd56fc979a1181585b3e051f628e
     0x2f710bcb36971982829f936ff899e629918b1eeca45c7acb),
   (word 0x17e17a89c5b59887d44bff4342e2767adbb56d265487db79
     0xa5801fd95205e02a192f10ab603ca20945921fc884b1f726,
   word 0x27328160e81b0d0fe260bc57f256855f0976994868ba3b7
     0x383d15225a7628b5a3e74c8415666df4ed0c6d65dafe7d78),
   (word 0x134259a2cef39d420f1f791fd7b1d6dcf0573e6ce6d3647a
     0xf127e39f269e4df5074e25506f807dddcdb84d92746b974,
   word 0x20cdcb4bf5a11082f85fa301f140ee7b28a574acb1e3110
     0x8c168501a1dfa11c613dd0398c12826dfd90bb68023e0494))

private def row59 : Row :=
  ((word 0x1640c3a7db0b340ddf7c7395a1e13787818d2186ef5ef96a
     0xc240c080cadf54f3f55240053519fb229032abe39ffe9291,
   word 0x122de282fa94457345a143199644b453ab6b2c9654daab0c
     0xa7d4e4bdab7aae76f03881cc8e3b2b95b028f1b9b7f16b6d),
   (word 0xfb821469ff32f7dca710f5da998d8894d271cd45ff657ce
     0xa3ba2190f05cc6cb5637a1cde1bfcfdf55b25e394b591824,
   word 0x6a76794cdb1db54f353f415aa6d057fc46a78aa62fd09ed
     0xdb5f15c011e13d6019cd5ce79cf15f9df79efc4fdd351799),
   (word 0x14caeda588e8a8e9f544ac95d97cbf11f54dfa74f5d199fa
     0xfdd7c383b78f17f061b3f5b9ec623de17ff270627b75c2d0,
   word 0x19b9c26adae5d3f7a6961f13c3fffcf40a149ecfe01949d8
     0xc4f9ecb5576e844529989c3da7f8372336ab9ea5b98884d3))

private def row60 : Row :=
  ((word 0x6fd85badb8e4818df595b10d9e3a7e62c26d24b68c75d3a
     0x3d8f393364c9305be0969f7d749c3af9df429f52807032d9,
   word 0xae14e929cabd3ed531e2af49cf47c28e1214b8c0de9d17a
     0x3cdea53562df2e9d4a4b9887bdf3645409a8c96316bab17c),
   (word 0x18c9ec79ff674a5f4bda71f1e6f25c99a1bd144ee706ef33
     0x1388f42f7f8bea8f60365cacac9ec4d921994aa38ca6667c,
   word 0x113415e5af3e73460d6d7c6778bdbc6886d1648c20bd783d
     0xb8605a93bee6372d94ded45b5f241a4b43942f90cb920df),
   (word 0x154e3c5f9d62e307ec2bfc6af2043f77cb8f12c9c1e26429
     0x9e0f9b404c68db7031a955d2e329f89295a0917af3889cd1,
   word 0xc8564ab92cb15b146b1f860e618b735e687e64fa91a7438
     0xca12abe0565801185b9483bfc9807637ffb83406279a40d8))

private def row61 : Row :=
  ((word 0xa6328545c0116a0b7070eec483fb3807972de95960449ca
     0x139ee05b1113a720388499fae8c5fd2073b3cf6ea2da7a24,
   word 0x7a2bbfd429a7f2311678ef5da434cb2fa2bd819f799e49d
     0x34350b1e90e657e6757e65975d4cba1da24256cddeb61fba),
   (word 0x101b332914347d2270dcb2d1356e19fec3c4be3f7c4da7af
     0xa8431f7ad3f30e858db7c4272c55ed2e05553ae200675657,
   word 0x567db5b100c90237ab1ede8e35c98ead26f59aa0c65ac77
     0x3bc1e35297a731a736abda7ed4e6611f1b99530f2cfae57a),
   (word 0x157a90344e918f16400fdde451c3126f73c671de36260818
     0x97e62bd1645eb5dfbe1e6acf7e04e2788d2ff3f7cb67ac1e,
   word 0xf7c203aa70e2e74fe0720d02b96814d8c29235f68dc7b89
     0x35422a77803e4d83571bf19759debdcc8ecec94c05739478))

private def row62 : Row :=
  ((word 0x8065c3442270905de6c5b3a3d98cbfc2422de4698ea6fbb
     0x2a45a3378989f593245d2dcb9b7f73f08ae8d3d03d2aaf86,
   word 0x16b70a32ff31f99144ed771cc153d0619c76ad994016906e
     0xcf56444527d72ea639965f9ee64f3ddb995e73801c6d311a),
   (word 0x5e7089577f0f4606a468e22f6c634730ff4ce05d13cd5c8
     0xb31d723862c4e6dc333d5641cf5446e27e8686f025151cfd,
   word 0x68375f3778ebd23744b5635dee4d2a4d66b75a533f7d31e
     0x339a374a6ada3f813c5805106e24c038a5bc75b4fc5bae09),
   (word 0x7f6c97bdc8b20ce9268168cbda55d3e6637252249e1c063
     0x61b76469e98ed632a898f91b9020f3d016a9816775f67976,
   word 0x1248558647dca22d3031c925fbbf52ebbd9d993b8f78ec5
     0xdb17db53ef2f9eb232396d81c83ef94a5d13a4c9280f5d2b))

private def row63 : Row :=
  ((word 0x5aeb35016607a561f57a93ee23a466ba12efa583af2917f
     0x6e06d158375a9388e4b1c85d9ed52da8abd1975a128989b,
   word 0x43d9602a0129269518fbc58da52f90c24501afe35f44869
     0xede2ba1f2b101dac06aafead5e63b947f1fe7d34138a033),
   (word 0x14c25b93017ecdca6fbc779200ace70434a0c2df560b5e9a
     0x4fccb2b992b560ca48070aa8b82f6a85e24d416f36296f5b,
   word 0x317da0405942e2fc0743f93578519c954ea1724f4079618
     0xbc2878a866ba318d0dccb6d65b901fba3060ad88f906aaea),
   (word 0x11bdf1c5c275ab28dec2fbb48544336ccef469b0fb206f07
     0x76ea95e95608e3aa72355e51ec2b776c522c35a1bd88d87e,
   word 0x4a120cc6afc03b25369fffd285f831e2c3b0d242632f062
     0x281d204c6f462a9a9c9e1adfa95bb9fedfc7849dfa8b525b))

private def row64 : Row :=
  ((word 0x778a0f5de1eb570f3061e36e3531dead6c8478ebadc32d9
     0xa90ab3ef305e0cbf78eddce6895dc9ce6d9998e520b04b8b,
   word 0xf77b7df9f6ca1c1eabbddab31bbb271c042f9aff22cc9d9
     0xaa6715b9d04ae955f9e0b3ade7d5be83664b6dd82633257a),
   (word 0x15359454f922dab498b16a7147cc9879993cab994b7ef8b9
     0xe4df0ff1ca0fba28be45c2d819222d2a7cac7d1c0ee6df88,
   word 0x9a67454f6e854444084b0163906f8f4d7983c8410aed704
     0x1214904cccc15c4f44bd57cc4ff71cd5dd54d8ac048c4221),
   (word 0x1701eb58e7c3bb26e95d8c860ccd7a833a107e826e334f1
     0x82fd4d36a04da9d5be810a554d4372b4f0627c3a1e1c3b98,
   word 0x10a6d4b9021aeecde33fbc5e7557552f7e021da74564b341
     0x7fbe25472fc82cb6be4d010d1b228064e318dd282358a2ea))

private def row65 : Row :=
  ((word 0x3777172e407e989fc96c597b30d08f00279692cc21b320c
     0x739b005b31d7362f65dc9703c4308b413eb66b6209c5a520,
   word 0x96f837ce52df080bd56b78bb25c5c2b18e3739b0c140726
     0x81ce36b48d5d5567a8898bbbd49c0df0ff92be0e60addbe),
   (word 0xa01b1142f9f048d7ee265e2b4452b31a5ffce158bd332f5
     0x851c6e09936e5da349cdd448dd5daf480a90b8d7e113fda0,
   word 0x101225a468d41628c57acd80b82a4105485603de17e118e2
     0xbad8fff292f2a2819336068a65f61430be5255a6dd2e0cca),
   (word 0x1338a5ea52996bf3810765d43cb07343d8a777bd2e66f5ff
     0xfd0367bbacb17f9e79529cf828e9d1225298450d3bfb8d92,
   word 0x199a0d805c06c0ed99b8b120e842274843dfc1628871f50
     0xd7796cbca26527f2ab323d93ce20481d4c4f476a212901f4))

private def row66 : Row :=
  ((word 0xed0af43d144dac091bad01d56f52a3aa4b6403edcf9037c
     0x157295fd78594afd709472141ae720548864def75879f139,
   word 0x198a2940848e1bd6af189a60fa7f9dab4b83c6a6d4cee3a1
     0x3a43af958fd593dd5ad4fe8a1676d58531c735f21e6c5882),
   (word 0x146c18b1e78291d64e42a4dd03abd6cb7c4f4d79a507dae3
     0x7c783ca7db115b8c6a956d703fbcfbeab76245a48718a3c7,
   word 0x853be7248a8da00941034915db87b3b5178b1ec7d966ceb
     0x5d2e796dbec10da89bb8143d2ed0c80aae40e0c557891de5),
   (word 0x27985fb8c85426541fc78489932955c50171bbd01ff2a69
     0x756644fb86a63db5efcb1facaac6933129ab3e0ca16c54,
   word 0x131789fa67234e4d7337140582017815daf4af393c0f421
     0x1c51160c9b28ad03d6f3c0c6a9b626b7b79fc40f45fda512))

private def row67 : Row :=
  ((word 0xbe9ffef009aae871494e849d1676d59d5ae3e5c99c3eea6
     0xf611bf0c1fb6ec0d9e106f114262df721aab4c864d7052,
   word 0x1bd43fa3d66d64eece6418b3457a8c1b088b19b3d0b0624
     0x69b685f64af9f79c9e3c709dc50412bad10a53d7dec6980d),
   (word 0xa94b2d1e2a2cf0ea63a1ffc8af894a012e16b9108b6fe06
     0xe0fcaabdb26c4ded35587d3cb88cb71a67eecacb90263376,
   word 0x669b5c490431d7c410f3bb7e0ed3ef43aec11515d4e3be5
     0x98992d701a88213aab0f27d8d237e9c8bae931e47649a71b),
   (word 0x19d4e0de02f757bc7968d4d014e5551bb8309755721ef3cd
     0x81aa0cbea2c011f854c10217ce09c44ea1624d5847e169ec,
   word 0xe19c076f69a4ce71572d11770d094aca70ac4518503262f
     0x5d998a005b6df8d17e846ce19339a46fd6526ebd7c1a738))

private def row68 : Row :=
  ((word 0x4000e92a2d39ac1135693a73071040b40a86964921bbdec
     0x5afc7d6bdec71020df7894cb1448eade0f367663d73d6d54,
   word 0x69d821359f62997d71987b536ab369e9636876b3b52fa09
     0x84921b288c79c08f57c0523336863f4c0458bcb94ffffa76),
   (word 0x5cb920966208972d2f2cac35d64aeb5ed07fa3b2d24f66c
     0xcef0fbd6e46c413c28183960b5104950f61889b4c4479ea9,
   word 0xc51baf85011c0c3f28969510d65c02f80d57ebd8eb7bd22
     0xf4c2c1e4ec1a450be937ae05880db05c48594c42a29c1a6b),
   (word 0x5c5043c5f11895f794e30a61677051ebf730199853e4d32
     0x3ccc9552d51185cf3cd46cd82516441e126a28c2c14b17ef,
   word 0x4505f572196f9daa8b7e2ce6dd1c348b5b9aaca3609dda3
     0xf397608880964a3af7da6ef18b4a5539ea3d7b4ad027dda))

private def row69 : Row :=
  ((word 0x1091a15b3af3dafe3faaba02fd9ea27dd537632fa95a2e2
     0x4415bfc29798bd33022686532c332590da57d1ff3590dec9,
   word 0x17eaf0cdb7f9c685a8fd2d7854502a978a2bbaf1eef90695
     0x7721895e128bbb63df8582c3a2d61f204c4bd07665a6b8ba),
   (word 0x177f795ba4c2da6aa175cb2a8904ab71c2d146b05864d200
     0xf94e92ab0e1e31f95d8605c11465724fd81b23a7fce57521,
   word 0x19cd3714f05eaeffce304d57ebec524cfc595b2882c5636c
     0xbf25a3e05fb391ed37cab262b114d4f1d1b421a35cb2ca2c),
   (word 0x142dbad2a524e0c5c1d6cee990dc63846d57239044163a53
     0x7332854d63f99a379ab551867a2ef02391e453d108b916c1,
   word 0x14260bdd8a4875a09ae0bbc7c69b84cc9cfbcee1d04c8928
     0x3af35b9701449538f7a4e9187d4ae6a1aa0c91f5178d5676))

private def row70 : Row :=
  ((word 0xf4b1a376af88d595aaa4fdf7620772af7c54aca065bcaa7
     0x18540266ee7bdf2649d7602a1debf9993d1ee5fb2946ae5a,
   word 0xc2c0e41528928344b7f87b7c3a7f7128f59e0b4551c84e6
     0x18c422f5954dac487deb6b1c39bdec4a1e41113252cc627e),
   (word 0xba42017d6296a7d297159eb3b516e3d50fe7e466743f821
     0x1836264e5c86a5765c9f920672a3bbef825df6a24c880919,
   word 0x806636b3648fca9739b2d4045553ff9c5d3822e57dbf36
     0xae73ecc09331b44a9a30da6e79443bf02e8ea0b555ad7e76),
   (word 0xdd93771e5f19ba2a309fd4af561dfcdf330559ec46a6d2a
     0x90a477a659512b2de26cadf30cfc7fad7fac1c4b09a64033,
   word 0x1200d7809e53be2842d3eaa31a9f2ea142dff69c85e02a87
     0x7bdd50dde13adc71b9ad26c7773af120ef954f25b4e4dfea))

private def row71 : Row :=
  ((word 0x3f5966b1e89637790f46a1cd480c3c6f8837df7aa28e99e
     0xbcdfddd7a7ba1c2960a695ec3a134a25084c835586878ab5,
   word 0x1058829adc29a97b6af7fd0e0ecf68012568c99a564ecf13
     0xcca2300993028eae72c7384740926e7dc245259ea586a3d6),
   (word 0x18bd6bb61a4ae00ebbc55d07a58ddd0cd9acc80dae8e733e
     0xa4afa7ec10aa83bb7219d9f017eb974d21bc5bb31286c058,
   word 0x1dbce5ba55fa4130288d7901ee7d68faa3f94ffdfef6965
     0x30ab6ec12b50f0a7df3e4cecec1885bedb3175f6ce4960a4),
   (word 0xc9ee4f34420d07870a9f1674600699d6601e6010a9162f3
     0x1580b296363f531f1cb351bd6d8718709ee5cc99473eb089,
   word 0x8dc4df233035118190ab2800bbc190108b9685234b36a64
     0x54fd312e34fadf2726a0b9a0dfe57d474f20cfebf1d025c4))

private theorem block1 : runTest forward dual baseRow baseRow
    ([row2, row3, row4, row5] ++ [row6]) = true := by decide +kernel

private theorem block6 : runTest forward dual baseRow row6
    ([row7, row8, row9, row10] ++ [row11]) = true := by decide +kernel

private theorem block11 : runTest forward dual baseRow row11
    ([row12, row13, row14, row15] ++ [row16]) = true := by decide +kernel

private theorem block16 : runTest forward dual baseRow row16
    ([row17, row18, row19, row20] ++ [row21]) = true := by decide +kernel

private theorem block21 : runTest forward dual baseRow row21
    ([row22, row23, row24, row25] ++ [row26]) = true := by decide +kernel

private theorem block26 : runTest forward dual baseRow row26
    ([row27, row28, row29, row30] ++ [row31]) = true := by decide +kernel

private theorem block31 : runTest forward dual baseRow row31
    ([row32, row33, row34, row35] ++ [row36]) = true := by decide +kernel

private theorem block36 : runTest forward dual baseRow row36
    ([row37, row38, row39, row40] ++ [row41]) = true := by decide +kernel

private theorem block41 : runTest forward dual baseRow row41
    ([row42, row43, row44, row45] ++ [row46]) = true := by decide +kernel

private theorem block46 : runTest forward dual baseRow row46
    ([row47, row48, row49, row50] ++ [row51]) = true := by decide +kernel

private theorem block51 : runTest forward dual baseRow row51
    ([row52, row53, row54, row55] ++ [row56]) = true := by decide +kernel

private theorem block56 : runTest forward dual baseRow row56
    ([row57, row58, row59, row60] ++ [row61]) = true := by decide +kernel

private theorem block61 : runTest forward dual baseRow row61
    ([row62, row63, row64, row65] ++ [row66]) = true := by decide +kernel

private theorem block66 : runTest forward dual baseRow row66
    ([row67, row68, row69, row70] ++ [row71]) = true := by decide +kernel

private theorem segment (i : ℕ) (hi : 0 < i) (hj : i ≤ 71) :
    agrees forward dual tPt uPt i := by
  by_cases h : i = 1
  · subst i; exact matchRow baseTracked (by decide +kernel)
  have c66 := runJoin block66 (r := []) (by rfl)
  have c61 := runJoin block61 c66
  have c56 := runJoin block56 c61
  have c51 := runJoin block51 c56
  have c46 := runJoin block46 c51
  have c41 := runJoin block41 c46
  have c36 := runJoin block36 c41
  have c31 := runJoin block31 c36
  have c26 := runJoin block26 c31
  have c21 := runJoin block21 c26
  have c16 := runJoin block16 c21
  have c11 := runJoin block11 c16
  have c6 := runJoin block6 c11
  have c1 := runJoin block1 c6
  exact trackRun baseTracked baseTracked c1 i (by omega) hj

private theorem fStart : forward.Start tPt uPt := fun i h k => (segment i h k).1

private theorem dStart : dual.Start uPt (11 • tPt) := fun i h k => (segment i h k).2

private def phi := forward.hom tLong uLong fStart

private def psi := dual.hom uLong wLong dStart

private theorem phiT : phi tPt = uPt := by
  change forward.send tPt = _
  simpa only [one_smul] using fStart 1 (by decide) (by decide)

private theorem psiU : psi uPt = 11 • tPt := by
  change dual.send uPt = _
  simpa only [one_smul] using dStart 1 (by decide) (by decide)

private theorem leftEleven (P : Pt ca cb) : psi (phi P) = eleven P :=
  composition forward dual phi psi (fun _ => rfl) (fun _ => rfl) tLong (by rw [phiT, psiU]) P

private theorem rightEleven (Q : Pt 0 4) : phi (psi Q) = eleven Q :=
  composition dual forward psi phi (fun _ => rfl) (fun _ => rfl) uLong
    (by rw [psiU, map_nsmul, phiT]) Q

section
open MapToCurve
open scoped Fp

private def zs (l : List Fp) : List K := l.map Fp.toZMod

private theorem aEq : Fp.toZMod Aprime = ca := by
  rw [Aprime, Fp.baseField_ofNat, Fp.toZMod_ofNat]
  rfl

private theorem bEq : Fp.toZMod Bprime = cb := by
  rw [Bprime, Fp.baseField_ofNat, Fp.toZMod_ofNat]
  rfl

private theorem kOne : zs K1 = fn := by
  simp only [zs, K1, List.map_cons, List.map_nil, k1_0, k1_1, k1_2, k1_3, k1_4, k1_5,
    k1_6, k1_7, k1_8, k1_9, k1_10, k1_11, Fp.baseField_ofNat, Fp.toZMod_ofNat]
  decide +kernel

private theorem kTwo : zs K2 ++ [1] = times fg fg := by
  simp only [zs, K2, List.map_cons, List.map_nil, k2_0, k2_1, k2_2, k2_3, k2_4, k2_5,
    k2_6, k2_7, k2_8, k2_9, Fp.baseField_ofNat, Fp.toZMod_ofNat]
  decide +kernel

private theorem kThree : zs K3 = fm := by
  simp only [zs, K3, List.map_cons, List.map_nil, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5,
    k3_6, k3_7, k3_8, k3_9, k3_10, k3_11, k3_12, k3_13, k3_14, k3_15,
    Fp.baseField_ofNat, Fp.toZMod_ofNat]
  decide +kernel

private theorem kFour : zs K4 ++ [1] = times (times fg fg) fg := by
  simp only [zs, K4, List.map_cons, List.map_nil, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5,
    k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, k4_12, k4_13, k4_14,
    Fp.baseField_ofNat, Fp.toZMod_ofNat]
  decide +kernel

private theorem evaluator (l : List Fp) (x : Fp) :
    Fp.toZMod (evaluate l x) = ev (zs l) (Fp.toZMod x) := by
  induction l with
  | nil => exact Fp.toZMod_zero
  | cons a l ih =>
    simp only [evaluate, zs, List.foldr_cons, List.map_cons, ev_cons, Fp.toZMod_add,
      Fp.toZMod_mul] at ih ⊢
    rw [ih]

private theorem monicEval (x : Fp) (l : List Fp) {n : ℕ} (e : (zs l).length = n) :
    Fp.toZMod (evaluate l x + Fp.powNat x n) = ev (zs l ++ [1]) (Fp.toZMod x) := by
  rw [Fp.toZMod_add, evaluator, Fp.toZMod_powNat, ← pol_ev (zs l ++ [1]), pol_top,
    Polynomial.eval_add, pol_ev, Polynomial.eval_pow, Polynomial.eval_X, e]

private theorem denomX (x : Fp) : Fp.toZMod (evaluate K2 x + Fp.powNat x 10) =
    ev fg (Fp.toZMod x) ^ 2 := by
  rw [monicEval x K2 (n := 10) rfl, kTwo, ev_times, pow_two]

private theorem denomY (x : Fp) : Fp.toZMod (evaluate K4 x + Fp.powNat x 15) =
    ev fg (Fp.toZMod x) ^ 3 := by
  rw [monicEval x K4 (n := 15) rfl, kFour, ev_times, ev_times, pow_succ, pow_two]

private theorem affineRep (x y : Fp) {u v : K} (h : (curve 0 4).Nonsingular u v)
    (hx : Fp.toZMod x = u) (hy : Fp.toZMod y = v) :
    G1.Valid ⟨x, y, Fp.one⟩ ∧ Point.some _ _ h = G1.toPoint ⟨x, y, Fp.one⟩ := by
  have hr : G1.rep ⟨x, y, Fp.one⟩ = ![u, v, 1] := by
    change ![Fp.toZMod x, Fp.toZMod y, Fp.toZMod Fp.one] = _
    rw [hx, hy, Fp.one_def, Fp.toZMod_one]
  have hv : G1.curve.Nonsingular ![u, v, 1] :=
    (WeierstrassCurve.Jacobian.nonsingular_some u v).mpr h
  rw [G1.Valid, G1.toPoint, hr]
  exact ⟨hv, (WeierstrassCurve.Jacobian.Point.toAffine_some hv).symm⟩

private theorem deployed (x y : Fp) (h : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    G1.Valid (isoMapG1 x y) ∧ phi (.some _ _ h) = G1.toPoint (isoMapG1 x y) := by
  change G1.Valid (isoMapG1 x y) ∧ forward.send (.some _ _ h) = G1.toPoint (isoMapG1 x y)
  rw [isoMapG1]
  simp only [Fp.baseField_isZero, Fp.baseField_powNat, Fp.baseField_inverse, Fp.baseField_one,
    Bool.or_eq_true, G1.isZero_iff, denomX, denomY]
  by_cases hz : ev fg (Fp.toZMod x) = 0
  · rw [ite_eq_left (Or.inl (by rw [hz, zero_pow (by decide)])), forward.pole h hz]
    exact ⟨G1.valid_zero, G1.toPoint_zero.symm⟩
  rw [ite_eq_right (not_or.mpr ⟨pow_ne_zero _ hz, pow_ne_zero _ hz⟩), forward.regular h hz]
  apply affineRep _ _ (forward.lands h hz)
  · rw [Fp.toZMod_mul, evaluator, kOne, Fp.toZMod_inverse, denomX, div_eq_mul_inv]
    rfl
  rw [Fp.toZMod_mul, Fp.toZMod_mul, evaluator, kThree, Fp.toZMod_inverse, denomY, div_eq_mul_inv]
  rfl

private theorem agree (x y : Fp) (h : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    phi (.some _ _ h) = G1.toPoint (isoMapG1 x y) := (deployed x y h).2

private theorem addBridge (x y z t : Fp) (h : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod y))
    (k : (curve ca cb).Nonsingular (Fp.toZMod z) (Fp.toZMod t)) :
    G1.toPoint (G1.add (isoMapG1 x y) (isoMapG1 z t)) = phi (.some _ _ h + .some _ _ k) := by
  rw [G1.toPoint_add (deployed x y h).1 (deployed z t k).1, map_add, agree x y h, agree z t k]
  rfl

private theorem negBridge (x y : Fp) (h : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    G1.toPoint (isoMapG1 x (-y)) = G1.toPoint (G1.neg (isoMapG1 x y)) := by
  have e : Fp.toZMod (-y) = (curve ca cb).negY (Fp.toZMod x) (Fp.toZMod y) := by
    rw [Fp.toZMod_neg, negOrd]
  have k : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod (-y)) := by
    rw [e]; exact (nonsingular_neg ..).mpr h
  have ho : Point.some _ _ k = -Point.some _ _ h := by rw [Point.neg_some]; exact samePt rfl e
  rw [G1.toPoint_neg (deployed x y h).1, ← agree x _ k, ← agree x y h, ho, map_neg]
  rfl

private theorem zeroBridge (x y : Fp) (h : (curve ca cb).Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    isoMapG1 x y = G1.zero ↔ phi (.some _ _ h) = 0 := by
  refine ⟨fun e => by rw [agree x y h, e, G1.toPoint_zero]; rfl, fun e => ?_⟩
  have hg : ev fg (Fp.toZMod x) = 0 := by
    by_contra hn
    change forward.send (.some _ _ h) = 0 at e
    rw [forward.regular h hn] at e
    exact Point.some_ne_zero _ e
  rw [isoMapG1]
  simp only [Fp.baseField_isZero, Fp.baseField_powNat, Bool.or_eq_true, G1.isZero_iff, denomX, hg,
    zero_pow (by decide : 2 ≠ (0 : ℕ)), true_or, ite_true]

end

section
open Polynomial MapToCurve

private def fpPol (l : List Fp) : Polynomial K :=
  l.foldr (fun c r => C (Fp.toZMod c) + X * r) (C 0)

private theorem fpPoly (l : List Fp) : fpPol l = pol (zs l) := by
  induction l with
  | nil => exact map_zero C
  | cons c l ih =>
    simp only [fpPol, zs, List.foldr_cons, List.map_cons, pol_cons] at ih ⊢
    rw [ih]

private theorem polLine (x : K) : pol (line x) = X - C x := by
  rw [line, pol_cons, pol_cons, pol_nil, mul_zero, add_zero, map_one, mul_one, map_neg]
  ring

private theorem denominators :
    let g := (X - C q1.1) * (X - C q2.1) * (X - C q3.1) * (X - C q4.1) * (X - C q5.1)
    let p := X * X * (X * X) * X
    fpPol K2 + p * p = g * g ∧ fpPol K4 + p * p * p = g * g * g := by
  have eg := congrArg pol qFactors
  simp only [quintic, pol_times, polLine] at eg
  have ex := congrArg pol kTwo
  have ey := congrArg pol kFour
  rw [pol_top, pol_times, eg, show (zs K2).length = 10 from rfl] at ex
  rw [pol_top, pol_times, pol_times, eg, show (zs K4).length = 15 from rfl] at ey
  dsimp only
  rw [fpPoly, fpPoly, ← ey, ← ex]
  constructor <;> ring

end

private def qp : Pt ca cb := .some _ _ nsq1
private def rp : Pt 0 4 := .some _ _ nsr1

private theorem qSteps : AtPt (qp + qp) q2 ∧ AtPt (qp + qp + qp) q3 ∧
    AtPt (qp + qp + qp + qp) q4 ∧ AtPt (qp + qp + qp + qp + qp) q5 := by
  have h : AtPt qp q1 := ⟨_, rfl⟩
  have u : AtPt (qp + qp) q2 := h.next h (by decide +kernel)
  have v : AtPt (qp + qp + qp) q3 := u.next h (by decide +kernel)
  have w : AtPt (qp + qp + qp + qp) q4 := v.next h (by decide +kernel)
  exact ⟨u, v, w, w.next h (by decide +kernel)⟩

private theorem rSteps : AtPt (rp + rp) r2 ∧ AtPt (rp + rp + rp) r3 ∧
    AtPt (rp + rp + rp + rp) r4 ∧ AtPt (rp + rp + rp + rp + rp) r5 := by
  have h : AtPt rp r1 := ⟨_, rfl⟩
  have u : AtPt (rp + rp) r2 := h.next h (by decide +kernel)
  have v : AtPt (rp + rp + rp) r3 := u.next h (by decide +kernel)
  have w : AtPt (rp + rp + rp + rp) r4 := v.next h (by decide +kernel)
  exact ⟨u, v, w, w.next h (by decide +kernel)⟩

private theorem qKernel (P : Pt ca cb) : phi P = 0 ↔ Cycle qp P :=
  kernel forward phi (fun _ => rfl) (p := q1) ⟨_, rfl⟩ qSteps.1 qSteps.2.1
    qSteps.2.2.1 qSteps.2.2.2 (rootsEq qFactors) P

private theorem rKernel (P : Pt 0 4) : psi P = 0 ↔ Cycle rp P :=
  kernel dual psi (fun _ => rfl) (p := r1) ⟨_, rfl⟩ rSteps.1 rSteps.2.1
    rSteps.2.2.1 rSteps.2.2.2 (rootsEq rFactors) P

private theorem qOrder : qp ≠ 0 ∧ eleven qp = 0 := by
  have e := (qKernel qp).mpr (Or.inr (Or.inl rfl))
  exact ⟨Point.some_ne_zero nsq1, by rw [← leftEleven, e, map_zero]⟩

private theorem rOrder : rp ≠ 0 ∧ eleven rp = 0 := by
  have e := (rKernel rp).mpr (Or.inr (Or.inl rfl))
  exact ⟨Point.some_ne_zero nsr1, by rw [← rightEleven, e, map_zero]⟩

private theorem qCard : Nat.card {P // phi P = 0} = 11 := kernelCard qOrder qKernel

private theorem rCard : Nat.card {P // psi P = 0} = 11 := kernelCard rOrder rKernel

/-! ## Public group homomorphisms, kernels, and `[11]` identities -/

private theorem curve_eq_isoG1Curve :
    curve ca cb = ⟨0, 0, 0, Fp.toZMod Aprime, Fp.toZMod Bprime⟩ := by
  rw [← aEq, ← bEq]
  rfl

private theorem curve_eq_g1Curve : curve 0 4 = G1.curve.toAffine := rfl

private theorem eleven_eq_nsmul {A B : K} (P : Pt A B) : eleven P = 11 • P := by
  unfold eleven
  simp only [show (11 : ℕ) = 8 + 2 + 1 by rfl, add_nsmul, one_nsmul,
    show (8 : ℕ) = 4 + 4 by rfl, show (4 : ℕ) = 2 + 2 by rfl, two_nsmul]

public section

/-- The RFC 9380 Appendix E.2 isogenous curve `E' : y^2 = x^3 + A' * x + B'` over `Fp`. -/
def isoG1Curve : WeierstrassCurve.Affine (ZMod Fp.modulus) := curve ca cb

/-- The RFC 9380 Appendix E.2 11-isogeny from `E'` to `G1`'s curve as a group homomorphism. -/
def isoG1Hom : isoG1Curve.Point →+ G1.curve.toAffine.Point := phi

/-- The explicit Vélu dual 11-isogeny from `G1`'s curve back to `E'` as a group homomorphism. -/
def dualG1Hom : G1.curve.toAffine.Point →+ isoG1Curve.Point := psi

/-- The homomorphism `isoG1Hom` agrees with `MapToCurve.isoMapG1` on every affine point of `E'`. -/
theorem isoG1Hom_eq_toPoint_isoMapG1 (x y : Fp)
    -- The point `(x, y)` is nonsingular on `E'`.
    (h : isoG1Curve.Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    -- The homomorphism sends it to the affine point of `isoMapG1 x y`.
    isoG1Hom (Point.some (Fp.toZMod x) (Fp.toZMod y) h) = G1.toPoint (isoMapG1 x y) :=
  agree x y h

/-- Addition in `G1` of two `isoMapG1` images matches addition on `E'` followed by `isoG1Hom`. -/
theorem toPoint_add_isoMapG1 (x₁ y₁ x₂ y₂ : Fp)
    -- The first point is nonsingular on `E'`.
    (h₁ : isoG1Curve.Nonsingular (Fp.toZMod x₁) (Fp.toZMod y₁))
    -- The second point is nonsingular on `E'`.
    (h₂ : isoG1Curve.Nonsingular (Fp.toZMod x₂) (Fp.toZMod y₂)) :
    -- Adding the images in `G1` equals mapping the sum on `E'`.
    G1.toPoint (G1.add (isoMapG1 x₁ y₁) (isoMapG1 x₂ y₂)) =
      isoG1Hom (Point.some (Fp.toZMod x₁) (Fp.toZMod y₁) h₁ +
        Point.some (Fp.toZMod x₂) (Fp.toZMod y₂) h₂) :=
  addBridge x₁ y₁ x₂ y₂ h₁ h₂

/-- `isoMapG1` returns `G1.zero` exactly when the point lies in the kernel of `isoG1Hom`. -/
theorem isoMapG1_eq_zero_iff (x y : Fp)
    -- The point `(x, y)` is nonsingular on `E'`.
    (h : isoG1Curve.Nonsingular (Fp.toZMod x) (Fp.toZMod y)) :
    -- The implementation returns zero iff `isoG1Hom` vanishes on the point.
    isoMapG1 x y = G1.zero ↔ isoG1Hom (Point.some (Fp.toZMod x) (Fp.toZMod y) h) = 0 :=
  zeroBridge x y h

/-- The rational kernel of `isoG1Hom` has exact cardinality 11. -/
theorem card_ker_isoG1Hom : Nat.card {P : isoG1Curve.Point // isoG1Hom P = 0} = 11 :=
  qCard

/-- Every fiber of `isoG1Hom` is finite with at most 11 rational points. -/
theorem card_fiber_isoG1Hom_le (Q : G1.curve.toAffine.Point) :
    Finite {P : isoG1Curve.Point // isoG1Hom P = Q} ∧
      Nat.card {P : isoG1Curve.Point // isoG1Hom P = Q} ≤ 11 :=
  ⟨(fibers qCard Q).1, (fibers qCard Q).2.1⟩

/-- Every nonempty fiber of `isoG1Hom` has exact cardinality 11. -/
theorem card_fiber_isoG1Hom_eq (Q : G1.curve.toAffine.Point)
    -- The target point lies in the image of `isoG1Hom`.
    (h : ∃ P : isoG1Curve.Point, isoG1Hom P = Q) :
    -- Its fiber has 11 rational points.
    Nat.card {P : isoG1Curve.Point // isoG1Hom P = Q} = 11 :=
  (fibers qCard Q).2.2 h

/-- The rational kernel of `dualG1Hom` has exact cardinality 11. -/
theorem card_ker_dualG1Hom : Nat.card {Q : G1.curve.toAffine.Point // dualG1Hom Q = 0} = 11 :=
  rCard

/-- Every fiber of `dualG1Hom` is finite with at most 11 rational points. -/
theorem card_fiber_dualG1Hom_le (P : isoG1Curve.Point) :
    Finite {Q : G1.curve.toAffine.Point // dualG1Hom Q = P} ∧
      Nat.card {Q : G1.curve.toAffine.Point // dualG1Hom Q = P} ≤ 11 :=
  ⟨(fibers rCard P).1, (fibers rCard P).2.1⟩

/-- Composing `dualG1Hom` after `isoG1Hom` is multiplication by 11 on `E'`. -/
theorem dualG1Hom_comp_isoG1Hom (P : isoG1Curve.Point) :
    dualG1Hom (isoG1Hom P) = 11 • P :=
  (leftEleven P).trans (eleven_eq_nsmul P)

/-- Composing `isoG1Hom` after `dualG1Hom` is multiplication by 11 on `G1`'s curve. -/
theorem isoG1Hom_comp_dualG1Hom (Q : G1.curve.toAffine.Point) :
    isoG1Hom (dualG1Hom Q) = 11 • Q :=
  (rightEleven Q).trans (eleven_eq_nsmul Q)

end

end

end EthLib.Cryptography.Bls.MapToCurve
