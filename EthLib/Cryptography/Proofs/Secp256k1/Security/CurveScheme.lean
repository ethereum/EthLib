module

public import EthLib.Cryptography.Proofs.Ecdsa.Curve
public import EthLib.Cryptography.Proofs.Secp256k1.Security.Game

/-!
# Proofs: ECDSA over any curve is a GenDSA scheme

ECDSA over a curve that meets the laws of the generic ECDSA proofs is a GenDSA scheme.

With `Π` the identity, its verification and its signing are the game's.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], §3.1, Definition 2 (b), Lemma 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open Cryptography.Ecdsa ShortWeierstrass Fin.CommRing

-- The bijection `Π` permutes all `2^256` strings, as in the source with `L = 256`.
/-- The 256-bit strings, read as integers below `2^256`: the set that the bijection permutes. -/
abbrev Bits256 := Fin (2 ^ 256)

variable {p n : Nat} [NeZero p] [Params (Fin p)] {E M : Type} [AddCommGroup E]
  [Module (ZMod n) E]

/-- The `x` coordinate of a group element: that of the point of the curve that maps to it.

It is `0` when no affine point of the curve maps to the element, as for the zero. -/
noncomputable def pointX (toPoint : Point (Fin p) → E) (X : E) : Fin p := by
  classical
  exact if h : ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = X
    then h.choose else 0

/-- ECDSA over the curve `C` as a GenDSA scheme, for messages that `H` hashes to integers.

The normal form of `s` is the one that the signing of the curve applies. -/
noncomputable def curveScheme (C : Curve p n) (toPoint : Point (Fin p) → E) (hp : p ≤ 2 ^ 256)
    (normalize : ZMod n → ZMod n) (H : M → Nat) : Scheme (ZMod n) E Bits256 M where
  g := toPoint C.generator
  -- The encoding `φ` of a point is its `x` coordinate as a 256-bit string.
  encode X := ⟨(pointX toPoint X).val, (pointX toPoint X).isLt.trans_le hp⟩
  -- The map `ψ` reduces it mod `n`.
  reduce a := (a.val : ZMod n)
  -- A message is hashed to an integer, taken mod `n`.
  hash m := (H m : ZMod n)
  normalize := normalize

/-- A residue below `n` is nonzero mod `n` exactly when it is positive. -/
private theorem natCast_ne_zero_iff {r : Nat} (hr : r < n) : (r : ZMod n) ≠ 0 ↔ 0 < r := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.pos_of_ne_zero fun h0 => h (h0 ▸ dvd_zero _),
    fun h hd => by have := Nat.eq_zero_of_dvd_of_lt hd hr; omega⟩

variable {C : Curve p n} {toPoint : Point (Fin p) → E} {toZMod : Fin n ≃+* ZMod n}
  (hC : C.Laws toPoint toZMod) (hp : p ≤ 2 ^ 256) (normalize : ZMod n → ZMod n) (H : M → Nat)
include hC

/-- The `x` coordinate of the image of a point of the curve is the `x` of the point. -/
theorem pointX_toPoint_affine {x y : Fin p} (hc : (Point.affine x y).isOnCurve = true) :
    pointX toPoint (toPoint (.affine x y)) = x := by
  classical
  have h : ∃ x' y' : Fin p, (Point.affine x' y').isOnCurve = true ∧
      toPoint (.affine x' y') = toPoint (.affine x y) := ⟨x, y, hc, rfl⟩
  unfold pointX
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hc', he⟩ := h.choose_spec.choose_spec
  -- The point of the curve with a given image in the group is unique.
  have := (hC.toPoint_inj hc' hc).mp he
  exact (Point.affine.inj this).1

/-- The negative of an element that is the image of a point of the curve has the same `x`. -/
private theorem pointX_neg_of_exists {X : E}
    (h : ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = X) :
    pointX toPoint (-X) = pointX toPoint X ∧
      ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = -X := by
  obtain ⟨x, y, hc, rfl⟩ := h
  -- The negative of `(x, y)` is `(x, -y)`, which is on the curve and maps to `-X`.
  have hc' : (Point.affine x (-y)).isOnCurve = true := hC.isOnCurve_neg hc
  have hneg : toPoint (.affine x (-y)) = -toPoint (.affine x y) := hC.toPoint_neg hc
  exact ⟨by rw [← hneg, pointX_toPoint_affine hC hc', pointX_toPoint_affine hC hc],
    x, -y, hc', hneg⟩

/-- Opposite elements have the same `x` coordinate. -/
private theorem pointX_neg (X : E) : pointX toPoint (-X) = pointX toPoint X := by
  by_cases h : ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = X
  · exact (pointX_neg_of_exists hC h).1
  · -- No point maps to `X`, so none maps to `-X`, and both coordinates are `0`.
    have h' : ¬ ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧
        toPoint (.affine x y) = -X := fun h' => by
      obtain ⟨-, hex⟩ := pointX_neg_of_exists hC h'
      exact h (by simpa using hex)
    classical
    unfold pointX
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

/-- The base point is not the identity. -/
theorem curveScheme_g_ne_zero : (curveScheme C toPoint hp normalize H).g ≠ 0 :=
  hC.toPoint_generator_ne_zero

/-- Opposite points have the same `x` coordinate. -/
theorem curveScheme_encodeNeg : (curveScheme C toPoint hp normalize H).EncodeNeg := by
  intro X
  simp only [curveScheme, pointX_neg hC X]

/-- Two nonzero group elements with the same `x` coordinate are equal or opposite.

That is part (b) of Definition 2 of the source, which their Lemma 2 proves.

Each element must be the image of a point of the curve. -/
theorem curveScheme_semiInjective
    (hsurj : ∀ X : E, ∃ P : Point (Fin p), P.isOnCurve = true ∧ toPoint P = X) :
    (curveScheme C toPoint hp normalize H).SemiInjective := by
  -- A nonzero element is the image of an affine point of the curve.
  have haff : ∀ X : E, X ≠ 0 → ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧
      toPoint (.affine x y) = X := by
    intro X hX
    obtain ⟨P, hP, rfl⟩ := hsurj X
    cases P with
    | infinity => exact absurd hC.toPoint_infinity hX
    | affine x y => exact ⟨x, y, hP, rfl⟩
  intro X Y hX hY h
  obtain ⟨x, y, hc, rfl⟩ := haff X hX
  obtain ⟨x', y', hc', rfl⟩ := haff Y hY
  have hv := congrArg Fin.val h
  simp only [curveScheme, pointX_toPoint_affine hC hc, pointX_toPoint_affine hC hc'] at hv
  obtain rfl : x = x' := Fin.ext hv
  rcases hC.y_eq_or_eq_neg hc hc' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (hC.toPoint_neg hc)

/-- A nonzero element whose `x` reduces to `r` is the image of a point `(x, y)` with `x mod n = r`.

The residue `r` must not be zero, as the encoding of an element off the image is `0`. -/
private theorem pointX_iff {r : Nat} (hr : r < n) (hr0 : (r : ZMod n) ≠ 0) (R : E) :
    (R ≠ 0 ∧ ((pointX toPoint R).val : ZMod n) = r) ↔
      ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = R ∧
        x.val % n = r := by
  constructor
  · rintro ⟨hR0, hx⟩
    by_cases h : ∃ x y : Fin p, (Point.affine x y).isOnCurve = true ∧ toPoint (.affine x y) = R
    · obtain ⟨x, y, hc, rfl⟩ := h
      refine ⟨x, y, hc, rfl, ?_⟩
      rw [pointX_toPoint_affine hC hc, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr] at hx
      exact hx
    · -- No point maps to `R`, so its coordinate is `0`, which `r` is not.
      classical
      unfold pointX at hx
      rw [dite_eq_right_of_eq_false (eq_false h)] at hx
      exact absurd (by simpa using hx.symm) hr0
  · rintro ⟨x, y, hc, rfl, hx⟩
    refine ⟨fun h0 => ?_, ?_⟩
    · have := (hC.toPoint_eq_zero hc).mp h0
      exact nomatch this
    · rw [pointX_toPoint_affine hC hc, ← hx, ZMod.natCast_mod]

/-- The verification of the curve is the game's, with `Π` the identity, for `r` and `s` below `n`.

A point off the curve must map to the identity, which both reject as a key. -/
theorem curve_verify_eq_verify_curveScheme [Fact n.Prime] [DecidableEq E]
    (hoff : ∀ P : Point (Fin p), P.isOnCurve = false → toPoint P = 0)
    (q : Point (Fin p)) (m : M) (r s : Nat) :
    C.verify q (H m) r s = (decide (r < n ∧ s < n) &&
      verify (curveScheme C toPoint hp normalize H) (Equiv.refl Bits256) (toPoint q) m r s) := by
  cases hq : q.isOnCurve with
  | false =>
    rw [Curve.verify_of_not_isOnCurve C hq, hoff q hq]
    simp [Security.verify]
  | true =>
    rw [Bool.eq_iff_iff, hC.verify_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
    by_cases hrs : r < n ∧ s < n
    swap
    · exact iff_of_false (fun h => hrs ⟨h.1.2, h.2.1.2⟩) (fun h => hrs h.1)
    obtain ⟨hr, hs⟩ := hrs
    have hr0 := natCast_ne_zero_iff hr
    have hs0 := natCast_ne_zero_iff hs
    have hq0 : toPoint q ≠ 0 ↔ q ≠ .infinity := not_congr (hC.toPoint_eq_zero hq)
    -- The point the game rebuilds is `s⁻¹ (H g + r X)`, which is `(H / s) g + (r / s) X`.
    have hU : ((s : ZMod n)⁻¹ • ((H m : ZMod n) • toPoint C.generator +
        (r : ZMod n) • toPoint q)) = ((H m : ZMod n) / s) • toPoint C.generator +
        ((r : ZMod n) / s) • toPoint q := by
      rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    rw [Security.verify, decide_eq_true_iff]
    simp only [curveScheme, conversion, Equiv.refl_apply]
    rw [hq0, hr0, hs0, hU]
    constructor
    · rintro ⟨hr', hs', hqi, -, x, y, hc, hR, hx⟩
      have hr'' : (r : ZMod n) ≠ 0 := hr0.mpr hr'.1
      have hR0 := (pointX_iff hC hr hr'' _).mpr ⟨x, y, hc, hR, hx⟩
      refine ⟨⟨hr, hs⟩, hqi, hr'.1, hs'.1, fun hU0 => hR0.1 ?_, hR0.2⟩
      rw [← hU, hU0, smul_zero]
    · rintro ⟨-, hqi, hr', hs', hU0, hx⟩
      have hR0 : ((H m : ZMod n) / s) • toPoint C.generator +
          ((r : ZMod n) / s) • toPoint q ≠ 0 := by
        rw [← hU]
        exact smul_ne_zero (inv_ne_zero (hs0.mpr hs')) hU0
      obtain ⟨x, y, hc, hR, hx'⟩ := (pointX_iff hC hr (hr0.mpr hr') _).mp ⟨hR0, hx⟩
      exact ⟨⟨hr', hr⟩, ⟨hs', hs⟩, hqi, hq, x, y, hc, hR, hx'⟩

/-- A signature of SEC 1 v2 §4.1.3 with the nonce `k` is the game's signature with that nonce.

The hash of the message must be the integer `e` that the signer reads, mod `n`.

The game applies the normal form to `s`, which the signing of the curve may apply too. -/
theorem signNonce_curveScheme [Fact n.Prime] [DecidableEq E] {d e k r s : Fin n} {x y : Fin p}
    {m : M} (hk : k ≠ 0) (hR : C.mul k C.generator = .affine x y) (hr : r = Fin.ofNat _ x.val)
    (hr0 : r ≠ 0) (hs : s = C.inv k * (e + r * d)) (hs0 : s ≠ 0)
    (he : (H m : ZMod n) = toZMod e) :
    signNonce (curveScheme C toPoint hp normalize H) (Equiv.refl Bits256) (toZMod d) m
        (toZMod k) = some (toZMod r, normalize (toZMod s)) := by
  have hne (a : Fin n) (ha : a ≠ 0) : toZMod a ≠ 0 :=
    fun h => ha (toZMod.injective (h.trans (map_zero _).symm))
  have hc : (Point.affine x y).isOnCurve = true := hR ▸ hC.isOnCurve_mul k hC.isOnCurve_generator
  -- The nonce point `k g` has `x` coordinate `x`, so its conversion is `r`.
  have hconv : conversion (curveScheme C toPoint hp normalize H) (Equiv.refl Bits256)
      (toZMod k • (curveScheme C toPoint hp normalize H).g) = toZMod r := by
    simp only [conversion, curveScheme, Equiv.refl_apply]
    rw [← hC.toPoint_mul k hC.isOnCurve_generator, hR, pointX_toPoint_affine hC hc, hr,
      Curve.toZMod_ofNat]
  have hu : (curveScheme C toPoint hp normalize H).hash m + toZMod d * toZMod r =
      toZMod (e + r * d) := by
    simp only [curveScheme, map_add, map_mul, he]
    ring
  have hdiv : toZMod (e + r * d) / toZMod k = toZMod s := by
    rw [hs, map_mul, hC.toZMod_inv, div_eq_inv_mul]
  have hu0 : toZMod (e + r * d) ≠ 0 := fun h0 => hne s hs0 (by rw [← hdiv, h0, zero_div])
  simp only [signNonce, hconv, hu]
  have hcond : (toZMod k = 0 ∨ toZMod r = 0 ∨ toZMod (e + r * d) = 0) = False :=
    eq_false (by simp only [not_or]; exact ⟨hne k hk, hne r hr0, hu0⟩)
  rw [ite_eq_right_of_eq_false _ _ hcond, hdiv]
  rfl

end EthLib.Cryptography.Secp256k1.Security
