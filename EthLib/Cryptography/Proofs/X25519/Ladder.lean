module

public import EthLib.Cryptography.Proofs.X25519
public import EthLib.Cryptography.Proofs.X25519.Field
public import EthLib.Cryptography.Proofs.MontgomeryCurve

/-!
# Proofs: what the X25519 ladder computes

It proves that the ladder of [RFC 7748 §5][rfc] computes the u-coordinate of `[k] P` on Curve25519.

This holds for a scalar `k` below `2^255` and a point `P` whose u-coordinate is not `0`.

It holds as well on each curve `B v^2 = u^3 + 486662 u^2 + u` with `B` other than `0`.

X25519 encodes the point at infinity by the u-coordinate `0`.

It also proves what X25519 returns for the input u-coordinate `0`.

[rfc]: https://www.rfc-editor.org/rfc/rfc7748#section-5
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve

/-- Curve25519, `v^2 = u^3 + 486662 u^2 + u`, RFC 7748 §4.1. -/
abbrev curve25519 : WeierstrassCurve.Affine (ZMod modulus) :=
  MontgomeryCurve.curve (486662 : ZMod modulus)

/-- Swapping by an exclusive or is swapping twice. -/
private theorem conditionalSwap_bne (a b : Bool) (s : LadderState) :
    conditionalSwap (a != b) s = conditionalSwap b (conditionalSwap a s) := by
  cases a <;> cases b <;> rfl

/-- The new first pair of a step is the doubling of the swapped first pair. -/
private theorem ladderStep_first (u : Fp) (bit : Bool) (s : LadderState) :
    let t := conditionalSwap (s.swap != bit) s
    toZMod (ladderStep u bit s).x2 = (double 121665 (toZMod t.x2) (toZMod t.z2)).1 ∧
      toZMod (ladderStep u bit s).z2 = (double 121665 (toZMod t.x2) (toZMod t.z2)).2 := by
  constructor <;> rfl

/-- The new second pair of a step is the differential addition of the swapped pairs. -/
private theorem ladderStep_second (u : Fp) (bit : Bool) (s : LadderState) :
    let t := conditionalSwap (s.swap != bit) s
    toZMod (ladderStep u bit s).x3 =
        (diffAdd (toZMod u) (toZMod t.x2) (toZMod t.z2) (toZMod t.x3) (toZMod t.z3)).1 ∧
      toZMod (ladderStep u bit s).z3 =
        (diffAdd (toZMod u) (toZMod t.x2) (toZMod t.z2) (toZMod t.x3) (toZMod t.z3)).2 := by
  constructor <;> rfl

/-- The constant of the doubling is `(A - 2) / 4` for Curve25519. -/
private theorem four_mul_a24 : 4 * (121665 : ZMod modulus) = 486662 - 2 := by
  norm_num

/-- `2` is not zero in the field of Curve25519. -/
private theorem two_ne_zero' : (2 : ZMod modulus) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod modulus) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd (by norm_num) h2) (by unfold modulus; norm_num)

/-! ## The ladder on a twist

The steps below hold on every curve `B v^2 = u^3 + 486662 u^2 + u` with `B ≠ 0`.

Curve25519 is the case `B = 1`.
-/

variable {W : WeierstrassCurve.Affine (ZMod modulus)} {B : ZMod modulus}

/-- Curve25519 is its twist by `1`. -/
private theorem curve25519_eq_twist : curve25519 = twist 486662 1 :=
  curve_eq_twist _

/-- A point and its negation share their u-coordinate. -/
private theorem twistUCoord_neg (P : W.Point) : twistUCoord B (-P) = twistUCoord B P := by
  cases P <;> rfl

/-- A pair of `(n • P, (n + 1) • P)` after the pending swap. -/
private def Inv (B : ZMod modulus) (P : W.Point) (s : LadderState) (n : Nat) : Prop :=
  let t := conditionalSwap s.swap s
  TwistRepresents B (toZMod t.x2) (toZMod t.z2) (n • P) ∧
    TwistRepresents B (toZMod t.x3) (toZMod t.z3) ((n + 1) • P)

/-- One step with bit `b` takes the pairs of `n` to the pairs of `2 n + b`. -/
private theorem inv_ladderStep (hW : W = twist 486662 B) (hB : B ≠ 0) {P : W.Point} {u : Fp}
    (hu : toZMod u = twistUCoord B P) (hP : twistUCoord B P ≠ 0) {s : LadderState} {n : Nat}
    (h : Inv B P s n) (b : Bool) : Inv B P (ladderStep u b s) (2 * n + b.toNat) := by
  subst hW
  obtain ⟨h1, h2⟩ := ladderStep_first u b s
  obtain ⟨h3, h4⟩ := ladderStep_second u b s
  rw [conditionalSwap_bne] at h1 h2 h3 h4
  obtain ⟨hQ, hR⟩ := h
  have hswap : (ladderStep u b s).swap = b := rfl
  unfold Inv
  rw [hswap]
  generalize conditionalSwap s.swap s = t at hQ hR h1 h2 h3 h4
  generalize ladderStep u b s = s' at h1 h2 h3 h4
  have hu0 : toZMod u ≠ 0 := hu ▸ hP
  cases b
  · simp only [conditionalSwap, Bool.false_eq_true, ite_false] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
    refine ⟨?_, ?_⟩
    · have := hQ.double four_mul_a24
      rwa [← add_nsmul, ← two_mul] at this
    · have hd : twistUCoord B ((n + 1) • P - n • P) = toZMod u := by
        rw [add_nsmul, one_nsmul, add_sub_cancel_left, hu]
      have := hQ.diffAdd two_ne_zero' hB hR hd hu0
      rwa [← add_nsmul, ← add_assoc, ← two_mul] at this
  · simp only [conditionalSwap, ite_true] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
    refine ⟨?_, ?_⟩
    · have hd : twistUCoord B (n • P - (n + 1) • P) = toZMod u := by
        rw [add_nsmul, one_nsmul, sub_add_cancel_left, twistUCoord_neg, hu]
      have := hR.diffAdd two_ne_zero' hB hQ hd hu0
      rwa [← add_nsmul, add_comm (n + 1) n, ← add_assoc, ← two_mul] at this
    · have := hR.double four_mul_a24
      rw [← add_nsmul] at this
      convert this using 2
      simp only [Bool.toNat_true]
      omega

/-- The initial state holds the pairs of `0` and `1`. -/
private theorem inv_init (hB : B ≠ 0) {P : W.Point} {u : Fp} (hu : toZMod u = twistUCoord B P)
    (hP : twistUCoord B P ≠ 0) : Inv B P ⟨1, 0, u, 1, false⟩ 0 := by
  refine ⟨⟨1, one_ne_zero, ?_, ?_⟩, ?_⟩
  · simp [conditionalSwap]
  · simp [conditionalSwap]
  · cases P with
    | zero => exact absurd rfl hP
    | some x y h =>
      -- The pair `(u : 1)` is the multiple of `(x : B)` by the inverse of `B`.
      refine ⟨B⁻¹, inv_ne_zero hB, ?_, ?_⟩
      · simp [conditionalSwap, hu, twistUCoord, div_eq_inv_mul]
      · simp [conditionalSwap, hB]

/-- Reading bit `m` appends it below the bits above it. -/
private theorem div_two_pow_eq (k m : Nat) :
    k / 2 ^ m = 2 * (k / 2 ^ (m + 1)) + (k.testBit m).toNat := by
  rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- After `j` steps, the state holds the pairs of the top `j` bits of `k`. -/
private theorem inv_foldl (hW : W = twist 486662 B) (hB : B ≠ 0) {P : W.Point} {u : Fp}
    (hu : toZMod u = twistUCoord B P) (hP : twistUCoord B P ≠ 0) {k : Nat} (hk : k < 2 ^ 255) :
    ∀ j ≤ 255,
    Inv B P ((List.range j).foldl (fun s i => ladderStep u (k.testBit (254 - i)) s)
      ⟨1, 0, u, 1, false⟩) (k / 2 ^ (255 - j))
  | 0, _ => by
    rw [Nat.sub_zero, Nat.div_eq_of_lt hk]
    exact inv_init hB hu hP
  | j + 1, hj => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have := inv_ladderStep hW hB hu hP (inv_foldl hW hB hu hP hk j (by omega))
      (k.testBit (254 - j))
    have e : 255 - j = 254 - j + 1 := by omega
    rw [e, ← div_two_pow_eq] at this
    rwa [show 255 - (j + 1) = 254 - j by omega]

/-- The power `z ^ (p - 2)` is the inverse, `0` included. -/
private theorem pow_sub_two_eq_inv (z : ZMod modulus) : z ^ (modulus - 2) = z⁻¹ := by
  have h2 : 2 < modulus := by unfold modulus; norm_num
  by_cases hz : z = 0
  · rw [hz, inv_zero, zero_pow (by omega)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show modulus - 2 + 1 = modulus - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz

/-- A reduced natural number is its cast to the field. -/
private theorem toZMod_ofNat (n : Nat) : toZMod (Fin.ofNat modulus n) = (n : ZMod modulus) := by
  rfl

/-- An element is the cast of its value. -/
private theorem toZMod_eq_val (x : Fp) : toZMod x = (x.val : ZMod modulus) :=
  (ZMod.natCast_zmod_val (toZMod x)).symm

/-- The final division of X25519 is a field division. -/
private theorem toZMod_div (x z : Fp) :
    toZMod (Fin.ofNat modulus (x.val * Nat.powMod z.val (modulus - 2) modulus)) =
      toZMod x * (toZMod z)⁻¹ := by
  rw [toZMod_ofNat, Nat.powMod_def, ← pow_sub_two_eq_inv, toZMod_eq_val x, toZMod_eq_val z]
  push_cast
  rw [ZMod.natCast_mod, Nat.cast_pow]

/-- After all 255 bits, the pairs are those of `k` and `k + 1`, after the pending swap.

The curve is given up to an equality, so that Curve25519 itself is a case. -/
private theorem inv_ladder (hW : W = twist 486662 B) (hB : B ≠ 0) {P : W.Point} {u : Fp}
    (hu : toZMod u = twistUCoord B P) (hP : twistUCoord B P ≠ 0) {k : Nat} (hk : k < 2 ^ 255) :
    Inv B P (ladder k u) k := by
  have := inv_foldl hW hB hu hP hk 255 le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one] at this
  exact this

/-- After all 255 bits, the first pair is a projective u-coordinate of `[k] P`.

The pending swap is applied first, as X25519 applies it.

The second pair is then a projective u-coordinate of `[k + 1] P`. -/
theorem ladder_represents (k : Nat) (hk : k < 2 ^ 255) (P : curve25519.Point)
    (hP : uCoord P ≠ 0) :
    let s := conditionalSwap (ladder k (toZMod.symm (uCoord P))).swap
      (ladder k (toZMod.symm (uCoord P)))
    Represents (toZMod s.x2) (toZMod s.z2) (k • P) ∧
      Represents (toZMod s.x3) (toZMod s.z3) ((k + 1) • P) := by
  intro s
  have hu : toZMod (toZMod.symm (uCoord P)) = twistUCoord 1 P := by
    rw [toZMod.apply_symm_apply, twistUCoord_one]
  have := inv_ladder curve25519_eq_twist one_ne_zero hu (by rwa [twistUCoord_one]) hk
  exact ⟨twistRepresents_one_iff.mp this.1, twistRepresents_one_iff.mp this.2⟩

/-- After all 255 bits, the first pair is a projective u-coordinate of `[k] Q` on a twist.

The pending swap is applied first, as X25519 applies it.

The second pair is then a projective u-coordinate of `[k + 1] Q`.

It needs `B ≠ 0` and a point `Q` whose u-coordinate is not `0`. -/
theorem ladder_twistRepresents (hB : B ≠ 0) (k : Nat) (hk : k < 2 ^ 255)
    (Q : (twist 486662 B).Point) (hQ : twistUCoord B Q ≠ 0) :
    let s := conditionalSwap (ladder k (toZMod.symm (twistUCoord B Q))).swap
      (ladder k (toZMod.symm (twistUCoord B Q)))
    TwistRepresents B (toZMod s.x2) (toZMod s.z2) (k • Q) ∧
      TwistRepresents B (toZMod s.x3) (toZMod s.z3) ((k + 1) • Q) :=
  inv_ladder rfl hB (toZMod.apply_symm_apply _) hQ hk

/-! ## The input coordinate `0`

The theorems above exclude it, so these proofs follow the ladder, not the group law.
-/

/-- Each pair of the state has a coordinate equal to `0`. -/
private def HasZeroCoords (s : LadderState) : Prop :=
  (s.x2 = 0 ∨ s.z2 = 0) ∧ (s.x3 = 0 ∨ s.z3 = 0)

/-- A swap keeps a zero coordinate in each pair. -/
private theorem hasZeroCoords_conditionalSwap {s : LadderState} (h : HasZeroCoords s)
    (b : Bool) : HasZeroCoords (conditionalSwap b s) := by
  cases b
  · exact h
  · exact ⟨h.2, h.1⟩

/-- With `u = 0`, a step sets both second coordinates to `0`.

Each pair of the state before the step must have a coordinate equal to `0`. -/
private theorem ladderStep_zero_z_eq_zero {s : LadderState} (h : HasZeroCoords s) (bit : Bool) :
    (ladderStep 0 bit s).z2 = 0 ∧ (ladderStep 0 bit s).z3 = 0 := by
  have ht := hasZeroCoords_conditionalSwap h (s.swap != bit)
  dsimp only [ladderStep]
  -- The step reads only the swapped state, which keeps a zero coordinate in each pair.
  generalize conditionalSwap (s.swap != bit) s = t at ht ⊢
  -- The factor `E` of the doubling is `4 x z`, and `x` or `z` is `0`.
  have he : (t.x2 + t.z2) * (t.x2 + t.z2) - (t.x2 - t.z2) * (t.x2 - t.z2) = 0 := by
    apply toZMod.injective
    rw [map_sub, map_mul, map_mul, map_add, map_sub, map_zero]
    rcases ht.1 with hx | hz
    · rw [hx, map_zero]; ring
    · rw [hz, map_zero]; ring
  refine ⟨?_, ?_⟩
  · -- The second coordinate of the doubling is `E * (AA + a24 * E)`, with `E = 0`.
    rw [he]
    apply toZMod.injective
    rw [map_mul, map_zero, zero_mul]
  · -- The differential addition multiplies its second coordinate by `u = 0`.
    apply toZMod.injective
    rw [map_mul, map_zero, zero_mul]

/-- With `u = 0`, any run of steps keeps a zero coordinate in each pair. -/
private theorem hasZeroCoords_foldl (f : Nat → Bool) (l : List Nat) {s : LadderState}
    (h : HasZeroCoords s) :
    HasZeroCoords (l.foldl (fun s i => ladderStep 0 (f i) s) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons i t ih =>
    obtain ⟨h2, h3⟩ := ladderStep_zero_z_eq_zero h (f i)
    exact ih ⟨Or.inr h2, Or.inr h3⟩

/-- X25519 of a coordinate that decodes to `0` is the encoding of `0`, for every key.

The hypothesis covers the noncanonical encodings of `0`, and the proof does not use the clamp. -/
theorem x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero (key u : Key)
    (hu : decodeUCoordinate u = 0) : x25519 key u = encodeUCoordinate 0 := by
  -- The initial pairs `(1, 0)` and `(u, 1)`, with `u = 0`, each have a zero coordinate.
  have hinit : HasZeroCoords ⟨1, 0, 0, 1, false⟩ := ⟨Or.inr rfl, Or.inl rfl⟩
  -- Split off the last of the 255 steps, which gives both second coordinates `0`.
  have hz : (ladder (decodeScalar key) 0).z2 = 0 ∧ (ladder (decodeScalar key) 0).z3 = 0 := by
    rw [ladder, show (255 : Nat) = 254 + 1 from rfl, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    exact ladderStep_zero_z_eq_zero (hasZeroCoords_foldl _ _ hinit) _
  unfold x25519
  rw [hu]
  generalize ladder (decodeScalar key) 0 = st at hz ⊢
  -- Either result of the pending swap has the second coordinate `0`.
  have hs : (conditionalSwap st.swap st).z2 = 0 := by
    unfold conditionalSwap
    split
    · exact hz.2
    · exact hz.1
  -- The division by `0` gives `0`.
  have h0 : Fin.ofNat modulus ((conditionalSwap st.swap st).x2.val *
      Nat.powMod (0 : Fp).val (modulus - 2) modulus) = 0 := by
    apply toZMod.injective
    rw [toZMod_div, map_zero, inv_zero, mul_zero]
  dsimp only
  rw [hs, h0]

/-- X25519 of the encoding of `0` is the encoding of `0`, for every key. -/
theorem x25519_encodeUCoordinate_zero (key : Key) :
    x25519 key (encodeUCoordinate 0) = encodeUCoordinate 0 :=
  x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key _
    (decodeUCoordinate_encodeUCoordinate 0)

/-! ## X25519 of an input

The theorems above exclude the points whose u-coordinate is `0`, and these do not.
-/

/-- A clamped scalar is a multiple of 8, so it sends an element whose order divides 8 to zero. -/
theorem decodeScalar_nsmul_eq_zero {G : Type*} [AddMonoid G] (key : Key) {P : G}
    (h8 : 8 • P = 0) : decodeScalar key • P = 0 := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key)
  rw [hm, mul_comm, mul_smul, h8, nsmul_zero]

/-- X25519 of an input that decodes to the u-coordinate of `Q` encodes that of `[k] Q`.

The curve is given up to an equality, so that Curve25519 itself is a case. -/
private theorem x25519_eq_of_eq_twist (hW : W = twist 486662 B) (hB : B ≠ 0) (key u : Key)
    (Q : W.Point) (hu : toZMod (decodeUCoordinate u) = twistUCoord B Q) :
    x25519 key u = encodeUCoordinate (toZMod.symm (twistUCoord B (decodeScalar key • Q))) := by
  subst hW
  by_cases hQ : twistUCoord B Q = 0
  · -- The point is the point at infinity or `(0, 0)`, and a clamped scalar is a multiple of 8.
    have h8 : 8 • Q = 0 := by
      rw [show 8 = 4 * 2 from rfl, mul_smul, two_nsmul_eq_zero_of_twistUCoord_eq_zero hB hQ,
        nsmul_zero]
    -- So the multiple is the point at infinity, and the ladder from `0` ends in `0`.
    rw [decodeScalar_nsmul_eq_zero key h8]
    exact x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key u
      ((map_eq_zero_iff _ toZMod.injective).mp (hu.trans hQ))
  · have h := (inv_ladder rfl hB hu hQ (decodeScalar_lt key)).1
    rw [h.twistUCoord_eq hB, ← toZMod_div, RingEquiv.symm_apply_apply]
    rfl

/-- X25519 of an input that decodes to the u-coordinate of `P` encodes that of `[k] P`.

Here `k` is the clamped scalar, and the u-coordinate of the point at infinity is `0`.

The input may be any 32 bytes that decode to that u-coordinate. -/
theorem x25519_eq_encodeUCoordinate_of_decodeUCoordinate (key u : Key) (P : curve25519.Point)
    (hu : toZMod (decodeUCoordinate u) = uCoord P) :
    x25519 key u = encodeUCoordinate (toZMod.symm (uCoord (decodeScalar key • P))) := by
  rw [← twistUCoord_one]
  exact x25519_eq_of_eq_twist curve25519_eq_twist one_ne_zero key u P
    (hu.trans (twistUCoord_one P).symm)

/-- X25519 of an input that decodes to the u-coordinate of `Q` on a twist encodes that of `[k] Q`.

Here `k` is the clamped scalar, the u-coordinate of the point at infinity is `0`, and `B ≠ 0`. -/
theorem x25519_eq_encodeUCoordinate_of_decodeUCoordinate_twist (hB : B ≠ 0) (key u : Key)
    (Q : (twist 486662 B).Point) (hu : toZMod (decodeUCoordinate u) = twistUCoord B Q) :
    x25519 key u = encodeUCoordinate (toZMod.symm (twistUCoord B (decodeScalar key • Q))) :=
  x25519_eq_of_eq_twist rfl hB key u Q hu

/-- X25519 of the encoded u-coordinate of `P` encodes the u-coordinate of `[k] P`.

Here `k` is the clamped scalar, and the u-coordinate of the point at infinity is `0`. -/
theorem x25519_encodeUCoordinate (key : Key) (P : curve25519.Point) :
    x25519 key (encodeUCoordinate (toZMod.symm (uCoord P))) =
      encodeUCoordinate (toZMod.symm (uCoord (decodeScalar key • P))) :=
  x25519_eq_encodeUCoordinate_of_decodeUCoordinate key _ P
    (by rw [decodeUCoordinate_encodeUCoordinate, toZMod.apply_symm_apply])

/-- X25519 of the encoded u-coordinate of a point `Q` of a twist encodes that of `[k] Q`.

Here `k` is the clamped scalar, the u-coordinate of the point at infinity is `0`, and `B ≠ 0`. -/
theorem x25519_encodeUCoordinate_twist (hB : B ≠ 0) (key : Key) (Q : (twist 486662 B).Point) :
    x25519 key (encodeUCoordinate (toZMod.symm (twistUCoord B Q))) =
      encodeUCoordinate (toZMod.symm (twistUCoord B (decodeScalar key • Q))) :=
  x25519_eq_encodeUCoordinate_of_decodeUCoordinate_twist hB key _ Q
    (by rw [decodeUCoordinate_encodeUCoordinate, toZMod.apply_symm_apply])

end EthLib.Cryptography.X25519
