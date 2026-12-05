module

public import EthLib.Cryptography.Bls.G1
public import EthLib.Cryptography.Bls.G2
public import EthLib.Cryptography.Bls.Fp12

/-!
# `Pairing`

The optimal ate pairing of BLS12-381: `e(P, Q) = conj(Miller(|x|, Q', P))^((p^12 - 1) / r)`.

- `x = -0xd201000000010000` is the BLS parameter, which is negative.
- `P` is in `G1`, and `Q` is in `G2`.
- `Q'` is the untwisted image of `Q` on `E` over `Fp12`.

The Miller loop follows the optimal ate pairing of [the pairing-friendly curves draft][pfc], A.2.

The final exponentiation sends the result to the `r`-th roots of unity in `Fp12`.

The code is generic in the base field, as for `Fp2`.

[pfc]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-pairing-friendly-curves-11#appendix-A.2
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

variable {F : Type} [BaseField F]

/-! ## Miller loop

The loop keeps the point `T` on the twist, in Jacobian coordinates over `Fp2`.

So it divides nothing.
-/

-- The untwist sends `(x, y)` to `(x w^(-2), y w^(-3))`.
--
-- A line through untwisted points, at `P = (xp, yp)`, is this:
--
-- `(yp - y w^(-3)) - λ w^(-1) (xp - x w^(-2))`.
--
-- Here `λ` is the slope on the twist.
--
-- The line function of Appendix A of the draft returns the negation of this line.
--
-- The loop multiplies each line by `w^3` and by a denominator in `Fp2`.
--
-- The line becomes `(λ x - y) - λ xp w^2 + yp w^3`, with three coefficients in `Fp2`.
--
-- The factor is `c w^3`, with `c` in `Fp2`.
--
-- The final exponentiation sends it to 1 when `c` is not zero.
/-- The element `c0 + c2 w^2 + c3 w^3` of `Fp12`. -/
def lineValue (c0 c2 c3 : Fp2 F) : Fp12 F :=
  ⟨⟨c0, c2, Fp2.zero⟩, ⟨Fp2.zero, c3, Fp2.zero⟩⟩

/-- The product of `f` with the line value of `c0`, `c2` and `c3`.

The line has three nonzero coefficients of six, so the product takes 13 products in `Fp2`.

The full product takes 18. -/
def Fp12.mulLine (f : Fp12 F) (c0 c2 c3 : Fp2 F) : Fp12 F :=
  -- The line is `l0 + l1 w`, with `l0 = c0 + c2 v` and `l1 = c3 v`.
  let t0 := f.c0.mulBy01 c0 c2
  let t1 := f.c1.mulBy1 c3
  -- The product of `Fp12`: `f0 l0 + v f1 l1`, and `(f0 + f1)(l0 + l1) - f0 l0 - f1 l1`.
  ⟨t0 + t1.mulByV, (f.c0 + f.c1).mulBy01 c0 (c2 + c3) - t0 - t1⟩

/-- Doubling step: `(T, f) ↦ (2T, f l)`, with `l` the tangent at `T`, at `(xp, yp)`.

The loop squares `f` once per bit, before the steps of all its pairs.

The line is the line derived above the line value, times `c w^3`.

Here `c = 2 Y Z^3` for `T = (X, Y, Z)`. -/
def millerDouble (T : G2 F) (xp yp : F) (f : Fp12 F) : G2 F × Fp12 F :=
  let xx := FieldOps.square T.x
  let zz := FieldOps.square T.z
  let yy := FieldOps.square T.y
  -- The line function, case `Q_1 = Q_2`: `l := (3 * x_1^2) / (2 * y_1)`, on `E`.
  --
  -- On the twist, `x_1 = X / Z^2`, `y_1 = Y / Z^3`, and the slope is `lambda = 3 X^2 / (2 Y Z)`.
  --
  -- The line `lambda x_1 - y_1 - lambda xp w^2 + yp w^3`, times `2 Y Z^3` gives these coefficients.
  --
  -- The products by 3 and 2 are sums, which are cheaper than a product.
  let xx3 := xx + xx + xx
  let c0 := xx3 * T.x - (yy + yy)
  -- `xp` and `yp` lie in the base field, so their products take two products of it, not four.
  let c2 := -(xx3 * zz).mulFp xp
  let c3 := ((T.y + T.y) * (zz * T.z)).mulFp yp
  -- A.2: `f := f^2 * g` and `T := T + T`, with `g` the tangent line at `T`, evaluated at `P`.
  --
  -- The square `f^2` is taken by the loop.
  (T.double, f.mulLine c0 c2 c3)

/-- Addition step: `(T, f) ↦ (T + Q, f l)`, with `l` the line through `T` and `Q = (xq, yq)`.

The line is the line derived above the line value, times `c w^3`.

Here `c = D` for the `D` below.

The loop never adds `T = ±Q` on points of order `r`, so the draft's other cases never arise. -/
def millerAdd (T : G2 F) (xq yq : Fp2 F) (xp yp : F) (f : Fp12 F) : G2 F × Fp12 F :=
  let zz := FieldOps.square T.z
  -- The line function, last case: `l := (y_2 - y_1) / (x_2 - x_1)`, on `E`.
  --
  -- On the twist, `x_1 = X / Z^2`, `y_1 = Y / Z^3`, and the slope is `lambda = N / D`.
  let n := yq * zz * T.z - T.y
  let d := (xq * zz - T.x) * T.z
  -- The line is written through `Q` rather than through `T`, so `Z` is not divided.
  --
  -- The line `lambda xq - yq - lambda xp w^2 + yp w^3`, times `D` gives these coefficients.
  let c0 := n * xq - d * yq
  let c2 := -n.mulFp xp
  let c3 := d.mulFp yp
  -- A.2: `f := f * g` and `T := T + Q`, with `g` the line through `T` and `Q`, evaluated at `P`.
  (G2.add T ⟨xq, yq, Fp2.one⟩, f.mulLine c0 c2 c3)

/-- A pair of the Miller loop: `Q = (xq, yq)` on the twist, `P = (xp, yp)`, and the point `T`. -/
structure MillerState (F : Type) [BaseField F] where
  /-- The affine point `Q` of the twist. -/
  q : Fp2 F × Fp2 F
  /-- The affine point `P` of `G1`. -/
  p : F × F
  /-- The running point `T`, which the loop keeps a multiple of `Q`. -/
  t : G2 F

/-- One bit of the loop for each pair, after the square of `f`.

Each pair doubles its `T` and multiplies `f` by the tangent.

When `add` holds, it then adds `Q` and multiplies `f` by the chord. -/
def millerLines (add : Bool) : List (MillerState F) → Fp12 F → List (MillerState F) × Fp12 F
  | [], f => ([], f)
  | x :: xs, f =>
    let (t, f) := millerDouble x.t x.p.1 x.p.2 f
    let (t, f) := if add then millerAdd t x.q.1 x.q.2 x.p.1 x.p.2 f else (t, f)
    let (xs, f) := millerLines add xs f
    (⟨x.q, x.p, t⟩ :: xs, f)

/-- Walk bits `n - 1` down to `0` of `s`, for all pairs at once.

At each bit it squares `f` once, then doubles each `T`, and adds its `Q` if the bit is set. -/
def millerSteps (s : Nat) : Nat → List (MillerState F) → Fp12 F → Fp12 F
  | 0, _, f => f
  | n + 1, xs, f =>
    -- A.2: the loop runs `i` from `L - 1` down to 0; here `i = n`.
    --
    -- A.2: `f := f^2`.
    --
    -- Here one square serves all pairs, since `(f g)^2 = f^2 g^2`.
    --
    -- A.2: the addition step runs when `c_i = 1`, with `c_i` the bit `n` of `s`.
    let (xs, f) := millerLines ((s >>> n) &&& 1 = 1) xs f.square
    millerSteps s n xs f

/-- The product of the Miller loops of `s` for the pairs `(Q, P)` of affine points.

The loops share their squares, so the product costs one square of `Fp12` per bit.

The initial `T = Q` and `f = 1` consume the leading bit of `s`.

So the steps start one bit below it.

`Nat.log2 0 = 0`, so `s = 0` takes no steps. -/
def millerLoopAll (s : Nat) (pairs : List ((Fp2 F × Fp2 F) × (F × F))) : Fp12 F :=
  -- A.2: `f := 1` and `T := Q`, then the loop from `L - 1`, with `L` the top bit index of `s`.
  millerSteps s s.log2 (pairs.map fun qp => ⟨qp.1, qp.2, ⟨qp.1.1, qp.1.2, Fp2.one⟩⟩) Fp12.one

/-- The Miller loop of `s`, for the affine points `Q = (xq, yq)` of the twist and `P = (xp, yp)`. -/
def millerLoop (s : Nat) (q : Fp2 F × Fp2 F) (p : F × F) : Fp12 F :=
  millerLoopAll s [(q, p)]

/-! ## Final exponentiation -/

/-- The exponent `(p^12 − 1) / r`. -/
def finalExpExponent : Nat :=
  (Fp.modulus ^ 12 - 1) / Fr.modulus

/-- The easy part of the final exponentiation: `f^((p^6 - 1)(p^2 + 1))`.

It follows [Hayashida, Hayasaka and Teruya][hht], §5, "BLS family with k = 12".

For a nonzero input, it outputs an element of the cyclotomic subgroup.

[hht]: https://eprint.iacr.org/2020/875
-/
def finalExpEasy (f : Fp12 F) : Fp12 F :=
  -- §5: `(p^12 - 1) / r = (p^6 - 1)(p^2 + 1) * Phi_12(p) / r`, with `Phi_12(p) = p^4 - p^2 + 1`.
  --
  -- The factor `p^6 - 1`: in this tower `f^(p^6)` is the conjugate of `f`, so one inversion.
  let t := f.conjugate * f.inverse
  -- The factor `p^2 + 1`: two Frobenius maps and one product.
  t.frobenius.frobenius * t

/-- The power of `a` by `(x + p)(x^2 + p^2 - 1)`, for `a` zero or in the cyclotomic subgroup.

Here `x = -|x|` is the BLS parameter.

On the cyclotomic subgroup the power by `-n` is the conjugate of the power by `n`.

So it needs only powers by `|x|`, Frobenius maps and conjugates. -/
def finalExpTail (a : Fp12 F) : Fp12 F :=
  -- `b = a^(x + p)`, which is `a^p * conj(a^|x|)`.
  let b := a.frobenius * (a.compressedPow blsX).conjugate
  -- `b^(x^2 + p^2 - 1)`, which is `(b^|x|)^|x| * b^(p^2) * conj(b)`.
  (b.compressedPow blsX).compressedPow blsX * b.frobenius.frobenius * b.conjugate

/-- Raise `f` to `(p^12 − 1) / r`, by [Hayashida, Hayasaka and Teruya][hht], §5.

[hht]: https://eprint.iacr.org/2020/875
-/
def finalExponentiation (f : Fp12 F) : Fp12 F :=
  -- Their `x` is the BLS parameter, here `−|x|`.
  --
  -- The hard part squares with the cyclotomic formula, which also maps zero to zero.
  let m := finalExpEasy f
  -- §5 (k = 12), by Theorem 4: `3 Phi_12(p) / r = (x - 1)^2 (x + p)(x^2 + p^2 - 1) + 3`.
  --
  -- With `x = -|x|`, the hard part is `h = ((|x| + 1)^2 / 3)(p - |x|)(|x|^2 + p^2 - 1) + 1`.
  --
  -- `a = m^((x - 1)^2 / 3)`, which is `m^((|x| + 1)^2 / 3)`, since `3` divides `|x| + 1`.
  --
  -- The powers by `|x|` and `|x| + 1`, with 6 and 7 set bits, square on four coefficients only.
  --
  -- `(|x| + 1) / 3` has 28 set bits, too many to decompress each power, so it squares in full.
  let a := (m.cyclotomicPow ((blsX + 1) / 3)).compressedPow (blsX + 1)
  -- `m^h = a^((x + p)(x^2 + p^2 - 1)) * m`, the `+ 1` of `h`.
  finalExpTail a * m

/-- Raise `f` to `3 (p^12 − 1) / r`, the cube of its final exponentiation.

The final exponentiation outputs zero or an `r`-th root of unity, and `r` is prime to 3.

So the cube is 1 exactly when the final exponentiation is 1.

It avoids the power by `(|x| + 1) / 3`, which has 28 set bits. -/
def finalExponentiationCube (f : Fp12 F) : Fp12 F :=
  let m := finalExpEasy f
  -- [Hayashida, Hayasaka and Teruya](https://eprint.iacr.org/2020/875), §5, Theorem 4:
  --
  -- `3 Phi_12(p) / r = (x - 1)^2 (x + p)(x^2 + p^2 - 1) + 3`.
  --
  -- `a = m^((x - 1)^2)`, which is `m^((|x| + 1)^2)`, with no division by 3.
  --
  -- Both powers by `|x| + 1` have 7 set bits, so both square on four coefficients only.
  let a := (m.compressedPow (blsX + 1)).compressedPow (blsX + 1)
  -- The power by `3 Phi_12(p) / r` is `a^((x + p)(x^2 + p^2 - 1)) * m^3`, the `+ 3` above.
  finalExpTail a * (m.cyclotomicSquare * m)

/-! ## The pairing -/

/-- The factor that one pair adds to the product of the pairing check.

It is the Miller loop of the pair, conjugated because the BLS parameter `x` is negative.

A pair with a point at infinity adds no factor, since its pairing is 1. -/
def pairFactor (pq : G1 F × G2 F) : Option (Fp12 F) :=
  if pq.1.isInfinity || pq.2.isInfinity then none
  -- For the negative `x`, A.2 starts with `T := -T` and subtracts `Q` on each digit `-1`.
  --
  -- Here the loop adds `Q` on the bits of `|x|`, and the conjugate stands for the inverse.
  --
  -- [Vercauteren](https://eprint.iacr.org/2008/096), §2.3: `f_{s,Q} = 1/(f_{-s,Q} v_{[s]Q})`.
  --
  -- The final exponentiation removes `v`, and maps the conjugate and the inverse to one value.
  else some (millerLoop blsX pq.2.toAffine pq.1.toAffine).conjugate

/-- The pairing `e(P, Q)`, an element of `Fp12`.

It is the final exponentiation of the factor of the pair.

A point at infinity gives 1. -/
def pairing (P : G1 F) (Q : G2 F) : Fp12 F :=
  match pairFactor (P, Q) with
  | none => Fp12.one
  -- A.2: `f := f^{(p^k - 1) / r}`.
  | some f => finalExponentiation f

/-- Returns `true` iff `∏ e(P_i, Q_i) = 1`.

One Miller loop runs over the pairs without a point at infinity.

A pair with a point at infinity adds no factor.

Then the cube of the final exponentiation applies to the conjugate of its product. -/
def pairingCheck (pairs : Array (G1 F × G2 F)) : Bool :=
  -- The conjugate of the product is the product of the factors of the pairs.
  let finite := pairs.toList.filterMap fun pq =>
    if pq.1.isInfinity || pq.2.isInfinity then none else some (pq.2.toAffine, pq.1.toAffine)
  -- The cube is 1 exactly when the final exponentiation is 1, since 3 is prime to `r`.
  (finalExponentiationCube (millerLoopAll blsX finite).conjugate).isOne

end EthLib.Cryptography.Bls
