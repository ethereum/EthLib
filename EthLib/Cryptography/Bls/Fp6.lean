module

public import EthLib.Cryptography.Bls.Fp2

/-!
# `Fp6`

The cubic extension `Fp6 = Fp2[v] / (v^3 - ξ)`, with `ξ = 1 + i` in `Fp2`.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

/-- An element of `Fp6`, written `c0 + c1·v + c2·v^2` with `v^3 = 1 + i`.

The base field is `Fp` unless stated.

The code is generic in the base field, as for `Fp2`. -/
structure Fp6 (F : Type := Fp) where
  c0 : Fp2 F
  c1 : Fp2 F
  c2 : Fp2 F
deriving Inhabited, BEq, Repr

namespace Fp6

variable {F : Type} [BaseField F]

@[inline] def zero : Fp6 F := { c0 := Fp2.zero, c1 := Fp2.zero, c2 := Fp2.zero }
@[inline] def one  : Fp6 F := { c0 := Fp2.one, c1 := Fp2.zero, c2 := Fp2.zero }
@[inline] def v    : Fp6 F := { c0 := Fp2.zero, c1 := Fp2.one, c2 := Fp2.zero }

@[inline] def ofFp2 (x : Fp2 F) : Fp6 F := { c0 := x, c1 := Fp2.zero, c2 := Fp2.zero }

@[inline] def add (a b : Fp6 F) : Fp6 F :=
  { c0 := a.c0 + b.c0, c1 := a.c1 + b.c1, c2 := a.c2 + b.c2 }
@[inline] def sub (a b : Fp6 F) : Fp6 F :=
  { c0 := a.c0 - b.c0, c1 := a.c1 - b.c1, c2 := a.c2 - b.c2 }
@[inline] def neg (a : Fp6 F)   : Fp6 F := { c0 := -a.c0, c1 := -a.c1, c2 := -a.c2 }

/-- The product, by the Karatsuba method of [Devegili et al.][dev], §4, with `β = 1 + i`.

It equals the schoolbook product, reduced with `v^3 = ξ`:

- `c0 = a0 b0 + ξ (a1 b2 + a2 b1)`.
- `c1 = a0 b1 + a1 b0 + ξ a2 b2`.
- `c2 = a0 b2 + a1 b1 + a2 b0`.

[dev]: https://eprint.iacr.org/2006/471
-/
def mul (a b : Fp6 F) : Fp6 F :=
  -- §4: `v0 = a0 b0`, `v1 = a1 b1`, `v2 = a2 b2`.
  let t0 := a.c0 * b.c0
  let t1 := a.c1 * b.c1
  let t2 := a.c2 * b.c2
  -- §4: `c0 = v0 + β((a1 + a2)(b1 + b2) - v1 - v2)`.
  let c0 := ((a.c1 + a.c2) * (b.c1 + b.c2) - t1 - t2).mulByOnePlusI + t0
  -- §4: `c1 = (a0 + a1)(b0 + b1) - v0 - v1 + β v2`.
  let c1 := (a.c0 + a.c1) * (b.c0 + b.c1) - t0 - t1 + t2.mulByOnePlusI
  -- §4: `c2 = (a0 + a2)(b0 + b2) - v0 + v1 - v2`.
  let c2 := (a.c0 + a.c2) * (b.c0 + b.c2) - t0 - t2 + t1
  { c0, c1, c2 }

instance : Add (Fp6 F) := ⟨add⟩
instance : Sub (Fp6 F) := ⟨sub⟩
instance : Mul (Fp6 F) := ⟨mul⟩
instance : Neg (Fp6 F) := ⟨neg⟩

@[inline] def beq (a b : Fp6 F) : Bool :=
  a.c0.beq b.c0 && a.c1.beq b.c1 && a.c2.beq b.c2
@[inline] def isZero (a : Fp6 F) : Bool :=
  a.c0.isZero && a.c1.isZero && a.c2.isZero

/-- Multiplication by `v` (cyclic shift + ξ-twist). -/
@[inline] def mulByV (a : Fp6 F) : Fp6 F :=
  -- (c0 + c1·v + c2·v^2) · v = c0·v + c1·v^2 + c2·v^3 = ξ·c2 + c0·v + c1·v^2
  { c0 := a.c2.mulByOnePlusI, c1 := a.c0, c2 := a.c1 }

/-- The product with `b0 + b1 v`, an element with no `v^2` term.

It is the product, with five products in `Fp2` in place of six. -/
@[inline] def mulBy01 (a : Fp6 F) (b0 b1 : Fp2 F) : Fp6 F :=
  let t0 := a.c0 * b0
  let t1 := a.c1 * b1
  -- `c0 = a0 b0 + ξ a2 b1`, since `b2 = 0`.
  let c0 := (a.c2 * b1).mulByOnePlusI + t0
  -- `c1 = a0 b1 + a1 b0`, by one Karatsuba product.
  let c1 := (a.c0 + a.c1) * (b0 + b1) - t0 - t1
  -- `c2 = a1 b1 + a2 b0`.
  let c2 := a.c2 * b0 + t1
  { c0, c1, c2 }

/-- The product with `b1 v`, with three products in `Fp2`. -/
@[inline] def mulBy1 (a : Fp6 F) (b1 : Fp2 F) : Fp6 F :=
  -- `(a0 + a1 v + a2 v^2) b1 v = ξ a2 b1 + a0 b1 v + a1 b1 v^2`.
  { c0 := (a.c2 * b1).mulByOnePlusI, c1 := a.c0 * b1, c2 := a.c1 * b1 }

/-- Multiplicative inverse via the norm of `Fp6` over `Fp2`.

The caller must pass a nonzero `a`. -/
def inverse (a : Fp6 F) : Fp6 F :=
  let xi := @Fp2.mulByOnePlusI F _
  -- `t = t0 + t1 v + t2 v^2` is the adjugate of `a`: the product `a t` lies in `Fp2`.
  let t0 := a.c0 * a.c0 - xi (a.c1 * a.c2)
  let t1 := xi (a.c2 * a.c2) - a.c0 * a.c1
  let t2 := a.c1 * a.c1 - a.c0 * a.c2
  -- `a t = a0 t0 + ξ (a2 t1 + a1 t2)`, the norm of `a`, so `a^(-1) = t / (a t)`.
  let det := a.c0 * t0 + xi (a.c2 * t1) + xi (a.c1 * t2)
  let invDet := det.inverse
  { c0 := t0 * invDet, c1 := t1 * invDet, c2 := t2 * invDet }

instance : Div (Fp6 F) := ⟨fun a b => a * b.inverse⟩

end Fp6

end EthLib.Cryptography.Bls
