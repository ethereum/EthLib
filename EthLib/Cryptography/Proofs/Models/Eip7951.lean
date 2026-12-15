module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod

/-!
# P256VERIFY as EIP-7951 writes it

The model follows the Specification of [EIP-7951][eip7951].

It writes the curve parameters, the input of 160 bytes, the five checks and the algorithm.

The curve is the elliptic curve of Mathlib over `ZMod p`, and its group law is Mathlib's.

The model imports nothing from the implementation.

It takes the primality of `p` as a hypothesis, its one fact from outside.

[eip7951]: https://github.com/ethereum/EIPs/blob/b55cdb0ee78a696327cf76d1c5cf8088d73499ca/EIPS/eip-7951.md#specification
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Eip7951

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## Curve Parameters -/

/-- The base field modulus `p`, EIP-7951, Curve Parameters. -/
def p : ℕ := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- The curve coefficient `a`, EIP-7951, Curve Parameters. -/
def a : ℕ := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc

/-- The curve coefficient `b`, EIP-7951, Curve Parameters. -/
def b : ℕ := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- The abscissa `Gx` of the base point, EIP-7951, Curve Parameters. -/
def Gx : ℕ := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- The ordinate `Gy` of the base point, EIP-7951, Curve Parameters. -/
def Gy : ℕ := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- The subgroup order `n`, EIP-7951, Curve Parameters. -/
def n : ℕ := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- The curve `y^2 = x^3 + a x + b` over `ZMod p`, EIP-7951, Curve Parameters. -/
def curve : WeierstrassCurve.Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- The address of the precompile, EIP-7951, Specification. -/
def address : ℕ := 0x100

/-- The gas of every call, EIP-7951, Gas Schedule. -/
def gasCost : ℕ := 6900

/-! ## Input -/

/-- The integer that octets encode, most significant first.

EIP-7951, Field Elements Encoding and Encoding of Scalars. -/
def beNum (octets : List UInt8) : ℕ :=
  octets.foldl (fun acc octet => 256 * acc + octet.toNat) 0

/-- The output for a valid signature: `1` as 32 octets, EIP-7951, Output. -/
def valid : List UInt8 := List.replicate 31 0 ++ [1]

open Classical in
/-- The group element of `(x, y)` when it is a nonsingular point of the curve.

The value `0` for any other pair is the model's choice.

The checks of the algorithm rule it out for the public key, since the curve is nonsingular.

The model proves neither that fact nor that the base point is on the curve; the link does. -/
noncomputable def point (x y : ZMod p) : curve.Point :=
  if h : curve.Nonsingular x y then .some x y h else 0

/-- The last steps of the algorithm, on `R'` and `r`, EIP-7951, Signature Verification Algorithm.

`R'` at infinity fails, and else `r' = R'.x` is compared with `r` mod `n`. -/
def finish (R' : curve.Point) (r : ℕ) : List UInt8 :=
  match R' with
  -- A point at infinity fails.
  | 0 => []
  -- Else `r' = R'.x`, the integer below `p`, passes when it is congruent to `r` mod `n`.
  | .some x _ _ => if x.val % n = r % n then valid else []

open Classical in
/-- P256VERIFY on its input, EIP-7951, Signature Verification Algorithm.

It returns `1` as 32 octets for a valid signature, and the empty output otherwise.

It takes the primality of `p`, which makes `ZMod p` a field and the points of the curve a group. -/
noncomputable def verify (prime : Nat.Prime p) (input : List UInt8) : List UInt8 :=
  haveI : Fact (Nat.Prime p) := ⟨prime⟩
  -- Input: `h`, `r`, `s`, `qx` and `qy`, 32 octets each.
  let h := beNum (input.take 32)
  let r := beNum ((input.drop 32).take 32)
  let s := beNum ((input.drop 64).take 32)
  let qx := beNum ((input.drop 96).take 32)
  let qy := beNum ((input.drop 128).take 32)
  -- An input of another length than 160 bytes fails.
  if input.length ≠ 160 then [] else
  -- An `r` or `s` outside `(0, n)` fails.
  if ¬(0 < r ∧ r < n ∧ 0 < s ∧ s < n) then [] else
  -- A coordinate `qx` or `qy` at `p` or above fails.
  if ¬(qx < p ∧ qy < p) then [] else
  -- A public key off the curve fails.
  if ((qy : ZMod p) ^ 2 ≠ (qx : ZMod p) ^ 3 + (a : ZMod p) * qx + b) then [] else
  -- The public key `(0, 0)` fails.
  if qx = 0 ∧ qy = 0 then [] else
  -- `s1 = s^(-1) (mod n)`
  let s1 := ((s : ZMod n)⁻¹).val
  -- `R' = (h * s1) * G + (r * s1) * (qx, qy)`, then the last steps.
  finish ((h * s1) • point Gx Gy + (r * s1) • point qx qy) r

/-- The call with `gas`: it fails below the gas cost, and else returns the output of the algorithm.

The failure, written `none`, is the rule of every precompile; EIP-7951 does not state it. -/
noncomputable def call (prime : Nat.Prime p) (input : List UInt8) (gas : ℕ) :
    Option (List UInt8) :=
  -- The gas check does not read the input, as EIP-7951 requires in Gas Burning on Error.
  if gas < gasCost then none else some (verify prime input)

end EthLib.Cryptography.Models.Eip7951
