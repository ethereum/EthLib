module

public import EthLib.Cryptography.Bls.Constants
public import EthLib.Cryptography.Bls.Errors
public import EthLib.Cryptography.BaseField
public import EthLib.Cryptography.Montgomery
public import EthLib.Cryptography.SafeGcd
public import EthLib.Cryptography.Word64.Six
public import EthLib.Base.ByteOrder

/-!
# `Fp`

The base field of BLS12-381, the integers mod the prime `p`.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

protected theorem Fp.modulus_pos : 0 < Fp.modulus := by decide

-- Named explicitly, since the anonymous instances of `Fp` and `Fr` would get the same name.
instance Fp.instNeZeroModulus : NeZero Fp.modulus := ⟨by decide⟩

/-- The modulus `p` as six words of 64 bits, the lowest first.

It is not inline, so a product reads its words from memory.

The C compiler then keeps each product by a word of `p` as one wide multiplication. -/
@[noinline] def Fp.pLimbs : Montgomery.Limbs.T 12 :=
  ⟨0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf,
    0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

/-- The words write the modulus. -/
theorem Fp.val_pLimbs : Montgomery.Limbs.val (n := 12) Fp.pLimbs = modulus := by decide

/-- `-p⁻¹ mod 2 ^ 64`.

No standard states it: it is derived from `p`, and a theorem below checks it. -/
@[inline] def Fp.pinvWord : UInt64 := 0x89f3fffcfffcfffd

/-- The Montgomery product `a b 2^(-384) mod p` of `a`, below `p`, and `b`, on six words. -/
def Fp.mulWords (a b : Montgomery.Limbs.T 12) : Montgomery.Limbs.T 12 :=
  Word64.mul6 Fp.pLimbs Fp.pinvWord a b

/-- The sum of `a` and `b`, below `p`, reduced once, on six words. -/
@[irreducible] def Fp.addWords (a b : Montgomery.Limbs.T 12) : Montgomery.Limbs.T 12 :=
  Word64.add6 Fp.pLimbs a b

/-- The difference of `a` and `b`, below `p`, with `p` added on a borrow, on six words. -/
@[irreducible] def Fp.subWords (a b : Montgomery.Limbs.T 12) : Montgomery.Limbs.T 12 :=
  Word64.sub6 Fp.pLimbs a b

open Montgomery SafeGcd in
/-- A candidate for the inverse mod `p` of the integer of the limbs, by the divsteps on words. -/
def Fp.invCandidate (a : Limbs.T 12) : Option (Limbs.T 12) :=
  -- The six words of `p`, with a zero sign word above them.
  let p : Words7 := ⟨Fp.pLimbs.w0, Fp.pLimbs.w1, Fp.pLimbs.w2, Fp.pLimbs.w3, Fp.pLimbs.w4,
    Fp.pLimbs.w5, 0⟩
  -- Theorem 11.2 of Bernstein and Yang bounds the divsteps for `p` below `2^381`.
  --
  -- The bound is `floor((49 * 381 + 57) / 17) = 1101` divsteps.
  --
  -- So 19 jumps of 60 divsteps, 1140 in all, always suffice.
  --
  -- The result lies in `[0, p)`, so its six low words hold it.
  --
  -- The six words of `a` go in with a zero sign word above them.
  Signed.inverse (fun w => ⟨w.w0, w.w1, w.w2, w.w3, w.w4, w.w5⟩) p Fp.pinvWord 19
    ⟨a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, 0⟩

/-- The six words write the modulus. -/
private theorem Fp.val_words6_pLimbs : Word64.Words6.val Fp.pLimbs = modulus := by
  rw [← Montgomery.Limbs.val_words6]
  exact Fp.val_pLimbs

/-- Twice `p` is below `2^384`, as the products and sums on six words need. -/
private theorem Fp.two_mul_lt : 2 * Word64.Words6.val Fp.pLimbs < 2^384 := by decide +kernel

/-- `p (-p⁻¹) = -1` mod `2 ^ 64`, as the product on six words needs. -/
private theorem Fp.pinvWord_spec :
    (Word64.Words6.val Fp.pLimbs * Fp.pinvWord.toNat + 1) % 2^64 = 0 := by
  decide +kernel

open Montgomery in
/-- The product on six words of `a`, below `p`, and `b` is below `p`. -/
theorem Fp.mulWords_lt {a : Limbs.T 12} (b : Limbs.T 12)
    (ha : Limbs.val (n := 12) a < modulus) : Limbs.val (n := 12) (Fp.mulWords a b) < modulus := by
  rw [Fp.mulWords]
  rw [Limbs.val_words6, ← Fp.val_words6_pLimbs] at ha ⊢
  exact (Word64.mul6_spec Fp.two_mul_lt Fp.pinvWord_spec ha b).1

open Montgomery in
/-- The product on six words of `a`, below `p`, and `b`, times `2^384`, is `a b` mod `p`. -/
theorem Fp.mulWords_val {a : Limbs.T 12} (b : Limbs.T 12)
    (ha : Limbs.val (n := 12) a < modulus) :
    2 ^ (32 * 12) * Limbs.val (n := 12) (Fp.mulWords a b) % modulus =
      Limbs.val (n := 12) a * Limbs.val (n := 12) b % modulus := by
  rw [Fp.mulWords]
  rw [Limbs.val_words6, ← Fp.val_words6_pLimbs] at ha
  simp only [Limbs.val_words6]
  rw [← Fp.val_words6_pLimbs, show 32 * 12 = 384 from rfl]
  exact (Word64.mul6_spec Fp.two_mul_lt Fp.pinvWord_spec ha b).2

open Montgomery in
/-- The sum on six words of `a` and `b`, below `p`, is `a + b mod p`. -/
theorem Fp.addWords_val {a b : Limbs.T 12} (ha : Limbs.val (n := 12) a < modulus)
    (hb : Limbs.val (n := 12) b < modulus) :
    Limbs.val (n := 12) (Fp.addWords a b) = (Limbs.val a + Limbs.val b) % modulus := by
  rw [Fp.addWords]
  simp only [Limbs.val_words6] at ha hb ⊢
  rw [← Fp.val_words6_pLimbs] at ha hb ⊢
  exact Word64.add6_spec Fp.two_mul_lt ha hb

open Montgomery in
/-- The difference on six words of `a` and `b`, below `p`, is `a - b mod p`. -/
theorem Fp.subWords_val {a b : Limbs.T 12} (ha : Limbs.val (n := 12) a < modulus)
    (hb : Limbs.val (n := 12) b < modulus) :
    Limbs.val (n := 12) (Fp.subWords a b) = (Limbs.val a + modulus - Limbs.val b) % modulus := by
  rw [Fp.subWords]
  simp only [Limbs.val_words6] at ha hb ⊢
  rw [← Fp.val_words6_pLimbs] at ha hb ⊢
  exact Word64.sub6_spec ha hb

open Montgomery in
/-- The modulus `p` with the constants of its Montgomery arithmetic, on six words.

It is inline, so that the compiler sees its fields as constants at each use. -/
@[inline] def Fp.params : Modulus 12 where
  p := modulus
  pLimbs := Fp.pLimbs
  -- `2^384 mod p` and `2^768 mod p`, derived from `p`; two fields below check them.
  r1 := ⟨0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba, 0x77ce585370525745,
    0x5c071a97a256ec6d, 0x15f65ec3fa80e493⟩
  r2 := ⟨0xf4df1f341c341746, 0x0a76e6a609d104f1, 0x8de5476c4c95b6d5, 0x67eb88a9939d83c0,
    0x9a793e85b519952d, 0x11988fe592cae3aa⟩
  pLimbs_spec := Fp.val_pLimbs
  odd := by decide
  r1_spec := by decide +kernel
  r2_spec := by decide +kernel
  mul := Fp.mulWords
  mul_lt := Fp.mulWords_lt
  mul_val := Fp.mulWords_val
  add := Fp.addWords
  add_val := Fp.addWords_val
  sub := Fp.subWords
  sub_val := Fp.subWords_val
  invCandidate := Fp.invCandidate

/-- An element of the BLS12-381 base field.

An element is held in Montgomery form, as six words of 64 bits.

The words hold `a R mod p` for the element `a`, with `R = 2 ^ 384`.

So a product needs no division by `p`, and an element reads and writes its bytes directly. -/
abbrev Fp := Montgomery Fp.params

namespace Fp

/-- The element that stands for `n mod p`. -/
@[inline] def ofNat (n : Nat) : Fp := Montgomery.ofNat n

/-- The integer below `p` that the element stands for.

Proofs use its lemmas, never its unfolding, which runs a Montgomery reduction. -/
@[inline, irreducible] def val (a : Fp) : Nat := Montgomery.toNat a

@[inline] def zero : Fp := Montgomery.zero
@[inline] def one  : Fp := Montgomery.one

@[inline] def beq (a b : Fp) : Bool := a == b
@[inline] def isZero (a : Fp) : Bool := a == zero

/-- Modular exponentiation.

An exponent below `p` is read as twelve limbs, four bits at a time. -/
@[inline] def powNat (base : Fp) (e : Nat) : Fp :=
  -- The window reads fixed limbs, so it never divides the exponent, a large integer, bit by bit.
  if e < modulus then Montgomery.powLimbs base (Montgomery.Limbs.ofNat e : Montgomery.Limbs.T 12)
  -- Larger exponents keep the square and multiply.
  else Montgomery.pow base e

/-- Multiplicative inverse, by the divsteps of Bernstein and Yang, checked.

The inverse of `0` is `0`. -/
@[inline] def inverse (a : Fp) : Fp := Montgomery.inv a

/-- Field division `a * b⁻¹`. -/
instance : Div Fp := ⟨fun a b => a * b.inverse⟩

open Montgomery in
/-- The exponent `c1 = (p - 3) / 4` of [RFC 9380 Appendix F.2.1.2][ratio], as six 64-bit words.

[ratio]: https://www.rfc-editor.org/rfc/rfc9380#appendix-F.2.1.2
-/
@[inline] def invSqrtExponent : Limbs.T 12 :=
  ⟨0xee7fbfffffffeaaa, 0x07aaffffac54ffff, 0xd9cc34a83dac3d89, 0xd91dd2e13ce144af,
    0x92c6e9ed90d2eb35, 0x0680447a8e5ff9a6⟩

/-- The power `r = a^((p - 3) / 4)`: `a r` is a candidate root, and `a r r^2` is its inverse. -/
@[inline] def invSqrtCandidate (a : Fp) : Fp := Montgomery.powLimbs a invSqrtExponent

/-- The power `a^((p + 1) / 4)` of RFC 9380, Appendix I.1, before checking its square. -/
@[inline] def sqrtCandidate (a : Fp) : Fp :=
  -- The power `(p + 1) / 4` is the power `(p - 3) / 4` times `a`.
  a * invSqrtCandidate a

/-- Square root, valid since `p = 3 mod 4`.

The root it returns is `a ^ ((p + 1) / 4)`.

The power runs four bits of the exponent at a time.

It fails when `a` is not a square. -/
def sqrt (a : Fp) : Except BlsError Fp :=
  -- RFC 9380, Appendix I.1, step 1: the root is `x^c1`, with `c1 = (q + 1) / 4`.
  let cand := sqrtCandidate a
  -- The RFC guarantees the square only for a square `x`, so a power whose square is not `x` fails.
  if (cand * cand).beq a then .ok cand else .error .notASquare

/-- The operations that the extensions and curves of BLS12-381 read from `Fp`. -/
instance : BaseField Fp where
  zero := zero
  one := one
  ofNat := ofNat
  beq := beq
  isZero := isZero
  inverse := inverse
  powNat := powNat
  sqrt a := (Fp.sqrt a).toOption
  invSqrtCandidate := Fp.invSqrtCandidate
  sgn0 a := a.val % 2 == 1

/-- Decode a 48-byte big-endian integer as an element of `Fp`.

It rejects an input of the wrong size, and an integer of at least `p`. -/
def fromBytesBE (b : ByteArray) : Except BlsError Fp :=
  if b.size ≠ 48 then .error .nonCanonicalFieldElement
  else
    match Montgomery.ofBytesBE b 0 with
    | some a => .ok a
    | none => .error .nonCanonicalFieldElement

/-- Encode as 48 big-endian bytes. -/
@[inline] def toBytesBE (a : Fp) : ByteArray := Montgomery.toBytesBE a

end Fp

end EthLib.Cryptography.Bls
