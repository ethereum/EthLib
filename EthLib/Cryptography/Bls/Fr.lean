module

public import EthLib.Cryptography.Bls.Constants
public import EthLib.Cryptography.Bls.Errors
public import EthLib.Cryptography.Montgomery
public import EthLib.Cryptography.SafeGcd
public import EthLib.Cryptography.Word64.Four
public import EthLib.Cryptography.Hash.Sha256
public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes

/-!
# `Fr`

The scalar field of BLS12-381, the integers mod the prime group order `r`.

`r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`.

An element is held in Montgomery form, as four words of 64 bits.

The words hold `a R mod r` for the element `a`, with `R = 2 ^ 256`.

So a product needs no division by `r`, and an element reads and writes its bytes directly.

Scalars and base-field elements have distinct types, so they cannot mix by accident.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

protected theorem Fr.modulus_pos : 0 < Fr.modulus := by decide

instance : NeZero Fr.modulus := ⟨by decide⟩

/-- The subgroup order `r` is `|t|^4 - |t|^2 + 1`, for the BLS parameter `t`. -/
theorem Fr.modulus_eq_blsX : Fr.modulus = blsX ^ 4 - blsX ^ 2 + 1 := by decide

/-- The modulus `r` as four words of 64 bits, the lowest first. -/
-- Not inline, so that a product reads the words of `r` from memory, as for `Fp`.
@[noinline] def Fr.pLimbs : Montgomery.Limbs.T 8 :=
  ⟨0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩

/-- The words write the modulus. -/
theorem Fr.val_pLimbs : Montgomery.Limbs.val (n := 8) Fr.pLimbs = modulus := by decide

/-- `-r⁻¹ mod 2 ^ 64`.

No standard states it: it is derived from `r`, and a theorem below checks it. -/
@[inline] def Fr.pinvWord : UInt64 := 0xfffffffeffffffff

/-- The Montgomery product `a b 2^(-256) mod r` of `a`, below `r`, and `b`, on four words. -/
def Fr.mulWords (a b : Montgomery.Limbs.T 8) : Montgomery.Limbs.T 8 :=
  Word64.mul4 Fr.pLimbs Fr.pinvWord a b

/-- The sum of `a` and `b`, below `r`, reduced once, on four words. -/
@[irreducible] def Fr.addWords (a b : Montgomery.Limbs.T 8) : Montgomery.Limbs.T 8 :=
  Word64.addMod4 Fr.pLimbs a b

/-- The difference of `a` and `b`, below `r`, with `r` added on a borrow, on four words. -/
@[irreducible] def Fr.subWords (a b : Montgomery.Limbs.T 8) : Montgomery.Limbs.T 8 :=
  Word64.subMod4 Fr.pLimbs a b

open Montgomery SafeGcd in
/-- A candidate for the inverse mod `r` of the integer of the limbs, by the divsteps on words. -/
def Fr.invCandidate (a : Limbs.T 8) : Option (Limbs.T 8) :=
  -- Theorem 11.2 of Bernstein and Yang bounds the divsteps for `r` below `2^255`.
  --
  -- The bound is `floor((49 * 255 + 57) / 17) = 738` divsteps.
  --
  -- So 13 jumps of 60 divsteps, 780 in all, always suffice.
  --
  -- The result lies in `[0, r)`, so its four low words hold it.
  Signed.inverse Word64.Raw.fromWords Fr.pLimbs.words Fr.pinvWord 13 a.words

/-- The four words write the modulus. -/
private theorem Fr.val_raw_pLimbs : Word64.Raw.val Fr.pLimbs = modulus := by
  rw [← Montgomery.Limbs.val_raw]
  exact Fr.val_pLimbs

/-- Twice `r` is below `2^256`, as the products and sums on four words need. -/
private theorem Fr.two_mul_lt : 2 * Word64.Raw.val Fr.pLimbs < 2^256 := by
  rw [Fr.val_raw_pLimbs]
  decide

/-- `r (-r⁻¹) = -1` mod `2 ^ 64`, as the product on four words needs. -/
private theorem Fr.pinvWord_spec :
    (Word64.Raw.val Fr.pLimbs * Fr.pinvWord.toNat + 1) % 2^64 = 0 := by
  rw [Fr.val_raw_pLimbs]
  decide +kernel

/-- The product on four words unfolds to the word product. -/
private theorem Fr.mulWords_raw (a b : Montgomery.Limbs.T 8) :
    (Word64.mul4 Fr.pLimbs Fr.pinvWord a b : Word64.Raw) = Fr.mulWords a b := rfl

open Montgomery in
/-- The product on four words of `a`, below `r`, and `b` is below `r`. -/
theorem Fr.mulWords_lt {a : Limbs.T 8} (b : Limbs.T 8)
    (ha : Limbs.val (n := 8) a < modulus) : Limbs.val (n := 8) (Fr.mulWords a b) < modulus := by
  rw [Limbs.val_raw, ← Fr.val_raw_pLimbs] at ha
  have h := (Word64.mul4_spec Fr.two_mul_lt Fr.pinvWord_spec ha b).1
  rw [Fr.val_raw_pLimbs, Fr.mulWords_raw] at h
  exact (Limbs.val_raw _).symm ▸ h

open Montgomery in
/-- The product on four words of `a`, below `r`, and `b`, times `2^256`, is `a b` mod `r`. -/
theorem Fr.mulWords_val {a : Limbs.T 8} (b : Limbs.T 8)
    (ha : Limbs.val (n := 8) a < modulus) :
    2 ^ (32 * 8) * Limbs.val (n := 8) (Fr.mulWords a b) % modulus =
      Limbs.val (n := 8) a * Limbs.val (n := 8) b % modulus := by
  rw [Limbs.val_raw, ← Fr.val_raw_pLimbs] at ha
  have h := (Word64.mul4_spec Fr.two_mul_lt Fr.pinvWord_spec ha b).2
  rw [Fr.val_raw_pLimbs, Fr.mulWords_raw, ← Limbs.val_raw, ← Limbs.val_raw,
    ← Limbs.val_raw] at h
  exact h

-- Proofs about `Fr` use the laws of the word arithmetic, never its unfolding on constants.
attribute [irreducible] Fr.mulWords

open Montgomery in
/-- The sum on four words of `a` and `b`, below `r`, is `a + b mod r`. -/
theorem Fr.addWords_val {a b : Limbs.T 8} (ha : Limbs.val (n := 8) a < modulus)
    (hb : Limbs.val (n := 8) b < modulus) :
    Limbs.val (n := 8) (Fr.addWords a b) = (Limbs.val a + Limbs.val b) % modulus := by
  rw [Fr.addWords]
  simp only [Limbs.val_raw] at ha hb ⊢
  rw [← Fr.val_raw_pLimbs] at ha hb ⊢
  exact Word64.addMod4_spec Fr.two_mul_lt ha hb

open Montgomery in
/-- The difference on four words of `a` and `b`, below `r`, is `a - b mod r`. -/
theorem Fr.subWords_val {a b : Limbs.T 8} (ha : Limbs.val (n := 8) a < modulus)
    (hb : Limbs.val (n := 8) b < modulus) :
    Limbs.val (n := 8) (Fr.subWords a b) = (Limbs.val a + modulus - Limbs.val b) % modulus := by
  rw [Fr.subWords]
  simp only [Limbs.val_raw] at ha hb ⊢
  rw [← Fr.val_raw_pLimbs] at ha hb ⊢
  exact Word64.subMod4_spec ha hb

open Montgomery in
/-- The modulus `r` with the constants of its Montgomery arithmetic, on four words. -/
-- Inline, so that the compiler sees each field at each use, and the words of `r` from memory.
@[inline] def Fr.params : Modulus 8 where
  p := modulus
  pLimbs := Fr.pLimbs
  -- `2^256 mod r` and `2^512 mod r`, derived from `r`; two fields below check them.
  r1 := ⟨0x00000001fffffffe, 0x5884b7fa00034802, 0x998c4fefecbc4ff5, 0x1824b159acc5056f⟩
  r2 := ⟨0xc999e990f3f29c6d, 0x2b6cedcb87925c23, 0x05d314967254398f, 0x0748d9d99f59ff11⟩
  pLimbs_spec := Fr.val_pLimbs
  odd := by decide
  r1_spec := by decide +kernel
  r2_spec := by decide +kernel
  mul := Fr.mulWords
  mul_lt := Fr.mulWords_lt
  mul_val := Fr.mulWords_val
  add := Fr.addWords
  add_val := Fr.addWords_val
  sub := Fr.subWords
  sub_val := Fr.subWords_val
  invCandidate := Fr.invCandidate

/-- An element of the BLS12-381 scalar field. -/
abbrev Fr := Montgomery Fr.params

namespace Fr

/-- The element that stands for `n mod r`. -/
@[inline] def ofNat (n : Nat) : Fr := Montgomery.ofNat n

/-- The integer below `r` that the element stands for.

Proofs use its lemmas, never its unfolding, which runs a Montgomery reduction. -/
@[inline, irreducible] def val (a : Fr) : Nat := Montgomery.toNat a

@[inline] def zero : Fr := Montgomery.zero
@[inline] def one  : Fr := Montgomery.one

@[inline] def beq (a b : Fr) : Bool := a == b
@[inline] def isZero (a : Fr) : Bool := a == zero

/-- Square-and-multiply modular exponentiation. -/
@[inline] def powNat (base : Fr) (e : Nat) : Fr := Montgomery.pow base e

/-- Multiplicative inverse, by the divsteps of Bernstein and Yang, checked.

The inverse of `0` is `0`, not an error.

A caller must check that the argument is nonzero, or say why it is. -/
@[inline] def inverse (a : Fr) : Fr := Montgomery.inv a

/-- Field division `a * b⁻¹`.

The inverse of `0` is `0`, so a division by zero gives `0`, with no error.

A caller must check that the denominator is nonzero, or say why it is.

-/
instance : Div Fr := ⟨fun a b => a * b.inverse⟩

/-- The inverses of `xs`, from a single inversion.

`pre` is the product of the nonzero elements before `xs`.

The result pairs the inverses of `xs` with `pre⁻¹`. -/
def batchInverseAux : Fr → List Fr → List Fr × Fr
  -- On the empty list, the result is the empty list and `pre⁻¹`.
  | pre, [] => ([], pre.inverse)
  | pre, x :: xs =>
    -- A zero is skipped and maps to zero, as the inverse maps it.
    if x.isZero then
      let (inverses, s) := batchInverseAux pre xs
      (zero :: inverses, s)
    else
      -- On `x :: t`, the recursion on `t` with `pre * x` gives the inverses of `t`.
      --
      -- It also gives `s = (pre * x)⁻¹`.
      --
      -- Then `x⁻¹ = pre * s` and `pre⁻¹ = s * x`.
      let (inverses, s) := batchInverseAux (pre * x) xs
      (pre * s :: inverses, s * x)

/-- The inverse of every element of `xs`, equal to `xs.map inverse`.

It is Montgomery's simultaneous inversion.

It takes one inversion in total, and three multiplications per element.

One inversion costs about 380 multiplications.

See Montgomery, "Speeding the Pollard and elliptic curve methods of factorization".

It appeared in Mathematics of Computation 48 (1987). -/
def batchInverse (xs : Array Fr) : Array Fr :=
  (batchInverseAux one xs.toList).1.toArray

/-- `a ^ b` raises `a` to `b.val`, treating the exponent as an integer. -/
instance : HPow Fr Fr Fr := ⟨fun a b => powNat a b.val⟩

/-- Decode a 32-byte big-endian integer as an element of `Fr`.

It rejects an integer of at least `r`.

The bytes go straight into limbs, with no integer between. -/
def fromBytesBE (b : Vector UInt8 32) : Except BlsError Fr :=
  -- A vector always has 32 bytes, so this branch is never taken.
  --
  -- The test keeps the kernel from unfolding the limb decoder on bytes it does not know.
  if (Base.bytesOfVector b).size ≠ 32 then .error .nonCanonicalFieldElement
  else
    match Montgomery.ofBytesBE (Base.bytesOfVector b) 0 with
    | some a => .ok a
    | none => .error .nonCanonicalFieldElement

/-- Encode as 32 big-endian bytes. -/
@[inline] def toBytesBE (a : Fr) : ByteArray := Montgomery.toBytesBE a

/-- Hash the data, and convert the digest to an element of `Fr`.

The element is `SHA-256(data) mod r`, with the digest read as a big-endian integer.

The output is not uniform over `Fr`.
-/
def hashToBlsField (data : ByteArray) : Fr :=
  -- The digest `d = SHA-256(data)`.
  let hashedData := Hash.sha256 data
  -- The element is `d mod r`, with the 32 bytes of `d` read as a big-endian integer.
  Fr.ofNat (Base.ByteOrder.ofBE hashedData.data.toList)

end Fr

end EthLib.Cryptography.Bls
