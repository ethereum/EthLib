module

public import EthLib.Base.Nat
public import EthLib.Cryptography.Hash.Hmac

/-!
# HKDF-SHA-256

HKDF over HMAC-SHA-256, [RFC 5869 §2](https://www.rfc-editor.org/rfc/rfc5869#section-2).

The input keying material and the pseudorandom key are secret.

EthLib makes no constant-time claim for them (SOUNDNESS.md A3).
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Hkdf

open EthLib.Cryptography.Hash.Hmac

/-- The output length `HashLen` of RFC 5869 §2.2 for HMAC-SHA-256, in bytes.

It is the 256-bit digest of SHA-256, FIPS 180-4 §1, Figure 1. -/
def HASH_LEN : Nat := Sha256.DIGEST_SIZE_BYTES

/-- Every way HKDF-Expand can reject its input, RFC 5869 §2.3. -/
inductive HkdfError where
  /-- The pseudorandom key was shorter than `HashLen` bytes. -/
  | keyTooShort (size : Nat)
  /-- The requested output was longer than `255 * HashLen` bytes. -/
  | outputTooLong (length : Nat)
deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def HkdfError.code : HkdfError → UInt32
  | .keyTooShort _ => 1
  | .outputTooLong _ => 2

/--
HKDF-Extract, RFC 5869 §2.2: the pseudorandom key `HMAC-Hash(salt, IKM)`.

RFC 5869 sets an absent salt to `HashLen` zero bytes.

HMAC pads its key with zero bytes, so an empty salt gives the same key.

The input keying material is secret, and this function makes no constant-time claim.
-/
def extract (salt ikm : ByteArray) : ByteArray :=
  -- `PRK = HMAC-Hash(salt, IKM)`.
  hmacSha256Bytes salt ikm

/--
The blocks `T(i)` to `T(i + count - 1)` of RFC 5869 §2.3, concatenated.
-/
def expandBlocks (prk info previous : ByteArray) (i : Nat) : (count : Nat) → ByteArray
  | 0 => ByteArray.empty
  | count + 1 =>
    -- `T(i) = HMAC-Hash(PRK, T(i-1) | info | i)`, with the counter as a single octet.
    let t := hmacSha256Bytes prk (previous ++ info ++ ⟨#[UInt8.ofNat i]⟩)
    -- `T = T(1) | T(2) | ...`.
    t ++ expandBlocks prk info t (i + 1) count

/--
HKDF-Expand, RFC 5869 §2.3: the first `length` bytes of `T(1) | T(2) | ...`.

It rejects a key shorter than `HashLen` bytes, and an output longer than `255 * HashLen` bytes.

The pseudorandom key is secret, and this function makes no constant-time claim.
-/
def expand (prk info : ByteArray) (length : Nat) : Except HkdfError ByteArray :=
  -- The inputs: `PRK` of at least `HashLen` octets, and `L <= 255*HashLen`.
  if prk.size < HASH_LEN then .error (.keyTooShort prk.size)
  else if 255 * HASH_LEN < length then .error (.outputTooLong length)
  else
    -- `N = ceil(L/HashLen)`.
    let count := length.ceilDiv HASH_LEN
    -- `T(0)` is the empty string, and `OKM` is the first `L` octets of `T`.
    .ok ((expandBlocks prk info ByteArray.empty 1 count).extract 0 length)

/-- The blocks of the expansion are 32 bytes each. -/
theorem expandBlocks_size (prk info previous : ByteArray) (i count : Nat) :
    (expandBlocks prk info previous i count).size = HASH_LEN * count := by
  induction count generalizing previous i with
  | zero => rfl
  | succ count ih =>
    have hmacSha256Bytes_size (key message : ByteArray) : (hmacSha256Bytes key message).size = 32 :=
      (hmacSha256 key message).size_toArray
    simp only [expandBlocks, ByteArray.size_append, hmacSha256Bytes_size, ih, HASH_LEN,
      Sha256.DIGEST_SIZE_BYTES]
    omega

/-- A successful expansion has exactly the requested length. -/
theorem expand_size {prk info okm : ByteArray} {length : Nat}
    (h : expand prk info length = .ok okm) : okm.size = length := by
  unfold expand at h
  by_cases short : prk.size < HASH_LEN
  · simp [short] at h
  by_cases long : 255 * HASH_LEN < length
  · simp [short, long] at h
  simp only [short, long, ite_false] at h
  -- The blocks cover the output, so the extraction keeps the requested length.
  obtain rfl := Except.ok.inj h
  simp only [ByteArray.size_extract, expandBlocks_size, HASH_LEN, Sha256.DIGEST_SIZE_BYTES,
    Nat.ceilDiv]
  omega

/--
HKDF, RFC 5869 §2: extract, then expand.

The input keying material is secret, and this function makes no constant-time claim.
-/
def hkdf (salt ikm info : ByteArray) (length : Nat) : Except HkdfError ByteArray :=
  -- Step 1: Extract (§2.2), then step 2: Expand (§2.3).
  expand (extract salt ikm) info length

end EthLib.Cryptography.Hash.Hkdf
