module

public import EthLib.Base.Nat
public import EthLib.Cryptography.Hash.Hmac
public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes

/-!
# PBKDF2 over HMAC

[RFC 8018 §5.2][pbkdf2] defines the blocks and their iterated exclusive-or sums.

The pseudorandom function is HMAC over a hash.

PBKDF2-HMAC-SHA-256 and PBKDF2-HMAC-SHA-512 are its two instances.

Passwords are secret, and EthLib makes no constant-time claim (SOUNDNESS.md A3).

[pbkdf2]: https://www.rfc-editor.org/rfc/rfc8018#section-5.2
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Pbkdf2

open Hmac (HashFunction)

/-- The output size `hLen` of RFC 8018 §2 for HMAC-SHA-256, in bytes.

It is the 256-bit digest of SHA-256, FIPS 180-4 §1, Figure 1. -/
def HASH_LEN : Nat := Sha256.DIGEST_SIZE_BYTES

/-- The largest output for a function of `hLen` bytes: `(2^32 - 1) * hLen`, RFC 8018 §5.2 step 1. -/
def maxLength (hLen : Nat) : Nat := (2 ^ 32 - 1) * hLen

/-- The largest output of PBKDF2-HMAC-SHA-256, `(2^32 - 1) * hLen` of RFC 8018 §5.2 step 1. -/
def MAX_LENGTH : Nat := maxLength HASH_LEN

/-- Every way PBKDF2 can reject its input, RFC 8018 §5.2. -/
inductive Pbkdf2Error where
  /-- The iteration count was zero, but RFC 8018 §5.2 takes a positive integer. -/
  | zeroIterations
  /-- The requested length was zero, but RFC 8018 §5.2 takes a positive integer. -/
  | emptyOutput
  /-- The output was longer than `(2^32 - 1) * hLen` bytes, step 1. -/
  | outputTooLong (length : Nat)
  /-- An HMAC input was longer than the hash admits, FIPS 180-4 §1. -/
  | inputTooLong
deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def Pbkdf2Error.code : Pbkdf2Error → UInt32
  | .zeroIterations => 1
  | .emptyOutput => 2
  | .outputTooLong _ => 3
  | .inputTooLong => 4

/-- The pseudorandom function of RFC 8018 §5.2, HMAC over `H`, with its output size in the type. -/
def prf (H : HashFunction) (password message : ByteArray) : Vector UInt8 H.digestSize :=
  Hmac.mac H password message

/-- The remaining iterates `U_j`, XORed into the accumulator, RFC 8018 §5.2, step 3. -/
def iterate (H : HashFunction) (password : ByteArray) :
    Nat → Vector UInt8 H.digestSize → Vector UInt8 H.digestSize → Vector UInt8 H.digestSize
  | 0, _, acc => acc
  | count + 1, previous, acc =>
    -- `U_j = PRF (P, U_{j-1})`, XORed into `U_1 \xor ... \xor U_{j-1}`.
    let next := prf H password ⟨previous.toArray⟩
    iterate H password count next (Base.xorBytes acc next)

/-- Block `F(P, S, c, i)`, with the four-byte big-endian index of RFC 8018 §5.2, step 3.

A derivation has a positive iteration count, and zero iterations give the block of one. -/
def block (H : HashFunction) (password salt : ByteArray) (iterations : Nat) (index : UInt32) :
    Vector UInt8 H.digestSize :=
  -- `U_1 = PRF (P, S || INT (i))`, with `INT (i)` four octets, most significant first.
  let first := prf H password (salt ++ ⟨(Base.ByteOrder.toBE 4 index.toNat).toArray⟩)
  -- `F (P, S, c, i) = U_1 \xor U_2 \xor ... \xor U_c`.
  iterate H password (iterations - 1) first first

/-- Concatenate the requested blocks, RFC 8018 §5.2, steps 3 and 4. -/
def blocks (H : HashFunction) (password salt : ByteArray) (iterations : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | count + 1, index, out =>
    -- Step 3: `T_i = F (P, S, c, i)`.
    let next := block H password salt iterations (UInt32.ofNat index)
    -- Step 4: `T_1 || T_2 || ...`.
    blocks H password salt iterations count (index + 1) (out ++ ⟨next.toArray⟩)

/-- PBKDF2 with HMAC over `H`, RFC 8018 §5.2, with the output length in bytes.

Its time grows with the iteration count times the blocks of `hLen` bytes of the output.

The output can be very large, so a caller must bound both first (SOUNDNESS.md D1). -/
def derive (H : HashFunction) (password salt : ByteArray) (iterations length : Nat) :
    Except Pbkdf2Error ByteArray :=
  -- The inputs: `c` and `dkLen` are positive integers.
  if iterations = 0 then .error .zeroIterations
  else if length = 0 then .error .emptyOutput
  -- Step 1: if `dkLen > (2^32 - 1) * hLen`, output "derived key too long".
  else if maxLength H.digestSize < length then .error (.outputTooLong length)
  -- Not a step of §5.2: the hash admits fewer bytes than its bound (FIPS 180-4 §1).
  --
  -- The bound covers HMAC's first inner input, a block of `B` bytes, the salt and the index.
  --
  -- Every other input of the hash is a block and an output, which the hash admits.
  else if H.inputBound ≤ password.size ∨ H.inputBound ≤ H.blockSize + salt.size + 4 then
    .error .inputTooLong
  else
    -- Step 2: `l = CEIL (dkLen / hLen)`.
    let count := length.ceilDiv H.digestSize
    -- Steps 3 to 5: `DK = T_1 || T_2 || ... || T_l<0..r-1>`.
    --
    -- Taking the first `dkLen` octets replaces `r = dkLen - (l - 1) * hLen`.
    .ok ((blocks H password salt iterations count 1 ByteArray.empty).extract 0 length)

/-- PBKDF2-HMAC-SHA-256, RFC 8018 §5.2, with the output length in bytes.

Its time grows with the iteration count times the 32-byte blocks of the output.

The output can reach 128 GiB, so a caller must bound both first (SOUNDNESS.md D1). -/
def pbkdf2Sha256 (password salt : ByteArray) (iterations length : Nat) :
    Except Pbkdf2Error ByteArray :=
  derive Hmac.SHA256 password salt iterations length

/-- PBKDF2-HMAC-SHA-512, RFC 8018 §5.2, with the output length in bytes.

Its time grows with the iteration count times the 64-byte blocks of the output.

The output can reach 256 GiB, so a caller must bound both first (SOUNDNESS.md D1). -/
def pbkdf2Sha512 (password salt : ByteArray) (iterations length : Nat) :
    Except Pbkdf2Error ByteArray :=
  derive Hmac.SHA512 password salt iterations length

end EthLib.Cryptography.Hash.Pbkdf2
