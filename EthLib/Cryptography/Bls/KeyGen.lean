module

public import EthLib.Cryptography.Bls.Signatures
public import EthLib.Cryptography.Hash.Hkdf
public import EthLib.Base.ByteOrder

/-!
# BLS key generation

Key generation of the IRTF BLS signature draft, version 4, §2.3.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-2.3>

The draft loops until the key is not zero, and this module bounds that loop.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Signatures

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Hash

/-- The first salt of key generation, the 20 ASCII bytes `BLS-SIG-KEYGEN-SALT-`.

It is the `salt` of step 1 of KeyGen, BLS signature draft §2.3. -/
def KEYGEN_SALT : ByteArray := String.toUTF8 "BLS-SIG-KEYGEN-SALT-"

/-- The output length `L = ceil((3 * ceil(log2(r))) / 16)` of key generation in bytes.

It is `L` of KeyGen, BLS signature draft §2.3.

`r` has 255 bits, so `L = ceil(765 / 16) = 48`. -/
def KEYGEN_L : Nat := 48

/-- The number of salts that key generation tries before it fails.

An attempt fails only when its output is a multiple of `r`. -/
def KEYGEN_ATTEMPTS : Nat := 16

/-- The attempts of key generation that remain, from the previous salt `salt`.

The key material is secret, and this function does not run in constant time. -/
def keyGenLoop (ikm keyInfo : ByteArray) : (salt : ByteArray) → (attempts : Nat) →
    Except BlsError SecretKey
  -- Not in the draft: a bound on the loop of step 3, so that the recursion terminates.
  | _, 0 => .error .keyGenNoKey
  | salt, attempts + 1 => do
    -- Step 4: `salt = H(salt)`.
    let salt := Sha256.hash salt
    -- Step 5: `PRK = HKDF-Extract(salt, IKM || I2OSP(0, 1))`.
    let prk := Hkdf.extract salt (ikm ++ HashToCurve.i2osp 0 1)
    -- Step 6: `OKM = HKDF-Expand(PRK, key_info || I2OSP(L, 2), L)`.
    --
    -- With `L = 48`, the expansion never fails, so its error is never returned.
    let okm ← (Hkdf.expand prk (keyInfo ++ HashToCurve.i2osp KEYGEN_L 2) KEYGEN_L).mapError
      fun _ => .keyGenHkdf
    -- Step 7: `SK = OS2IP(OKM) mod r`.
    let sk := Fr.ofNat (Base.ByteOrder.ofBE okm.data.toList)
    -- Steps 3 and 8: repeat while `SK = 0`; otherwise the key is `SK`.
    if h : sk = 0 then keyGenLoop ikm keyInfo salt attempts else return ⟨sk, h⟩

/-- Key generation (§2.3): a secret key from at least 32 bytes of input keying material.

It fails on a shorter input, and when every attempt gives a multiple of `r`.

The key material is secret, and this function does not run in constant time. -/
def keyGen (ikm : ByteArray) (keyInfo : ByteArray := ByteArray.empty) :
    Except BlsError SecretKey :=
  -- The input keying material must have at least 32 bytes (§2.3); a shorter one fails.
  if ikm.size < 32 then .error (.keyGenIkmTooShort ikm.size)
  -- Steps 1 and 2: `salt = "BLS-SIG-KEYGEN-SALT-"` and `SK = 0`, so the loop runs once at least.
  else keyGenLoop ikm keyInfo KEYGEN_SALT KEYGEN_ATTEMPTS

end EthLib.Cryptography.Bls.Signatures
