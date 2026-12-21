module

public import EthLib.Cryptography.Aes.Ctr
public import EthLib.Cryptography.Hash.ConcatKdf
public import EthLib.Cryptography.Hash.Hmac
public import EthLib.Cryptography.Secp256k1.Ecdh

/-!
# `Networking.Rlpx.Ecies`

The ECIES encryption of RLPx, from the section "ECIES Encryption" of [`rlpx.md`][rlpx].

[rlpx]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#ecies-encryption

A ciphertext of the message `m` is `R || iv || c || d`.

`R` has 65 bytes, `iv` 16, `d` 32, and `c` as many as `m`.

The sender picks a random key `r` and a random `iv`.

Here the caller passes both, so encryption is a function of its arguments.

The private keys are secret, and EthLib makes no constant-time claim (SOUNDNESS.md A3).
-/

@[expose] public section

namespace EthLib.Networking.Rlpx.Ecies

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1

/-- The size of `R`, a public key in the uncompressed form of SEC 1 v2 §2.3.3. -/
def EPHEMERAL_KEY_SIZE : Nat := 65

/-- The size of `iv`, one AES block.

[§ECIES Encryption][ecies] uses AES-128 in CTR mode and gives `iv` no length.

The `iv` is the first counter block of SP 800-38A §6.5.

An AES block is 16 bytes, by FIPS 197 §3.1.

[ecies]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#ecies-encryption -/
def IV_SIZE : Nat := 16

/-- The size of the tag `d`, one HMAC-SHA-256 output.

The MAC of [§ECIES Encryption][ecies] is HMAC with SHA-256, whose output is 32 bytes.

[ecies]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#ecies-encryption -/
def TAG_SIZE : Nat := 32

/-- The bytes that a ciphertext adds to its message: `R`, `iv` and `d`. -/
def OVERHEAD : Nat := EPHEMERAL_KEY_SIZE + IV_SIZE + TAG_SIZE

/-- Every way ECIES can reject its input. -/
inductive EciesError where
  /-- The ciphertext had `size` bytes, fewer than `R`, `iv` and `d` need. -/
  | tooShort (size : Nat)
  /-- `R` was not a public key in the uncompressed form. -/
  | invalidEphemeralKey (error : Secp256k1Error)
  /-- The key agreement failed, because a key was zero or not on the curve. -/
  | keyAgreement (error : Secp256k1Error)
  /-- The key derivation failed. -/
  | keyDerivation (error : Hash.ConcatKdf.ConcatKdfError)
  /-- The tag `d` did not match the tag of `iv || c || s`. -/
  | tagMismatch
deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def EciesError.code : EciesError → UInt32
  | .tooShort _ => 1
  | .invalidEphemeralKey _ => 2
  | .keyAgreement _ => 3
  | .keyDerivation _ => 4
  | .tagMismatch => 5

/--
The keys `k_E || k_M = KDF(S, 32)` of the shared secret `S`.

`k_E` is the first 16 bytes, an AES-128 key, and `k_M` is the last 16 bytes.

The KDF of SP 800-56A takes no other input here, so its `FixedInfo` is empty.
-/
def deriveKeys (secret : Vector UInt8 32) : Except EciesError (Aes.Key .aes128 × ByteArray) := do
  -- `k_E || k_M = KDF(S, 32)`.
  let keys ← (Hash.ConcatKdf.concatKdf ⟨secret.toArray⟩ .empty 32).mapError .keyDerivation
  -- The output has 32 bytes, so the default byte is never read.
  return (Vector.ofFn fun i => keys.data.getD i.val 0, keys.extract 16 32)

/--
The encryption `c = AES(k_E, iv, m)`: AES-128 in counter mode, from the counter block `iv`.

The counter is the whole block, so the increment is modulo `2^128`.
-/
def cipher (encKey : Aes.Key .aes128) (iv : Aes.Block) (data : ByteArray) : ByteArray :=
  -- `AES(k, iv, m)`: the AES-128 encryption function in CTR mode.
  Aes.ctr (Aes.ciph .aes128 encKey) 128 iv data

/--
The tag `d = MAC(sha256(k_M), iv || c || s)`, with HMAC-SHA-256 as the MAC.

The shared data `s` is the `AUTHDATA` of the section "Notation" of `rlpx.md`.

It is authenticated, but it is not part of the ciphertext.
-/
def tag (macKey : ByteArray) (iv : Aes.Block) (c sharedMac : ByteArray) : ByteArray :=
  -- `d = MAC(sha256(k_M), iv || c || s)`, and `MAC(k, m)` is HMAC with SHA-256.
  --
  -- The section "ECIES Encryption" writes `s` as the `AUTHDATA` of `ecies.encrypt`.
  --
  -- The handshake passes `auth-size` and `ack-size` as `AUTHDATA`, so the tag covers `s`.
  --
  -- It is written last, after `iv || c`, just before the tag is computed.
  Hash.Hmac.hmacSha256Bytes (Hash.Sha256.hash macKey) (⟨iv.toArray⟩ ++ c ++ sharedMac)

/--
The ciphertext `R || iv || c || d` of `m` to the public key `recipient`.

The shared secret `S` is the `x` of `r K_B`, and `R = r G`.

A zero `r` gives no shared secret, so it is an error.
-/
def encrypt (recipient : Point) (ephemeral : Fn) (iv : Aes.Block) (sharedMac m : ByteArray) :
    Except EciesError ByteArray := do
  -- `S = P_x`, where `(P_x, P_y) = r * K_B`.
  let secret ← (ecdh ephemeral recipient).mapError .keyAgreement
  -- `k_E || k_M = KDF(S, 32)`.
  let (encKey, macKey) ← deriveKeys secret
  -- `c = AES(k_E, iv, m)`.
  let c := cipher encKey iv m
  -- Alice sends `R || iv || c || d`, with `R = r * G` and the tag `d` of `iv || c` and `s`.
  return (Point.mul ephemeral Point.generator).encodeUncompressed ++ ⟨iv.toArray⟩ ++ c ++
    tag macKey iv c sharedMac

/--
The message of the ciphertext `R || iv || c || d`, under the private key `key`.

The shared secret `S` is the `x` of `k_B R`.

The tag is checked before the message is decrypted.
-/
def decrypt (key : Fn) (sharedMac ciphertext : ByteArray) : Except EciesError ByteArray :=
  let bytes := ciphertext.data.toList
  -- A ciphertext shorter than `R`, `iv` and `d` is rejected; the source states no such check.
  if h : bytes.length < OVERHEAD then .error (.tooShort ciphertext.size)
  else do
    -- `R` is the first 65 bytes of `R || iv || c || d`.
    let ephemeral ← (Point.decode ⟨(bytes.take EPHEMERAL_KEY_SIZE).toArray⟩).mapError
      .invalidEphemeralKey
    -- `S = P_x`, where `(P_x, P_y) = k_B * R`.
    let secret ← (ecdh key ephemeral).mapError .keyAgreement
    -- `k_E || k_M = KDF(S, 32)`.
    let (encKey, macKey) ← deriveKeys secret
    -- `iv` and `c` follow `R`, and `d` is the last 32 bytes.
    let iv : Aes.Block :=
      ⟨((bytes.drop EPHEMERAL_KEY_SIZE).take IV_SIZE).toArray, by
        simp [OVERHEAD, EPHEMERAL_KEY_SIZE, IV_SIZE, TAG_SIZE] at h ⊢; omega⟩
    let c : ByteArray :=
      ⟨((bytes.drop (EPHEMERAL_KEY_SIZE + IV_SIZE)).take (bytes.length - OVERHEAD)).toArray⟩
    -- Bob checks whether `d = MAC(sha256(k_M), iv || c || s)`.
    if bytes.drop (bytes.length - TAG_SIZE) = (tag macKey iv c sharedMac).data.toList then
      -- `m = AES(k_E, iv, c)`: CTR mode decrypts with the encryption function.
      .ok (cipher encKey iv c)
    else .error .tagMismatch

end EthLib.Networking.Rlpx.Ecies
