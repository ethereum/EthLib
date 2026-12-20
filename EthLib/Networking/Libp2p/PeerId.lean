module

public import EthLib.Base.ByteOrder
public import EthLib.Networking.Encoding.Multibase
public import EthLib.Networking.Encoding.Multihash
public import EthLib.Serialization.Der
public import EthLib.Cryptography.Hash.Sha256
public import EthLib.Cryptography.Secp256k1.Sign

/-!
# libp2p secp256k1 identity keys

Ethereum's libp2p identity uses the secp256k1 profile of [peer IDs][peerids].

Its peer ID is an identity multihash, so it holds the key itself, and decodes back to it.

It also reads and writes the two text forms of a peer ID.

Message signatures have no transaction sighash byte.

The profile cites BIP 62 for its DER and low-s rules.

They are rules 1 and 5 of the section New rules of [BIP 62][bip62].

[peerids]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/peer-ids/peer-ids.md#secp256k1
[bip62]: https://github.com/bitcoin/bips/blob/24e96e870fffaa257b465ce1f0370c14aac588e8/bip-0062.mediawiki#new-rules
-/

@[expose] public section

namespace EthLib.Networking.Libp2p

open EthLib.Cryptography.Secp256k1
open EthLib.Networking.Encoding
open EthLib.Serialization

/-- A malformed key, peer ID, secret or DER signature, or a failure to sign. -/
inductive IdentityError where
  /-- The bytes are not the canonical protobuf of a compressed point of the curve. -/
  | publicKey
  /-- The bytes do not start with the identity code 0 and the length 37.

  The field holds the first two bytes, or fewer when the input is shorter. -/
  | peerId (header : List UInt8)
  /-- The secret is 0, or, in the exports, its bytes give a value at least the group order. -/
  | privateKey
  /-- The bytes are not a strict DER signature with r in [1, n) and s in [1, n/2]. -/
  | signature
  /-- ECDSA signing failed. -/
  | signing (error : Secp256k1Error)
deriving Repr, DecidableEq

/-- The stable code of an error, one per constructor. -/
def IdentityError.code : IdentityError → UInt32
  | .publicKey => 1
  | .peerId _ => 2
  | .privateKey => 3
  | .signature => 4
  | .signing _ => 5

/-- The deterministic protobuf `PublicKey` of a point, from the section Keys of peer-IDs. -/
def encodePublicKey (point : Point) : ByteArray :=
  -- The fields in tag order, all included, with minimal varints.
  --
  -- 0x08 0x02 is field 1, the key type.
  --
  -- Its value is the key type Secp256k1, 2.
  --
  -- 0x12 0x21 is field 2, the key data, of 33 bytes: the standard Bitcoin EC encoding of the key.
  --
  -- The profile does not say compressed; EthLib takes the 33 compressed bytes of SEC 1 v2 §2.3.3.
  --
  -- The test vector of the public key in the section Keys has that form.
  ⟨#[0x08, 0x02, 0x12, 0x21]⟩ ++ point.encodeCompressed

/-- Accept exactly the canonical secp256k1 protobuf and a usable compressed point. -/
def decodePublicKey (key : ByteArray) : Except IdentityError Point := do
  -- The canonical protobuf has 4 header bytes and 33 key bytes.
  if key.size != 37 then throw .publicKey
  -- The 33 bytes after the header must be a point of the curve, other than infinity.
  let point ← (Point.decode (key.extract 4 37)).mapError fun _ => .publicKey
  -- Encoding is deterministic, so EthLib accepts only the bytes it would write itself.
  --
  -- That rejects another key type, other field encodings and an uncompressed point.
  if encodePublicKey point = key then return point else throw .publicKey

/-- The peer ID of a secp256k1 public key, from the section Peer Ids of peer-IDs.

The key is a point of the curve other than infinity, as every public key is. -/
def peerId (point : Point) : ByteArray :=
  -- Encode the public key as the section Keys describes, in 37 bytes.
  --
  -- 37 is at most 42, so the peer ID is the identity multihash of those bytes: no hashing.
  --
  -- The multihash format is the code byte 0x00, the varint length 0x25, then the bytes.
  ⟨#[0x00, 0x25]⟩ ++ encodePublicKey point

/-- The public key that a secp256k1 peer ID names.

The peer ID must be the binary identity multihash of a canonical 37-byte key protobuf.

Text forms and hashed peer IDs of longer keys are not read. -/
def decodePeerId (id : ByteArray) : Except IdentityError Point :=
  match id.data.toList with
  -- The identity multihash header, code 0x00 and length 37, then the key protobuf.
  | 0x00 :: 0x25 :: key => decodePublicKey ⟨key.toArray⟩
  -- Any other header names another key type, or a key over 42 bytes hashed with SHA-256.
  | bytes => .error (.peerId (bytes.take 2))

/-- Derive and serialize the public key of a secp256k1 secret scalar, which must be nonzero.

The secret key must stay private, and this function makes no constant-time claim. -/
def publicKey (secret : Fn) : Except IdentityError ByteArray :=
  -- A secret of 0 has no public key other than infinity, so it is rejected.
  if secret = 0 then .error .privateKey
  -- The public key `secret * G`, in its protobuf.
  else .ok (encodePublicKey (Point.mul secret .generator))

/-- Decode a strict DER sequence and require the secp256k1 low-s scalar ranges, BIP 62. -/
def decodeSignature (signature : ByteArray) : Except IdentityError (Nat × Nat) :=
  -- BIP 62 rule 1: a strict DER sequence of two positive integers `r` and `s`.
  match Der.decodeEcdsaScalars signature with
  | some (r, s) =>
    -- `r < n`, as ECDSA requires, and BIP 62 rule 5, low `s`: `s <= n / 2`, for the order `n`.
    if r < Fn.modulus ∧ s ≤ Fn.modulus / 2 then .ok (r, s) else .error .signature
  | none => .error .signature

/-- Sign a message with a secret key, from the section Secp256k1 of peer-IDs.

The secret key must stay private, and this function makes no constant-time claim. -/
def sign (secret : Fn) (message : ByteArray) : Except IdentityError ByteArray := do
  -- A secret of 0 is not a key.
  if secret = 0 then throw .privateKey
  -- Hash the message with SHA-256, then sign it with ECDSA, low `s` as BIP 62 asks.
  --
  -- The recovery bit is dropped: the signature is only `(r, s)`.
  let (r, s, _) ← (Ecdsa.sign secret
    (EthLib.Cryptography.Hash.Sha256.hash32 message)).mapError IdentityError.signing
  -- The standard Bitcoin encoding: the DER sequence of `r` and `s`.
  return Der.encodeEcdsaSignature r.val s.val

/-- Check a signature of a message under a key protobuf, from the section Secp256k1 of peer-IDs. -/
def verify (publicKey message signature : ByteArray) : Bool :=
  -- The canonical key protobuf, and the strict DER low-s signature.
  match decodePublicKey publicKey, decodeSignature signature with
  -- ECDSA verification of `(r, s)` on the SHA-256 hash of the message.
  | .ok point, .ok (r, s) =>
    Ecdsa.verify point (EthLib.Cryptography.Hash.Sha256.hash32 message) r s
  -- A malformed key or signature never verifies.
  | _, _ => false

/-! ## Text forms

The two text forms of a peer ID, from its [String representation][text].

The CID form follows the [CID decoding algorithm][cid] and the [multibase table][multibase].

Both forms hold a [multihash][multihash], which the parser checks.

It also checks that the multihash is a [peer ID][peerid].

The codes of the identity and SHA-256 multihashes are from the [multicodec table][codes].

[text]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/peer-ids/peer-ids.md#string-representation
[cid]: https://github.com/multiformats/cid/blob/9eca1c5ba064823a5ddbe13e9925f9b6c9d19c84/README.md#decoding-algorithm
[multibase]: https://github.com/multiformats/multibase/blob/d7406cdea189b82a0b3937f5737b440f5fa92f92/multibase.csv
[multihash]: https://github.com/multiformats/multihash/blob/b43ec1026a610fa87878e53b3daecf3a14b3ef6f/README.md#format
[peerid]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/peer-ids/peer-ids.md#peer-ids
[codes]: https://github.com/multiformats/multicodec/blob/4268a8d991bbbd70abc7a20e90cc183463265931/table.csv
-/

/-- The multicodec `libp2p-key`, 0x72, of a peer ID written as a CID.

It is the `libp2p-key` multicodec (0x72) of [§String representation][text].

[text]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/peer-ids/peer-ids.md#string-representation -/
def libp2pKeyCodec : Nat := 0x72

/-- Why a text is not a peer ID. -/
inductive PeerIdTextError where
  /-- The text is empty, or starts with neither `1`, `Qm` nor a prefix that names an encoding. -/
  | unknownPrefix
  /-- The legacy text, or the text after `z`, has a character outside the base58 alphabet. -/
  | base58 (error : BaseX.BaseXError)
  /-- The text after the multibase prefix `b` or `B` is not base32. -/
  | base32 (error : Base32.Base32Error)
  /-- The CID does not start with two unsigned varints. -/
  | cidVarint (error : Uvarint.UvarintError)
  /-- The CID version is not 1. -/
  | cidVersion (version : Nat)
  /-- The multicodec of the CID is not `libp2p-key`. -/
  | codec (codec : Nat)
  /-- The multihash is not a secp256k1 peer ID. -/
  | peerId (error : IdentityError)
  /-- The prefix names an encoding of the multibase table that EthLib does not read. -/
  | unsupportedMultibase (pre : Char)
  /-- The text after the multibase prefix `f` or `F` is not an even number of hex digits. -/
  | base16
  /-- The text after the multibase prefix `k` or `K` is not base36. -/
  | base36 (error : BaseX.BaseXError)
  /-- The bytes are not a multihash. -/
  | multihash (error : Multihash.MultihashError)
  /-- The text has `length` characters, more than `maxTextLength`. -/
  | tooLong (length : Nat)
  /-- The multihash has the code `code` and a digest of `size` bytes, so it is no peer ID.

  A peer ID is an identity multihash of at most 42 bytes, or a SHA-256 multihash of 32 bytes. -/
  | notPeerIdMultihash (code size : Nat)
  deriving Repr, DecidableEq

/-- The stable code of an error, from 101, one per constructor other than the peer ID error.

An error of the peer ID itself keeps the code of that error, below 101. -/
def PeerIdTextError.code : PeerIdTextError → UInt32
  | .unknownPrefix => 101
  | .base58 _ => 102
  | .base32 _ => 103
  | .cidVarint _ => 104
  | .cidVersion _ => 105
  | .codec _ => 106
  | .peerId e => e.code
  | .unsupportedMultibase _ => 107
  | .base16 => 108
  | .base36 _ => 109
  | .multihash _ => 110
  | .tooLong _ => 111
  | .notPeerIdMultihash _ _ => 112

/-- The error of a peer ID text for an error of its multibase text. -/
def PeerIdTextError.ofMultibase : Multibase.MultibaseError → PeerIdTextError
  | .notMultibase => .unknownPrefix
  | .unsupported pre => .unsupportedMultibase pre
  | .base16 => .base16
  | .base32 e => .base32 e
  | .base36 e => .base36 e
  | .base58 e => .base58 e

/-- The legacy text of a peer ID, which implementations should display. -/
def peerIdText (id : ByteArray) : String :=
  -- The multihash in base58btc, with one `1` for each leading zero byte.
  Base58.encode id

/-- The text of a peer ID as a CIDv1 of multicodec `libp2p-key`, in lowercase base32. -/
def peerIdCidText (id : ByteArray) : String :=
  -- The CID: the version 1 and the multicodec, two unsigned varints, then the multihash.
  let cid := Uvarint.encode 1 ++ Uvarint.encode libp2pKeyCodec ++ id.data.toList
  -- The multibase prefix `b`, then the CID in lowercase base32, RFC 4648 without padding.
  String.ofList (Multibase.encode .base32 cid)

/-- The multihash of a CID text: a CIDv1 of multicodec `libp2p-key`, in a base that EthLib reads. -/
def multihashOfCidText (chars : List Char) : Except PeerIdTextError (List UInt8) := do
  -- The multibase prefix names the base of the rest of the text.
  let cid ← (Multibase.decode chars).mapError PeerIdTextError.ofMultibase
  -- The first varint is the version of the CID, which must be 1.
  --
  -- So a first byte 0x12, of a CIDv0, is refused, as the decoding algorithm requires.
  let (version, rest) ← (Uvarint.decode cid).mapError .cidVarint
  if version ≠ 1 then throw (.cidVersion version)
  -- The second varint is the multicodec, which must be `libp2p-key`.
  let (codec, multihash) ← (Uvarint.decode rest).mapError .cidVarint
  if codec ≠ libp2pKeyCodec then throw (.codec codec)
  -- The rest of the CID is the multihash, which is the peer ID.
  return multihash

/-- Whether a multihash code and digest form a peer ID, from the section Peer Ids of peer-IDs. -/
def isPeerIdMultihash (code : Nat) (digest : List UInt8) : Bool :=
  -- A key of at most 42 bytes is held whole, under the code 0x00 of the identity multihash.
  (code == 0x00 && decide (digest.length ≤ 42)) ||
  -- A longer key is hashed with SHA-256, the code 0x12, whose digest has 32 bytes.
  (code == 0x12 && digest.length == 32)

/-- The peer ID that bytes hold, when they are a multihash that a peer ID can be. -/
def peerIdOfMultihash (bytes : List UInt8) : Except PeerIdTextError ByteArray := do
  -- The bytes must be a code, a digest size and a digest of that size.
  let (code, digest) ← (Multihash.read bytes).mapError .multihash
  -- The multihash must be a peer ID: the identity of a short key, or a SHA-256 digest.
  if !isPeerIdMultihash code digest then throw (.notPeerIdMultihash code digest.length)
  return ⟨bytes.toArray⟩

/-- The most characters of a peer ID text that EthLib reads, with a margin over the longest. -/
def maxTextLength : Nat :=
  -- A peer ID is the identity multihash of a key of at most 42 bytes, or a SHA-256 multihash.
  --
  -- So its multihash has at most 44 bytes, its CID at most 46, and its base16 text 93 characters.
  --
  -- The digits of a big number are read in time quadratic in their count, so the bound caps it.
  128

/-- The multihash that a peer ID text names, in either form, when a peer ID can be it. -/
def multihashOfText (text : String) : Except PeerIdTextError ByteArray := do
  -- A longer text is refused before any digit is read.
  if maxTextLength < text.length then throw (.tooLong text.length)
  let bytes ← match text.toList with
    -- A text that starts with `1` or `Qm` is a multihash in base58btc.
    | '1' :: _ | 'Q' :: 'm' :: _ =>
      (BaseX.decodeList Base58.alphabet 0 text.toList).mapError .base58
    -- Any other text is a CID in multibase, or no peer ID.
    | chars => multihashOfCidText chars
  -- The bytes must be a multihash that a peer ID can be.
  peerIdOfMultihash bytes

/-- The secp256k1 public key that a peer ID text names, in either form. -/
def decodePeerIdText (text : String) : Except PeerIdTextError Point := do
  let id ← multihashOfText text
  (decodePeerId id).mapError .peerId

end EthLib.Networking.Libp2p
