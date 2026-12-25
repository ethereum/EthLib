module

public import EthLib.Base.Base64
public import EthLib.Base.ListChain
public import EthLib.Serialization.Rlp.Codec

/-!
# `Networking.Enr.Record`

Ethereum Node Records, in their RLP and text encodings.

The sources are §Motivation, §Specification, §RLP Encoding and §Text Encoding of [EIP-778][eip-778].

A record is a signed list of key and value pairs that says how to reach a node.

[eip-778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md
-/

@[expose] public section

namespace EthLib.Networking.Enr

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The largest size of an encoded record, in bytes.

It is the maximum encoded size of 300 bytes of [EIP-778, §RLP Encoding][rlp].

[rlp]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md#rlp-encoding -/
def MAX_RECORD_SIZE : Nat := 300

/-- A node record: the signature, the sequence number and the key and value pairs.

The identity scheme defines the signature, so its size is not fixed here.

A node increases the sequence number when the record changes. -/
structure Enr where
  /-- The signature of the content, made by the identity scheme. -/
  signature : ByteArray
  /-- The sequence number, a 64-bit unsigned integer. -/
  seq : UInt64
  /-- The key and value pairs, in record order. -/
  pairs : List (ByteArray × Item)
  deriving DecidableEq

/-- Why a record was refused. -/
inductive EnrError where
  /-- The encoded record has `size` bytes, more than 300. -/
  | tooLarge (size : Nat)
  /-- The bytes are not the RLP encoding of one item. -/
  | rlp (e : RlpError)
  /-- The item is a byte string, not a list. -/
  | notAList
  /-- The list has no signature or no sequence number: it holds only `count` items. -/
  | tooFewItems (count : Nat)
  /-- The signature is a list, not a byte string. -/
  | signatureNotBytes
  /-- The sequence number is not an RLP scalar below `2^64`. -/
  | invalidSeq (e : RlpError)
  /-- A key is a list, not a byte string. -/
  | keyNotBytes
  /-- The last key has no value. -/
  | missingValue
  /-- A key follows a key equal to it. -/
  | repeatedKey (key : ByteArray)
  /-- A key follows a larger key. -/
  | unsortedKeys (key next : ByteArray)
  /-- The text does not start with `enr:`. -/
  | missingPrefix
  /-- The text after `enr:` is not base64.

  Its positions count the characters of the whole text, `enr:` included. -/
  | base64 (e : Base64.Base64Error)
  /-- The record has no `id` pair, which names its identity scheme. -/
  | missingId
  /-- The identity scheme is not `v4`.

  The field holds the value of the `id` pair, which is a list when it is not a byte string. -/
  | unknownScheme (scheme : Item)
  /-- The `secp256k1` value is missing, or it is not a compressed point of the curve. -/
  | invalidPublicKey
  /-- The signature could not be made.

  This happens for the private key zero, and with negligible probability when no nonce is usable. -/
  | signing
  /-- The value of an address key is not a byte string of the size of its address.

  An IPv4 address has 4 bytes, and an IPv6 address 16. -/
  | invalidAddress (key : ByteArray) (value : Item)
  /-- The value of a port key is not a port.

  A port is a big-endian integer below `2^16`, with no leading zero byte. -/
  | invalidPort (key : ByteArray) (value : Item)
  /-- The sequence number is `2^64 - 1`, so an update cannot increase it. -/
  | seqExhausted
  deriving DecidableEq

/-- The key `id`, in ASCII, from the key table of [EIP-778, §Specification][eip778].

[eip778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md#specification -/
def KEY_ID : ByteArray := ⟨#[0x69, 0x64]⟩

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def EnrError.code : EnrError → UInt32
  | .tooLarge _ => 1
  | .rlp _ => 2
  | .notAList => 3
  | .tooFewItems _ => 4
  | .signatureNotBytes => 5
  | .invalidSeq _ => 6
  | .keyNotBytes => 7
  | .missingValue => 8
  | .repeatedKey _ => 9
  | .unsortedKeys .. => 10
  | .missingPrefix => 11
  | .base64 _ => 12
  | .missingId => 13
  | .unknownScheme _ => 14
  | .invalidPublicKey => 15
  | .signing => 16
  | .invalidAddress .. => 17
  | .invalidPort .. => 18
  | .seqExhausted => 19

/-- Whether the key `a` comes before the key `b`, in lexicographic byte order. -/
def keyLt (a b : ByteArray) : Prop := a.data.toList < b.data.toList

instance (a b : ByteArray) : Decidable (keyLt a b) :=
  inferInstanceAs (Decidable (a.data.toList < b.data.toList))

/-- Whether the record `a` is newer than the record `b`: its sequence number is larger.

The answer means something only for two records of one node. -/
def Enr.newerThan (a b : Enr) : Prop :=
  -- EIP-778, §Motivation: "other nodes should be able to determine which record is newer".
  --
  -- EIP-778, §Specification: nodes "should increase the number whenever the record changes".
  b.seq < a.seq

instance (a b : Enr) : Decidable (a.newerThan b) :=
  inferInstanceAs (Decidable (b.seq < a.seq))

/-- The value of the pair with the key `key`, if the record has one. -/
def Enr.get (r : Enr) (key : ByteArray) : Option Item :=
  (r.pairs.find? (·.1 = key)).map (·.2)

/-- The pairs as RLP items: each key, then its value. -/
def flatten : List (ByteArray × Item) → List Item
  | [] => []
  -- The remainder of the record is `k, v, ...`: each key, then its value.
  | (key, value) :: rest => .bytes key :: value :: flatten rest

/-- The content that the identity scheme signs: the RLP list `[seq, k1, v1, ...]`. -/
def Enr.content (r : Enr) : Item :=
  -- RLP Encoding: `content = [seq, k, v, ...]`.
  .list (Codec.toItem r.seq :: flatten r.pairs)

/-- The RLP encoding of a record, `[signature, seq, k1, v1, ...]`.

It does not check the size or the order of the keys. -/
def Enr.encode (r : Enr) : Except RlpError ByteArray :=
  -- RLP Encoding: `record = [signature, seq, k, v, ...]`.
  Serialization.Rlp.encode (.list (.bytes r.signature :: Codec.toItem r.seq :: flatten r.pairs))

/-- The pairs of the items after the sequence number, two items each. -/
def readPairs : List Item → Except EnrError (List (ByteArray × Item))
  | [] => return []
  -- A key is a byte sequence, and its value is any RLP item.
  | .bytes key :: value :: rest => return (key, value) :: (← readPairs rest)
  -- A list in the place of a key is no byte sequence.
  | .list _ :: _ :: _ => throw .keyNotBytes
  -- A last key without a value makes no pair.
  | [_] => throw .missingValue

/-- Succeeds when each key comes before the next, so the keys are sorted and unique. -/
def checkKeys (pairs : List (ByteArray × Item)) : Except EnrError Unit :=
  -- EIP-778: the key/value pairs must be sorted by key and must be unique.
  --
  -- The EIP does not name the order, so EthLib takes the lexicographic byte order.
  --
  -- Each key strictly below the next gives both rules at once.
  match findChainBreak? (fun p q => keyLt p.1 q.1) pairs with
  | some (_, p, q) =>
    -- EIP-778: any key may be present only once.
    if p.1 = q.1 then throw (.repeatedKey q.1)
    -- A larger key before a smaller one breaks the order.
    else throw (.unsortedKeys p.1 q.1)
  -- No pair is out of order, so the keys pass.
  | none => return ()

/-- The record that `bytes` encodes.

It fails on more than 300 bytes, and on bytes that are not one RLP item.

It fails on keys that do not strictly increase, and on a record without the key `id`.

It does not check the signature, which is the work of the identity scheme. -/
def decode (bytes : ByteArray) : Except EnrError Enr := do
  -- RLP Encoding: the maximum encoded size is 300 bytes.
  --
  -- Implementations should reject larger records, and EthLib rejects them.
  if MAX_RECORD_SIZE < bytes.size then throw (.tooLarge bytes.size)
  -- RLP Encoding: the record is one RLP item, and the RLP decoder accepts only canonical bytes.
  let item ← (Serialization.Rlp.decode bytes).mapError .rlp
  match item with
  -- `record = [signature, seq, k, v, ...]`, with the signature a byte string.
  | .list (.bytes signature :: seqItem :: rest) =>
    -- `seq` is a 64-bit unsigned integer, and EthLib reads it as an RLP scalar below 2^64.
    let seq ← (Codec.ofItem seqItem : Except RlpError UInt64).mapError .invalidSeq
    -- The remainder of the record consists of key/value pairs.
    let pairs ← readPairs rest
    -- The pairs must be sorted by key and must be unique.
    checkKeys pairs
    -- All keys except `id` are optional, so a record without `id` is refused.
    unless pairs.any (·.1 = KEY_ID) do throw .missingId
    -- The signature is left to the identity scheme, which validates it.
    return { signature, seq, pairs }
  -- A list in the place of the signature is no signature.
  | .list (.list _ :: _ :: _) => throw .signatureNotBytes
  -- The signature and `seq` must both be present.
  | .list items => throw (.tooFewItems items.length)
  -- A record is an RLP list, never a byte string.
  | .bytes _ => throw .notAList

/-- The record that an RLP item holds, as the decoder reads the bytes of the item.

A message of node discovery carries a record as such an item. -/
def ofItem (item : Item) : Except EnrError Enr := do
  -- Not in EIP-778: EthLib encodes the item again, so every check of the decoder applies to it.
  decode (← (Serialization.Rlp.encode item).mapError .rlp)

/-- The prefix of the text form, `enr:`, from [EIP-778, §Text Encoding][text].

[text]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md#text-encoding -/
def TEXT_PREFIX : List Char := ['e', 'n', 'r', ':']

/-- The text form of a record: `enr:`, then the base64 of its RLP encoding. -/
def Enr.toText (r : Enr) : Except RlpError String := do
  -- Text Encoding: the base64 encoding of the RLP representation, prefixed by `enr:`.
  --
  -- Implementations should use the URL-safe base64 alphabet and omit padding, and EthLib does.
  return String.ofList TEXT_PREFIX ++ Base64.encode (← r.encode)

/-- The record of a text form.

It fails unless the text is `enr:`, then the base64 of bytes that the decoder accepts. -/
def fromText (text : String) : Except EnrError Enr :=
  match text.toList with
  -- Text Encoding: the text starts with `enr:`.
  | 'e' :: 'n' :: 'r' :: ':' :: rest => do
    -- The rest is base64, which EthLib reads only in the URL-safe alphabet and without padding.
    --
    -- The EIP says implementations should use that form, and EthLib reads no other.
    --
    -- So `=`, `+` and `/` fail.
    let bytes ← (Base64.decodeList TEXT_PREFIX.length rest).mapError .base64
    -- Those bytes are the RLP representation, which the decoder reads with all its checks.
    decode ⟨bytes.toArray⟩
  -- A text without the prefix `enr:` is no record.
  | _ => throw .missingPrefix

end EthLib.Networking.Enr
