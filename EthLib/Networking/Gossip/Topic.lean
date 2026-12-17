module

public import EthLib.Base.Decimal
public import EthLib.Base.Hex

/-!
# `Networking.Gossip.Topic`

A gossip topic is the string `/eth2/D/N/ssz_snappy`, for a fork digest `D` and a topic name `N`.

Which names a fork uses is not part of this module.
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The number of a gossip subnet. -/
abbrev SubnetID := UInt64

/-- The characters of a fork digest: two lowercase hex digits per byte, high digit first. -/
def forkDigestChars (digest : Vector UInt8 4) : List Char :=
  -- Each byte `x` gives the digits of `x / 16` and `x mod 16`, in `0-9a-f`.
  digest.toList.flatMap Base.byteHexDigits

/-- The topic string of a fork digest and a name.

The fork digest is an input here, since the consensus layer computes it. -/
def topicString (digest : Vector UInt8 4) (name : String) : String :=
  -- The form `/eth2/D/N/ssz_snappy`, with `D` the eight hex digits of the digest.
  --
  -- `D` is the four bytes of the digest in lowercase hex, with no `0x` prefix.
  --
  -- `N` is the name of the topic, and it contains no `/`.
  --
  -- The last part names the encoding of the messages, SSZ compressed with Snappy, the only one.
  "/eth2/" ++ String.ofList (forkDigestChars digest) ++ "/" ++ name ++ "/ssz_snappy"

/-- The name of the topic of one subnet.

The subnet ID is in decimal, with no leading zero. -/
def subnetTopicName (base : String) (subnetId : SubnetID) : String :=
  -- The topic of one subnet is named by a base name, `_` and the subnet ID in decimal.
  base ++ "_" ++ Nat.repr subnetId.toNat

/-- Every way a string can fail to be a topic. -/
inductive TopicError where
  /-- The string does not start with `/eth2/`. -/
  | notEth2
  /-- The fork digest is not eight lowercase hex digits followed by `/`.

  The field holds the nine characters after `/eth2/`, or fewer where the string ends. -/
  | forkDigest (text : String)
  /-- The string does not end with `/ssz_snappy`. -/
  | encoding
  /-- The name `name` contains `/`. -/
  | name (name : String)
  deriving Repr, DecidableEq

/-- The stable code of a topic error, one per constructor, for the C exports.

The codes start at 201, after those of the payload and RPC errors of gossip. -/
def TopicError.code : TopicError → UInt32
  | .notEth2 => 201
  | .forkDigest _ => 202
  | .encoding => 203
  | .name _ => 204

/-- The value of a lowercase hex digit. -/
def hexDigit? (c : Char) : Option Nat :=
  (Base.hexValue? c (upper := false)).map UInt8.toNat

/-- The byte that two lowercase hex digits write, high digit first. -/
def hexByte? (hi lo : Char) : Option UInt8 := do
  return UInt8.ofNat (16 * (← hexDigit? hi) + (← hexDigit? lo))

/-- The fork digest that eight lowercase hex digits write. -/
def parseForkDigest : List Char → Option (Vector UInt8 4)
  | [a, b, c, d, e, f, g, h] => do
    return #v[← hexByte? a b, ← hexByte? c d, ← hexByte? e f, ← hexByte? g h]
  | _ => none

/-- The fork digest and the name of a topic string. -/
def parseTopic (topic : String) : Except TopicError (Vector UInt8 4 × String) := do
  -- The topic starts with `/eth2/`.
  let some rest := List.isPrefixOf? "/eth2/".toList topic.toList | throw .notEth2
  let digestText := String.ofList (rest.take 9)
  -- `D` is eight lowercase hex digits, then `/`.
  let some digest := parseForkDigest (rest.take 8) | throw (.forkDigest digestText)
  let some body := List.isPrefixOf? ['/'] (rest.drop 8) | throw (.forkDigest digestText)
  -- The topic ends with `/ssz_snappy`, the only encoding.
  let some name := List.isSuffixOf? "/ssz_snappy".toList body | throw .encoding
  -- What is left is `N`; no topic name contains `/`, so EthLib rejects one, for a unique split.
  if '/' ∈ name then throw (.name (String.ofList name))
  return (digest, String.ofList name)

/-- The subnet ID that a decimal string writes, in its one form without a leading zero. -/
def parseSubnetId (digits : List Char) : Option SubnetID :=
  -- Accepted only below 2^64 and when the decimal form of the value is the string itself.
  --
  -- That rejects an empty string, a leading zero and a character that is not a digit.
  (Base.parseCanonicalDecimal (2 ^ 64) digits).map Nat.toUInt64

/-- The subnet ID in the name of a subnet topic, given the base name the caller expects. -/
def parseSubnetTopicName (base name : String) : Option SubnetID :=
  -- The name is the base name, then `_`, then the subnet ID in decimal.
  (List.isPrefixOf? (base ++ "_").toList name.toList).bind parseSubnetId

end EthLib.Networking.Gossip
