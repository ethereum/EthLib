module

public import EthLib.Base.Decimal
public import EthLib.Networking.Encoding.ByteReader
public import EthLib.Networking.Encoding.IpAddress
public import EthLib.Networking.Libp2p.PeerId

/-!
# libp2p multiaddrs

A [multiaddr] is a sequence of components, each a protocol of the [protocol table] and its value.

EthLib reads and writes the six protocols of consensus nodes, in binary and in text.

[Addressing in libp2p][addressing] says how libp2p uses them.

[multiaddr]: https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/README.md#specification
[protocol table]: https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/protocols.csv
[addressing]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/addressing/README.md
-/

@[expose] public section

namespace EthLib.Networking.Libp2p.Multiaddr

/-! ## Protocols and components -/

/-- A protocol of the table that EthLib reads and writes. -/
inductive Protocol where
  /-- `ip4`, code 4: an IPv4 address of 32 bits. -/
  | ip4
  /-- `tcp`, code 6: a TCP port of 16 bits. -/
  | tcp
  /-- `udp`, code 273: a UDP port of 16 bits. -/
  | udp
  /-- `ip6`, code 41: an IPv6 address of 128 bits. -/
  | ip6
  /-- `p2p`, code 421: a peer ID, of variable size. -/
  | p2p
  /-- `quic-v1`, code 461: QUIC version 1, with no value. -/
  | quicV1
  deriving DecidableEq, Repr

/-- The protocols, in the order of the table. -/
def Protocol.all : List Protocol := [.ip4, .tcp, .udp, .ip6, .p2p, .quicV1]

/-- The code of a protocol, from the column `code` of [`protocols.csv`][table].

[table]: https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/protocols.csv -/
def Protocol.code : Protocol → Nat
  | .ip4 => 4
  | .tcp => 6
  | .udp => 273
  | .ip6 => 41
  | .p2p => 421
  | .quicV1 => 461

/-- The name of a protocol in text, from the column `name` of [`protocols.csv`][table].

[table]: https://github.com/multiformats/multiaddr/blob/7a0710a4a2a425f9280a148561a3ff5af80aa2f5/protocols.csv -/
def Protocol.name : Protocol → String
  | .ip4 => "ip4"
  | .tcp => "tcp"
  | .udp => "udp"
  | .ip6 => "ip6"
  | .p2p => "p2p"
  | .quicV1 => "quic-v1"

/-- The protocol of a code, if EthLib reads it. -/
def Protocol.ofCode? (code : Nat) : Option Protocol :=
  Protocol.all.find? (·.code = code)

/-- The protocol of a name, if EthLib reads it. -/
def Protocol.ofName? (name : List Char) : Option Protocol :=
  -- The table also names `p2p` as `ipfs`, which addressing says is being removed.
  --
  -- EthLib reads `p2p` only.
  Protocol.all.find? (·.name.toList = name)

/-- A component of a multiaddr: a protocol and its value. -/
inductive Component where
  /-- An IPv4 address, in network byte order. -/
  | ip4 (address : Vector UInt8 4)
  /-- A TCP port. -/
  | tcp (port : UInt16)
  /-- A UDP port. -/
  | udp (port : UInt16)
  /-- An IPv6 address, in network byte order. -/
  | ip6 (address : Vector UInt8 16)
  /-- A peer ID: the bytes of its multihash. -/
  | p2p (id : ByteArray)
  /-- QUIC version 1, over the UDP port before it. -/
  | quicV1
  deriving DecidableEq, Repr

end EthLib.Networking.Libp2p.Multiaddr

namespace EthLib.Networking.Libp2p

/-- A multiaddr: its components, the outermost protocol first. -/
abbrev Multiaddr := List Multiaddr.Component

end EthLib.Networking.Libp2p

namespace EthLib.Networking.Libp2p.Multiaddr

open EthLib.Base
open EthLib.Networking.Encoding
open EthLib.Networking.Encoding.IpAddress

/-- The protocol of a component. -/
def Component.protocol : Component → Protocol
  | .ip4 _ => .ip4
  | .tcp _ => .tcp
  | .udp _ => .udp
  | .ip6 _ => .ip6
  | .p2p _ => .p2p
  | .quicV1 => .quicV1

/-- Whether each peer ID of a multiaddr is one that the multihash reader accepts as itself. -/
def PeerIdsValid (multiaddr : Multiaddr) : Prop :=
  -- Peer-ids: the identity multihash of a key of at most 42 bytes, or a SHA-256 digest of 32 bytes.
  ∀ id, .p2p id ∈ multiaddr → peerIdOfMultihash id.data.toList = .ok id

/-- Why bytes or a text are not a multiaddr. -/
inductive MultiaddrError where
  /-- The input holds no component. -/
  | empty
  /-- A code, or the size of a value, is not an unsigned varint. -/
  | varint (error : Uvarint.UvarintError)
  /-- The code names no protocol that EthLib reads. -/
  | unknownCode (code : Nat)
  /-- A value needs more bytes than the `left` bytes that remain. -/
  | truncated (left : Nat)
  /-- The binary value of a `p2p` component is not a multihash that a peer ID can be. -/
  | peerId (error : PeerIdTextError)
  /-- The text does not start with `/`. -/
  | noLeadingSlash
  /-- The text names no protocol that EthLib reads. -/
  | unknownName (name : String)
  /-- The text ends after the name of a protocol that has a value. -/
  | missingValue (name : String)
  /-- The value of an `ip4` component is not dotted decimal. -/
  | ip4 (text : String)
  /-- The value of an `ip6` component is not an IPv6 address of RFC 4291. -/
  | ip6 (text : String)
  /-- A `tcp` or `udp` value is not a decimal number below 2^16 without a leading zero. -/
  | port (text : String)
  /-- The value of a `p2p` component is not the text of a peer ID. -/
  | peerIdText (error : PeerIdTextError)
  deriving Repr, DecidableEq

/-- The stable code of an error, one per constructor. -/
def MultiaddrError.code : MultiaddrError → UInt32
  | .empty => 1
  | .varint _ => 2
  | .unknownCode _ => 3
  | .truncated _ => 4
  | .peerId _ => 5
  | .noLeadingSlash => 6
  | .unknownName _ => 7
  | .missingValue _ => 8
  | .ip4 _ => 9
  | .ip6 _ => 10
  | .port _ => 11
  | .peerIdText _ => 12

/-! ## Binary form -/

/-- The value of a component in binary. -/
def Component.valueBytes : Component → List UInt8
  -- `ip4` and `ip6`: the address, 4 or 16 bytes.
  | .ip4 address => address.toList
  | .ip6 address => address.toList
  -- `tcp` and `udp`: the port, 2 bytes big-endian.
  | .tcp port | .udp port => (ByteOrder.toBE 2 port.toNat).toList
  -- `p2p`: the size of the peer ID as an unsigned varint, then the peer ID.
  | .p2p id => Uvarint.encode id.size ++ id.data.toList
  -- `quic-v1`: no value.
  | .quicV1 => []

/-- A component in binary: the code of its protocol as an unsigned varint, then its value. -/
def Component.encode (component : Component) : List UInt8 :=
  Uvarint.encode component.protocol.code ++ component.valueBytes

/-- A multiaddr in binary: `(<code uvarint><value bytes>)+`. -/
def encode (multiaddr : Multiaddr) : List UInt8 :=
  multiaddr.flatMap Component.encode

/-- Read an unsigned varint. -/
def readUvarint : ByteReader.Reader MultiaddrError Nat := fun input =>
  (Uvarint.decode input).mapError .varint

/-- Read the value of a protocol in binary. -/
def readValue : Protocol → ByteReader.Reader MultiaddrError Component
  -- `ip4` and `ip6`: 32 and 128 bits.
  | .ip4 => Component.ip4 <$> ByteReader.vector .truncated 4
  | .ip6 => Component.ip6 <$> ByteReader.vector .truncated 16
  -- `tcp` and `udp`: 16 bits, a big-endian port.
  | .tcp => (fun port => .tcp port.toUInt16) <$> ByteReader.uint .truncated 2
  | .udp => (fun port => .udp port.toUInt16) <$> ByteReader.uint .truncated 2
  -- `p2p`: a variable size, an unsigned varint, then that many bytes.
  | .p2p => do
    let size ← readUvarint
    let bytes ← ByteReader.bytes .truncated size
    -- Addressing: the value is the peer ID of a libp2p peer.
    let id ← StateT.lift ((peerIdOfMultihash bytes).mapError .peerId)
    return .p2p id
  -- `quic-v1`: no value.
  | .quicV1 => pure .quicV1

/-- Read one component in binary. -/
def readComponent : ByteReader.Reader MultiaddrError Component := do
  -- The code of the protocol, an unsigned varint.
  let code ← readUvarint
  let some protocol := Protocol.ofCode? code | throw (.unknownCode code)
  readValue protocol

/-- The components of a multiaddr in binary. -/
def decode (bytes : List UInt8) : Except MultiaddrError Multiaddr :=
  -- `(<code uvarint><value bytes>)+`: one component or more.
  if bytes = [] then .error .empty else go bytes.length bytes
where
  /-- Each component takes at least one byte, so a budget of the input length never runs out. -/
  go : Nat → List UInt8 → Except MultiaddrError Multiaddr
    | _, [] => .ok []
    -- Out of fuel: unreachable, since each component takes at least one byte.
    --
    -- So the error is arbitrary.
    | 0, bytes@(_ :: _) => .error (.truncated bytes.length)
    | fuel + 1, bytes@(_ :: _) => do
      let (component, rest) ← readComponent bytes
      return component :: (← go fuel rest)

/-! ## Text form -/

/-- A port in decimal text: at most five digits, without a leading zero, below 2^16. -/
def parsePort (cs : List Char) : Option UInt16 :=
  -- Addressing, TCP and QUIC sections: the port must be a 16-bit unsigned integer.
  --
  -- EthLib reads its decimal form only, so each port has one text.
  --
  -- A text of more than five digits is refused before its value is computed.
  if 5 < cs.length then none else (Base.parseCanonicalDecimal (2 ^ 16) cs).map Nat.toUInt16

/-- The text of the value of a component, if it has one. -/
def Component.valueText : Component → Option (List Char)
  -- `ip4`: dotted decimal, without leading zeros.
  | .ip4 address => some (ipv4Text address)
  -- `ip6`: the form of RFC 5952, lowercase and compressed.
  --
  -- RFC 5952 section 5 covers the text of special addresses.
  --
  -- It recommends the mixed notation when a well-known prefix marks an embedded IPv4 address.
  | .ip6 address => some (ipv6Text true address).toList
  -- `tcp` and `udp`: the port in decimal.
  | .tcp port | .udp port => some (Nat.toDigits 10 port.toNat)
  -- `p2p`: the legacy text of the peer ID, in base58btc, which peer-ids says to display.
  | .p2p id => some (peerIdText id).toList
  -- `quic-v1`: no value.
  | .quicV1 => none

/-- The fields of a component in text: the name of its protocol, then its value if any. -/
def Component.fields (component : Component) : List (List Char) :=
  component.protocol.name.toList :: component.valueText.toList

/-- A multiaddr in text: `(/<name>/<value>)+`, with no value after `quic-v1`. -/
def toText (multiaddr : Multiaddr) : String :=
  String.ofList ((multiaddr.flatMap Component.fields).flatMap ('/' :: ·))

/-- The component of a protocol with a value, from the text of the value. -/
def readValueText (protocol : Protocol) (value : List Char) : Except MultiaddrError Component :=
  match protocol with
  | .ip4 =>
    match parseIpv4 value with
    | some address => .ok (.ip4 address)
    | none => .error (.ip4 (String.ofList value))
  | .ip6 =>
    -- RFC 5952 section 4: implementations must accept any form of RFC 4291.
    match parseIpv6Bytes (String.ofList value) with
    | some address => .ok (.ip6 address)
    | none => .error (.ip6 (String.ofList value))
  | .tcp => match parsePort value with
    | some port => .ok (.tcp port)
    | none => .error (.port (String.ofList value))
  | .udp => match parsePort value with
    | some port => .ok (.udp port)
    | none => .error (.port (String.ofList value))
  | .p2p =>
    -- Peer-ids: implementations must read both the legacy text and the CID text.
    --
    -- The reader refuses a multihash that is no peer ID.
    .p2p <$> (multihashOfText (String.ofList value)).mapError .peerIdText
  -- `quic-v1` has no value, so the caller reads it alone.
  | .quicV1 => .ok .quicV1

/-- The components of the fields of a text, each a name, then its value if it has one. -/
def readFields : List (List Char) → Except MultiaddrError Multiaddr
  | [] => .ok []
  | name :: rest => do
    let some protocol := Protocol.ofName? name | throw (.unknownName (String.ofList name))
    match protocol, rest with
    -- `quic-v1` has no value.
    | .quicV1, rest => return .quicV1 :: (← readFields rest)
    | protocol, value :: rest => return (← readValueText protocol value) :: (← readFields rest)
    | protocol, [] => throw (.missingValue protocol.name)

/-- The components of a multiaddr in text. -/
def fromText (text : String) : Except MultiaddrError Multiaddr :=
  -- `(/<name>/<value>)+`: the text starts with `/`, and its fields are between slashes.
  --
  -- No value that EthLib reads holds a slash, so each field is a name or a value.
  match text.toList.splitOn '/' with
  -- Both `/` and the empty text hold no component.
  | [] :: fields => if fields = [] ∨ fields = [[]] then .error .empty else readFields fields
  | _ => .error .noLeadingSlash

end EthLib.Networking.Libp2p.Multiaddr
