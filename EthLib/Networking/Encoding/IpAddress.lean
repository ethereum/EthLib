module

public import EthLib.Base.Decimal
public import EthLib.Base.Hex

/-!
# `Networking.Encoding.IpAddress`

The text forms of IPv4 and IPv6 addresses.

IPv6 text is read in the forms of [RFC 4291] section 2.2, with an IPv4 tail in dotted decimal.

It is written in the form of [RFC 5952] section 4.

A caller may ask for the mixed notation of section 5 for an IPv4-mapped address.

IPv4 text is dotted decimal, four numbers from 0 to 255 without a leading zero.

[RFC 4291]: https://www.rfc-editor.org/rfc/rfc4291#section-2.2
[RFC 5952]: https://www.rfc-editor.org/rfc/rfc5952
-/

@[expose] public section

namespace EthLib.Networking.Encoding.IpAddress

/-! ## IPv4 text -/

/-- A decimal number from 0 to 255 without a leading zero, by RFC 3986 section 3.2.2. -/
def parseDecOctet (cs : List Char) : Option Nat :=
  -- dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35.
  --
  -- EthLib reads the same set as the decimal form without a leading zero of a number below 256.
  Base.parseCanonicalDecimal 256 cs

/-- An IPv4 address in dotted decimal, as its four bytes. -/
def parseIpv4 (cs : List Char) : Option (Vector UInt8 4) :=
  -- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet.
  match cs.splitOn '.' with
  | [a, b, c, d] => do
    let a ← parseDecOctet a
    let b ← parseDecOctet b
    let c ← parseDecOctet c
    let d ← parseDecOctet d
    return #v[a.toUInt8, b.toUInt8, c.toUInt8, d.toUInt8]
  | _ => none

/-- An IPv4 address in dotted decimal: each byte in decimal without a leading zero. -/
def ipv4Text (address : Vector UInt8 4) : List Char :=
  ['.'].intercalate (address.toList.map fun byte => Nat.toDigits 10 byte.toNat)

/-! ## IPv6 text -/

/-- A group of one to four hexadecimal digits, by RFC 4291 section 2.2. -/
def parseHexGroup (cs : List Char) : Option UInt16 :=
  -- Each x is one to four hexadecimal digits of a 16-bit piece.
  if cs = [] ∨ 4 < cs.length then none
  else (cs.foldlM (fun acc c => (acc * 16 + ·.toNat) <$> Base.hexValue? c) 0).map Nat.toUInt16

/-- An IPv4 address in dotted decimal, as the two groups that it fills. -/
def parseIpv4Groups (cs : List Char) : Option (List UInt16) := do
  let a ← parseIpv4 cs
  -- RFC 4291 section 2.2, form 3: the four 8-bit pieces fill the two low-order 16-bit pieces.
  return [(a[0].toNat * 256 + a[1].toNat).toUInt16, (a[2].toNat * 256 + a[3].toNat).toUInt16]

/-- A field between colons, which may be an IPv4 address when it ends the address. -/
def parseField (last : Bool) (cs : List Char) : Option (List UInt16) :=
  -- Only the last field may be d.d.d.d, in the form x:x:x:x:x:x:d.d.d.d of RFC 4291.
  if last ∧ '.' ∈ cs then parseIpv4Groups cs else (fun group => [group]) <$> parseHexGroup cs

/-- The groups of fields between colons, the last of which may be an IPv4 address. -/
def parseFields (ipv4Tail : Bool) : List (List Char) → Option (List UInt16)
  | [] => some []
  | [field] => parseField ipv4Tail field
  | field :: fields => do
    let group ← parseHexGroup field
    return group :: (← parseFields ipv4Tail fields)

/-- The groups of a text of fields between colons; the empty text has none. -/
def parseGroups (ipv4Tail : Bool) (cs : List Char) : Option (List UInt16) :=
  if cs = [] then some [] else parseFields ipv4Tail (cs.splitOn ':')

/-- The text before and after the first double colon, if any. -/
def splitDoubleColon : List Char → Option (List Char × List Char)
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (fun (left, right) => (c :: left, right)) <$> splitDoubleColon rest
  | [] => none

/-- The eight groups of an IPv6 address, from text without brackets, by RFC 4291 section 2.2. -/
def parseIpv6 (text : String) : Option (Vector UInt16 8) := do
  -- Hexadecimal groups and at most one double colon; the last two groups may be an IPv4 address.
  let groups ← match splitDoubleColon text.toList with
    -- The `::` stands for one or more groups of 16 bits of zeros, and appears at most once.
    | some (left, right) => do
      -- An IPv4 address can only end the address, so only the right part may hold one.
      let left ← parseGroups false left
      let right ← parseGroups true right
      -- At most seven groups around the `::`, since it stands for at least one.
      if left.length + right.length ≤ 7 then
        some (left ++ List.replicate (8 - (left.length + right.length)) 0 ++ right)
      else none
    -- Without `::`, the text writes every group.
    | none => parseGroups true text.toList
  -- Exactly eight groups of 16 bits, so 128 bits.
  if h : groups.length = 8 then some ⟨groups.toArray, by simpa using h⟩ else none

/-- A group in lowercase hexadecimal, without leading zeros, by RFC 5952 sections 4.1 and 4.3. -/
def hexGroup (group : UInt16) : List Char := Nat.toDigits 16 group.toNat

/-- Groups in hexadecimal, separated by colons. -/
def joinGroups (groups : List UInt16) : List Char := [':'].intercalate (groups.map hexGroup)

/-- The start and the length of the first longest run of two or more zero groups, if any. -/
def zeroRun (groups : List UInt16) : Option (Nat × Nat) :=
  (List.range groups.length).foldl (fun best start =>
    let length := ((groups.drop start).takeWhile (· = 0)).length
    -- RFC 5952 section 4.2.2: a single zero group is no run.
    --
    -- Section 4.2.3: the longest run, and the first of runs of equal length.
    if 2 ≤ length ∧ best.all (·.2 < length) then some (start, length) else best) none

/-- Whether an IPv6 address is in the IPv4-mapped prefix `::ffff:0:0/96`, by RFC 4291. -/
def isIpv4Mapped (address : Vector UInt16 8) : Bool :=
  -- Section 2.5.5.2: 80 zero bits, then 16 one bits, then the IPv4 address.
  address.toList.take 6 == [0, 0, 0, 0, 0, 0xffff]

/-- The IPv4 address that two groups hold, the high byte of each group first. -/
def ipv4OfGroups (high low : UInt16) : Vector UInt8 4 :=
  #v[(high.toNat / 256).toUInt8, (high.toNat % 256).toUInt8,
    (low.toNat / 256).toUInt8, (low.toNat % 256).toUInt8]

/-- Groups in hexadecimal, with the first longest run of zero groups as `::`, by RFC 5952. -/
def compressGroups (groups : List UInt16) : List Char :=
  match zeroRun groups with
  -- RFC 5952 section 4.2.2: without a run of two or more zero groups, no `::`.
  | none => joinGroups groups
  -- Sections 4.2.1 and 4.2.3: the whole of the first longest run becomes `::`.
  | some (start, length) =>
    joinGroups (groups.take start) ++ [':', ':'] ++ joinGroups (groups.drop (start + length))

/-- The compressed text of an IPv6 address by RFC 5952, with a dotted IPv4 tail if asked. -/
def compressIpv6 (dottedTail : Bool) (address : Vector UInt16 8) : String :=
  String.ofList <|
    -- RFC 5952 section 5 covers the text of special addresses.
    --
    -- It recommends the mixed notation when a well-known prefix marks an embedded IPv4 address.
    --
    -- With a dotted tail, EthLib writes it for the IPv4-mapped prefix only.
    --
    -- Section 4 compresses the five zero groups of that prefix to `::`.
    if dottedTail && isIpv4Mapped address then
      [':', ':'] ++ hexGroup 0xffff ++ ':' :: ipv4Text (ipv4OfGroups address[6] address[7])
    -- Otherwise every group is in hexadecimal, as section 4 writes it.
    else compressGroups address.toList

/-! ## IPv6 bytes -/

/-- The eight 16-bit pieces of an IPv6 address, from its 16 bytes in network byte order. -/
def groupsOfBytes (bytes : Vector UInt8 16) : Vector UInt16 8 :=
  -- RFC 4291 section 2.2: each x is one 16-bit piece, the high byte first.
  Vector.ofFn fun i => (bytes[2 * i.val].toNat * 256 + bytes[2 * i.val + 1].toNat).toUInt16

/-- The 16 bytes of an IPv6 address in network byte order, from its eight 16-bit pieces. -/
def bytesOfGroups (groups : Vector UInt16 8) : Vector UInt8 16 :=
  -- Byte `2 i` is the high byte of piece `i`, and byte `2 i + 1` its low byte.
  Vector.ofFn fun j =>
    if j.val % 2 = 0 then (groups[j.val / 2].toNat / 256).toUInt8
    else (groups[j.val / 2].toNat % 256).toUInt8

/-- An IPv6 address as its 16 bytes, from text without brackets, by RFC 4291 section 2.2. -/
def parseIpv6Bytes (text : String) : Option (Vector UInt8 16) :=
  bytesOfGroups <$> parseIpv6 text

/-- The compressed text of an IPv6 address given as its 16 bytes, by RFC 5952. -/
def ipv6Text (dottedTail : Bool) (bytes : Vector UInt8 16) : String :=
  compressIpv6 dottedTail (groupsOfBytes bytes)

end EthLib.Networking.Encoding.IpAddress
