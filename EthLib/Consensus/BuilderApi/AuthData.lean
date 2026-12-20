module

public import EthLib.Base.Bytes
public import EthLib.Base.Hex
public import EthLib.Networking.Encoding.IpAddress

/-!
# `Consensus.BuilderApi.AuthData`

From Gloas, a proposer signs data that it agreed with a builder in each request to it.

By default that data is the host of the builder's URL, lowercased and ASCII.

An IPv6 host is compressed and in brackets, so each of its spellings gives the same bytes.

The rule is in the [validator document], and the compressed form in [RFC 5952] section 4.

The URL is read by a part of the grammar of [RFC 3986] section 3, which SOUNDNESS.md lists.

[validator document]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/gloas/validator.md#default-auth-data
[RFC 5952]: https://www.rfc-editor.org/rfc/rfc5952#section-4
[RFC 3986]: https://www.rfc-editor.org/rfc/rfc3986#section-3
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open EthLib.Networking.Encoding.IpAddress

/-- Why a URL gives no default data. -/
inductive AuthDataError where
  /-- The URL does not start with a scheme, a colon and two slashes. -/
  | noAuthority
  /-- The host is empty. -/
  | noHost
  /-- The text after the host is neither empty nor a colon followed by decimal digits. -/
  | badPort
  /-- A host that opens a bracket is not an IPv6 address followed by a closing bracket. -/
  | badIpv6
  /-- The host holds a character that is not ASCII. -/
  | nonAscii
  /-- The host holds an ASCII character that a registered name may not hold. -/
  | badName
  deriving DecidableEq, Repr

/-- Stable error codes for the bindings. -/
def AuthDataError.code : AuthDataError → UInt32
  | .noAuthority => 1
  | .noHost => 2
  | .badPort => 3
  | .badIpv6 => 4
  | .nonAscii => 5
  | .badName => 6

/-! ## The host of a URL -/

/-- The host of a URL: a name or an IPv4 address in text, or an IPv6 address. -/
inductive UrlHost where
  /-- A host that is not in brackets, lowercased. -/
  | name (text : String)
  /-- A host in brackets, as the IPv6 address that it names. -/
  | ipv6 (address : Vector UInt16 8)
  deriving DecidableEq, Repr

/-- Whether a character may follow the first letter of a scheme, by RFC 3986 section 3.1. -/
def isSchemeChar (c : Char) : Bool :=
  c.isAlphanum || c = '+' || c = '-' || c = '.'

/-- The text after the scheme and the two slashes of a URL. -/
def afterScheme (cs : List Char) : Option (List Char) :=
  match cs.span (· ≠ ':') with
  -- RFC 3986 section 3.1: scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ), then `://`.
  | (c :: scheme, ':' :: '/' :: '/' :: rest) =>
    if c.isAlpha && scheme.all isSchemeChar then some rest else none
  | _ => none

/-- Whether a character may be in a registered name, by RFC 3986 section 3.2.2.

These are the unreserved characters and the sub-delimiters, without percent-encoding.

A character that is not ASCII is allowed here, and refused later as such. -/
def isNameChar (c : Char) : Bool :=
  -- unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~".
  --
  -- sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "=".
  128 ≤ c.toNat || c.isAlphanum || "-._~!$&'()*+,;=".toList.contains c

/-- Whether a port is absent, or a colon and decimal digits, by RFC 3986 section 3.2.3. -/
def isPort : List Char → Bool
  | [] => true
  -- port = *DIGIT, after the colon of the authority.
  | ':' :: digits => digits.all Char.isDigit
  | _ => false

/-- The host of a URL, without its userinfo and port. -/
def urlHost (url : String) : Except AuthDataError UrlHost := do
  -- RFC 3986 section 3: a scheme, then two slashes and an authority.
  let some rest := afterScheme url.toList | throw .noAuthority
  -- Section 3.2: the authority ends at the first `/`, `?` or `#`.
  let authority := rest.takeWhile fun c => c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#'
  -- authority = [ userinfo "@" ] host [ ":" port ], and a host holds no `@`.
  --
  -- So the userinfo ends at the last `@`, and the default data drops it.
  let hostPort := (authority.reverse.takeWhile (· ≠ '@')).reverse
  match hostPort with
  -- Section 3.2.2: IP-literal = "[" ( IPv6address / IPvFuture ) "]".
  --
  -- EthLib reads an IPv6 address only.
  | '[' :: bracketed =>
    match bracketed.span (· ≠ ']') with
    | (inside, ']' :: port) =>
      unless isPort port do throw .badPort
      let some address := parseIpv6 (String.ofList inside) | throw .badIpv6
      return .ipv6 address
    | _ => throw .badIpv6
  -- A registered name or an IPv4 address, up to the colon of the port.
  | _ =>
    let (host, port) := hostPort.span (· ≠ ':')
    unless isPort port do throw .badPort
    -- The default data needs a host.
    if host = [] then throw .noHost
    -- reg-name = *( unreserved / pct-encoded / sub-delims ), here without percent-encoding.
    unless host.all isNameChar do throw .badName
    -- The validator document: the host, lowercased.
    return .name (String.ofList (host.map Char.toLower))

/-- The bytes of ASCII characters. -/
def asciiBytes (cs : List Char) : ByteArray := ⟨(cs.map fun c => c.toNat.toUInt8).toArray⟩

/-- The default data that a proposer and a builder agree, from the builder's URL.

It is the host as ASCII bytes, with an IPv6 address compressed and in brackets.

A host that is not ASCII gives an error, so an internationalized name must be in punycode. -/
def defaultAuthData (url : String) : Except AuthDataError ByteArray := do
  let text := match ← urlHost url with
    -- A name or an IPv4 address, as it is written.
    | .name text => text.toList
    -- The validator document: compressed by RFC 5952, inside brackets.
    --
    -- It uses hexadecimal groups only and never the mixed IPv4 notation, so no dotted tail.
    | .ipv6 address => '[' :: (compressIpv6 false address).toList ++ [']']
  -- The host is ASCII, so an internationalized name must be given in punycode.
  unless text.all (·.toNat < 128) do throw .nonAscii
  -- The ASCII encoding of the host.
  return asciiBytes text

end EthLib.Consensus.BuilderApi
