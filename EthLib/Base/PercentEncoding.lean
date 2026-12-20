module

public import EthLib.Base.Hex

/-!
# `Base.PercentEncoding`

Decoding of the percent-encoding of a URI component, by [RFC 3986 §2.1].

A `+` stays a `+`, unlike in the form parser of the [URL Standard].

[RFC 3986 §2.1]: https://www.rfc-editor.org/rfc/rfc3986.html#section-2.1
[URL Standard]: https://url.spec.whatwg.org/#urlencoded-parsing
-/

@[expose] public section

namespace EthLib.Base

/-- The bytes so far, then those of the characters, with each `%` and two hex digits as one byte.

The result is none when a `%` lacks two hex digits after it. -/
def percentDecodeFrom? : List Char → ByteArray → Option ByteArray
  -- No character is left, so the bytes are complete.
  | [], out => some out
  -- RFC 3986 §2.1: a percent sign and two hex digits encode one byte, in either case.
  | '%' :: high :: low :: rest, out => do
    percentDecodeFrom? rest (out.push (16 * (← hexValue? high) + (← hexValue? low)))
  -- A percent sign without two characters after it encodes no byte.
  | '%' :: _, _ => none
  -- Any other character stands for itself, in UTF-8.
  | c :: rest, out => percentDecodeFrom? rest ((String.utf8EncodeChar c).foldl .push out)

/-- A component of a URI with its percent-encoded bytes decoded.

The result is none when a `%` lacks two hex digits after it, or the bytes are not UTF-8.

EthLib's choice: RFC 3986 does not read a broken `%`, and the URL Standard keeps it as it is. -/
def percentDecode? (component : String) : Option String := do
  String.fromUTF8? (← percentDecodeFrom? component.toList .empty)

end EthLib.Base
