module

public import EthLib.Base.Json.Text
public import Lean.Data.Json.Basic

/-!
# JSON documents held as text

A JSON text, `JSON-text = ws value ws` of [RFC 8259 §2][text], reads as a Lean JSON document.

A number that scales by a power of ten above the limit is refused.

A document prints as a JSON text that reads back, with the names of each object in increasing order.

[RFC 8259 §4][object] says the names within an object SHOULD be unique.

It leaves the behavior on a repeated name unpredictable, and the reader refuses one.

[text]: https://www.rfc-editor.org/rfc/rfc8259#section-2
[object]: https://www.rfc-editor.org/rfc/rfc8259#section-4
-/

@[expose] public section

namespace EthLib.Base.Json

open Lean

/-! ## Reading -/

/-- The largest power of ten that a number may scale its digits by, RFC 8259 §9.

[RFC 8259 §9][limits]: "An implementation may set limits on the range and precision of numbers."

A negative power costs nothing to hold, so it has no bound.

[limits]: https://www.rfc-editor.org/rfc/rfc8259#section-9
-/
def maxExponent : Nat :=
  -- The power is the `exp` of §6 minus the count of `frac` digits.
  --
  -- So `0.5e100001` scales `5` by `10^100000`, the largest power allowed.
  --
  -- A number then has at most 100000 more digits than its text writes.
  100000

/-- An RFC 8259 §6 number as a Lean JSON number, `mantissa * 10^-exponent`, or nothing.

A Lean JSON number has no positive power of ten, so a positive power multiplies the digits.

A power above the limit that RFC 8259 §9 allows is refused: its digits would grow without bound. -/
def Number.toJsonNumber (number : Number) : Option JsonNumber :=
  match number.exponent with
  -- `m * 10^x` for `x >= 0` is the integer `m * 10^x`, when `x` is within the limit.
  | .ofNat x => if x ≤ maxExponent then some ⟨number.mantissa * (10 ^ x : Nat), 0⟩ else none
  -- `m * 10^-(x + 1)` is the mantissa `m` with the exponent `x + 1`.
  | .negSucc x => some ⟨number.mantissa, x + 1⟩

mutual

/-- The Lean JSON document of a value of RFC 8259 §3, or why there is none. -/
def Value.toJson (value : Value) : Except String Lean.Json :=
  match value with
  -- The literal names `null`, `true` and `false`, §3.
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  -- A number, §6, within the limit that §9 allows.
  | .num number =>
    match number.toJsonNumber with
    | some number => .ok (.num number)
    | none => .error s!"a number scales by a power of ten above {maxExponent}"
  -- A string, §7, with its escapes already decoded.
  | .str text => .ok (.str text)
  -- An array, §5, with its values in order.
  | .arr items => do return .arr (← itemsToJson items #[])
  -- An object, §4, with its members keyed by name.
  | .obj members => do return .obj (← membersToJson members ∅)
termination_by structural value

/-- The Lean JSON documents of the values of an array, RFC 8259 §5, after those already read. -/
def itemsToJson (items : List Value) (acc : Array Lean.Json) : Except String (Array Lean.Json) :=
  match items with
  -- No value left: the values read so far, in order.
  | [] => .ok acc
  -- The next value, appended after those already read.
  | item :: rest => do itemsToJson rest (acc.push (← item.toJson))
termination_by structural items

/-- The members of an object, RFC 8259 §4, in text order, inserted after those already read.

A name that comes twice is refused. -/
def membersToJson (members : List (String × Value)) (acc : Std.TreeMap.Raw String Lean.Json) :
    Except String (Std.TreeMap.Raw String Lean.Json) :=
  match members with
  -- No member left: the members read so far.
  | [] => .ok acc
  | (name, item) :: rest =>
    -- RFC 8259 §4: "The names within an object SHOULD be unique."
    --
    -- §4 leaves the behavior on a repeated name unpredictable, so the reader refuses one.
    if acc.contains name then .error s!"the name {name} appears twice in an object" else do
    -- `member = string name-separator value`: the value is inserted under its name.
    membersToJson rest (acc.insert name (← item.toJson))
termination_by structural members

end

/-- The document of a JSON text, `JSON-text = ws value ws` of RFC 8259 §2, or why there is none. -/
def ofText (text : String) : Except String Lean.Json :=
  match read text with
  -- The text matches `JSON-text`: convert its value.
  | some value => value.toJson
  -- The text does not match `JSON-text`, or it holds an unpaired surrogate escape.
  | none => .error "the text is not JSON"

/-! ## Printing -/

/-- One `char` of a string, RFC 8259 §7, appended to the text already written. -/
def escape (acc : String) (c : Char) : String :=
  -- RFC 8259 §7: the quotation mark, the reverse solidus and U+0000 to U+001F MUST be escaped.
  --
  -- `%x22`: the quotation mark as `\"`.
  if c = '"' then acc ++ "\\\""
  -- `%x5C`: the reverse solidus as `\\`.
  else if c = '\\' then acc ++ "\\\\"
  -- `%x6E`: the line feed U+000A as `\n`.
  else if c = '\n' then acc ++ "\\n"
  -- `%x72`: the carriage return U+000D as `\r`.
  else if c = '\r' then acc ++ "\\r"
  -- `%x75 4HEXDIG`: any other control character as `\u00` and two lowercase hex digits.
  else if h : c.toNat < 0x20 then
    acc ++ "\\u00" |>.push (hexDigitChar ⟨c.toNat / 16, by omega⟩)
      |>.push (hexDigitChar ⟨c.toNat % 16, Nat.mod_lt _ (by decide)⟩)
  -- `unescaped`: every other character as itself.
  else acc.push c

/-- A string, `string = quotation-mark *char quotation-mark` of RFC 8259 §7, after the text. -/
def writeString (text : String) (acc : String) : String :=
  -- Every character is `unescaped`: the string is copied at once between quotation marks.
  if plainEnd text.startPos = text.endPos then ((acc.push '"') ++ text).push '"'
  -- Otherwise each character is written as one `char`.
  else (text.toList.foldl escape (acc.push '"')).push '"'

/-- The most zeros that a number writes between the decimal point and the digits of its mantissa.

Past it, the number writes an exponent: a short text such as `1e-4294967296` stays short. -/
def maxFractionZeros : Nat :=
  -- So every count of places up to 21 writes as plain decimals, whatever the mantissa.
  --
  -- A mantissa of one digit at 21 places writes 20 zeros after the point, then that digit.
  20

/-- An RFC 8259 §6 number, `m * 10^-x`, as `[ minus ] int [ frac ] [ exp ]`, after the text.

Without an exponent, the fraction has exactly `x` digits, so its trailing zeros stay.

Past 20 zeros after the point, the text is `0.`, the digits and an exponent.

Either way it reads back with the same mantissa and the same `x`. -/
def writeNumber (number : JsonNumber) (acc : String) : String :=
  -- `[ minus ]`: a minus sign before a negative mantissa.
  let acc := if number.mantissa < 0 then acc.push '-' else acc
  -- The digits of the magnitude of the mantissa, and the count `x` of decimal places.
  let digits := number.mantissa.natAbs.repr
  let places := number.exponent
  -- `int`: the number has no decimal places.
  if places = 0 then acc ++ digits
  -- `int frac`: the decimal point falls between two digits of the mantissa.
  else if places < digits.length then
    let whole := digits.length - places
    (acc ++ String.ofList (digits.toList.take whole)).push '.' ++
      String.ofList (digits.toList.drop whole)
  -- `int frac` with `int` zero: zeros fill the places before the digits.
  else if places - digits.length ≤ maxFractionZeros then
    ((acc ++ "0.").pushn '0' (places - digits.length)) ++ digits
  -- `int frac exp`: `0.` and the digits, then `e-` and the places beyond the digits.
  else acc ++ "0." ++ digits ++ "e-" ++ (places - digits.length).repr

mutual

/-- A document as the rule `value` of RFC 8259 §3, after the text already written. -/
def write (document : Lean.Json) (acc : String) : String :=
  match document with
  -- RFC 8259 §3: the literal names `null`, `true` and `false`, in lowercase.
  | .null => acc ++ "null"
  | .bool true => acc ++ "true"
  | .bool false => acc ++ "false"
  -- A number, §6.
  | .num number => writeNumber number acc
  -- A string, §7.
  | .str text => writeString text acc
  -- RFC 8259 §5: `array = begin-array [ value *( value-separator value ) ] end-array`.
  | .arr ⟨items⟩ => (writeItems items (acc.push '[') true).push ']'
  -- RFC 8259 §4: `object = begin-object [ member *( value-separator member ) ] end-object`.
  | .obj ⟨⟨members⟩⟩ => (writeMembers members (acc.push '{') true).1.push '}'
termination_by structural document

/-- The values of an array, RFC 8259 §5, each after a `value-separator` but the first. -/
def writeItems (items : List Lean.Json) (acc : String) (first : Bool) : String :=
  match items with
  -- No value left.
  | [] => acc
  -- A `value-separator` before each value but the first, then the value.
  | item :: rest => writeItems rest (write item (if first then acc else acc.push ',')) false
termination_by structural items

/-- The members of an object, RFC 8259 §4, each after a `value-separator` but the first.

They come in the order of the tree, which is increasing in the names when the tree is well formed.

The flag that comes back is true while no member has been written. -/
def writeMembers (members : Std.DTreeMap.Internal.Impl String fun _ => Lean.Json) (acc : String)
    (first : Bool) : String × Bool :=
  match members with
  -- An empty subtree writes no member.
  | .leaf => (acc, first)
  | .inner _ name item left right =>
    -- The members of the left subtree, whose names come before this one.
    let (acc, first) := writeMembers left acc first
    -- RFC 8259 §4: `member = string name-separator value`, after a `value-separator` if not first.
    let acc := writeString name (if first then acc else acc.push ',')
    -- The `name-separator` and the value, then the members of the right subtree.
    writeMembers right (write item (acc.push ':')) false
termination_by structural members

end

/-- The JSON text of a document, `JSON-text = ws value ws` of RFC 8259 §2, with no `ws`.

A document whose objects repeat no name reads back from it as its rebuilt document. -/
def toText (document : Lean.Json) : String :=
  -- The `value` alone: both `ws` are empty.
  write document ""

end EthLib.Base.Json
