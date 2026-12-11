module

/-!
# The grammar of JSON as RFC 8259 writes it

The model follows the grammar of [RFC 8259][rfc] §§2 to 7, and relates a text to a value it writes.

RFC 8259 fixes no representation of a value, so the value is a choice of the model.

It imports nothing from the reader.

Left out: a lone surrogate escape, which the grammar of §7 admits.

A text is a list of Unicode scalar values, so no surrogate stands unescaped and §8 is outside.

[rfc]: https://www.rfc-editor.org/rfc/rfc8259#section-2
-/

@[expose] public section

namespace EthLib.Base.Models.Rfc8259

/-- A JSON value, RFC 8259 §3, with a number as its digits write it.

A number is `mantissa * 10^exponent`, and a string is the characters that its text stands for.

An array keeps its values, and an object its members, in the order of the text. -/
inductive Json where
  | null
  | bool (b : Bool)
  | number (mantissa exponent : Int)
  | string (chars : List Char)
  | array (values : List Json)
  | object (members : List (List Char × Json))

/-! ## Whitespace and the structural characters, §2 -/

/-- Insignificant whitespace, `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def Ws (cs : List Char) : Prop :=
  ∀ c ∈ cs, c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- One of the six structural characters with whitespace on both sides, such as `ws %x5B ws`. -/
def Structural (c : Char) (cs : List Char) : Prop :=
  ∃ before after, Ws before ∧ Ws after ∧ cs = before ++ c :: after

/-- The empty list is whitespace. -/
theorem Ws.nil : Ws [] := fun _ mem => nomatch mem

/-- A character with no whitespace around it is a structural text of that character. -/
theorem Structural.single (c : Char) : Structural c [c] := ⟨[], [], Ws.nil, Ws.nil, rfl⟩

/-! ## Numbers, §6 -/

/-- A decimal digit, the core rule `DIGIT = %x30-39` of RFC 5234, Appendix B.1. -/
def Digit (c : Char) : Prop :=
  '0' ≤ c ∧ c ≤ '9'

/-- One decimal digit or more, `1*DIGIT`. -/
def Digits (ds : List Char) : Prop :=
  ds ≠ [] ∧ ∀ c ∈ ds, Digit c

/-- The number that decimal digits write in base 10, the most significant first. -/
def decimal (ds : List Char) : Nat :=
  -- A digit `c` has the value `c - %x30`.
  ds.foldl (fun value c => 10 * value + (c.toNat - 0x30)) 0

/-- The integer part, `int = zero / ( digit1-9 *DIGIT )`.

So a leading zero is in the number zero alone. -/
def IntPart (ds : List Char) : Prop :=
  ds = ['0'] ∨ (Digits ds ∧ ds.head? ≠ some '0')

/-- An optional fraction, `[ frac ]` with `frac = decimal-point 1*DIGIT`, and its digits. -/
inductive Frac : List Char → List Char → Prop
  /-- No fraction has no digits. -/
  | none : Frac [] []
  /-- A decimal point, then one digit or more. -/
  | some {ds : List Char} (digits : Digits ds) : Frac ('.' :: ds) ds

/-- An optional exponent, `[ exp ]` with `exp = e [ minus / plus ] 1*DIGIT`, and its value.

The letter is `e = %x65 / %x45`. -/
inductive Exp : List Char → Int → Prop
  /-- No exponent is the exponent zero. -/
  | none : Exp [] 0
  /-- The letter, then the digits. -/
  | unsigned {e : Char} {ds : List Char} (letter : e = 'e' ∨ e = 'E') (digits : Digits ds) :
      Exp (e :: ds) (decimal ds)
  /-- The letter, a plus sign, then the digits. -/
  | plus {e : Char} {ds : List Char} (letter : e = 'e' ∨ e = 'E') (digits : Digits ds) :
      Exp (e :: '+' :: ds) (decimal ds)
  /-- The letter, a minus sign, then the digits. -/
  | minus {e : Char} {ds : List Char} (letter : e = 'e' ∨ e = 'E') (digits : Digits ds) :
      Exp (e :: '-' :: ds) (-(decimal ds : Int))

/-- A number with its mantissa and its exponent, `number = [ minus ] int [ frac ] [ exp ]`.

The mantissa is the digits of the integer part and of the fraction, read as one number.

The exponent is that of the text, less the count of the digits of the fraction. -/
inductive Number : List Char → Int → Int → Prop
  /-- Without a minus sign. -/
  | positive {whole frac digits exp : List Char} {x : Int} (int : IntPart whole)
      (fraction : Frac frac digits) (exponent : Exp exp x) :
      Number (whole ++ frac ++ exp) (decimal (whole ++ digits)) (x - digits.length)
  /-- With a minus sign. -/
  | negative {whole frac digits exp : List Char} {x : Int} (int : IntPart whole)
      (fraction : Frac frac digits) (exponent : Exp exp x) :
      Number ('-' :: whole ++ frac ++ exp) (-(decimal (whole ++ digits) : Int)) (x - digits.length)

/-! ## Strings, §7 -/

/-- A hexadecimal digit and its value, the core rule `HEXDIG` of RFC 5234, Appendix B.1.

§7 lets the letters A to F be uppercase or lowercase. -/
def Hex (c : Char) (value : Nat) : Prop :=
  ('0' ≤ c ∧ c ≤ '9' ∧ value = c.toNat - 0x30) ∨
    ('a' ≤ c ∧ c ≤ 'f' ∧ value = c.toNat - 0x61 + 10) ∨
    ('A' ≤ c ∧ c ≤ 'F' ∧ value = c.toNat - 0x41 + 10)

/-- Four hexadecimal digits and the number they write in base 16, `4HEXDIG`. -/
def Hex4 (a b c d : Char) (n : Nat) : Prop :=
  ∃ va vb vc vd, Hex a va ∧ Hex b vb ∧ Hex c vc ∧ Hex d vd ∧
    n = 4096 * va + 256 * vb + 16 * vc + vd

/-- The two-character escapes of §7.

Each pair is the character after the reverse solidus and the character the escape stands for. -/
def escapes : List (Char × Char) :=
  -- The quotation mark U+0022, the reverse solidus U+005C and the solidus U+002F.
  --
  -- The backspace U+0008, the form feed U+000C and the line feed U+000A.
  --
  -- The carriage return U+000D and the tab U+0009.
  [('"', '\x22'), ('\\', '\x5c'), ('/', '\x2f'), ('b', '\x08'), ('f', '\x0c'), ('n', '\x0a'),
    ('r', '\x0d'), ('t', '\x09')]

/-- The characters of a string between its quotation marks, `*char`, and what they stand for.

Left out: a lone surrogate escape, which the grammar of §7 admits (§8.2); no case takes one. -/
inductive Chars : List Char → List Char → Prop
  /-- No characters stand for no characters. -/
  | nil : Chars [] []
  /-- A character of `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` stands for itself. -/
  | unescaped {c : Char} {cs ds : List Char} (low : 0x20 ≤ c.toNat) (quote : c ≠ '"')
      (backslash : c ≠ '\\') (rest : Chars cs ds) : Chars (c :: cs) (c :: ds)
  /-- A reverse solidus, then a character of the escape table, stand for the one paired with it. -/
  | short {e d : Char} {cs ds : List Char} (mem : (e, d) ∈ escapes) (rest : Chars cs ds) :
      Chars ('\\' :: e :: cs) (d :: ds)
  /-- `\u` and four hex digits stand for the code point they write, outside the surrogates. -/
  | unicode {a b c d : Char} {n : Nat} {cs ds : List Char} (digits : Hex4 a b c d n)
      (scalar : n < 0xd800 ∨ 0xe000 ≤ n) (rest : Chars cs ds) :
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: cs) (Char.ofNat n :: ds)
  /-- An escaped high surrogate, then an escaped low surrogate, stand for the code point of both.

  That is the 12-character form of §7 for a character outside the Basic Multilingual Plane. -/
  | pair {a b c d w x y z : Char} {hi lo : Nat} {cs ds : List Char} (high : Hex4 a b c d hi)
      (low : Hex4 w x y z lo) (h1 : 0xd800 ≤ hi) (h2 : hi < 0xdc00) (h3 : 0xdc00 ≤ lo)
      (h4 : lo < 0xe000) (rest : Chars cs ds) :
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: w :: x :: y :: z :: cs)
        (Char.ofNat (0x10000 + 1024 * (hi - 0xd800) + (lo - 0xdc00)) :: ds)

/-! ## Values, objects and arrays, §§3 to 5 -/

mutual

/-- A text of one value, `value = false / null / true / object / array / number / string`. -/
inductive Value : List Char → Json → Prop
  /-- The literal name `null = %x6e.75.6c.6c`. -/
  | nullName : Value ['n', 'u', 'l', 'l'] .null
  /-- The literal name `true = %x74.72.75.65`. -/
  | trueName : Value ['t', 'r', 'u', 'e'] (.bool true)
  /-- The literal name `false = %x66.61.6c.73.65`. -/
  | falseName : Value ['f', 'a', 'l', 's', 'e'] (.bool false)
  /-- A number, §6. -/
  | number {cs : List Char} {mantissa exponent : Int} (number : Number cs mantissa exponent) :
      Value cs (.number mantissa exponent)
  /-- A string, `string = quotation-mark *char quotation-mark`, §7. -/
  | string {cs chars : List Char} (inner : Chars cs chars) :
      Value ('"' :: cs ++ ['"']) (.string chars)
  /-- An array without a value, `begin-array end-array`, §5. -/
  | emptyArray {opening closing : List Char} (begin : Structural '[' opening)
      (finish : Structural ']' closing) : Value (opening ++ closing) (.array [])
  /-- An array, `array = begin-array [ value *( value-separator value ) ] end-array`, §5. -/
  | array {opening cs closing : List Char} {values : List Json} (begin : Structural '[' opening)
      (inner : Values cs values) (finish : Structural ']' closing) :
      Value (opening ++ cs ++ closing) (.array values)
  /-- An object without a member, `begin-object end-object`, §4. -/
  | emptyObject {opening closing : List Char} (begin : Structural '{' opening)
      (finish : Structural '}' closing) : Value (opening ++ closing) (.object [])
  /-- An object, `object = begin-object [ member *( value-separator member ) ] end-object`, §4. -/
  | object {opening cs closing : List Char} {members : List (List Char × Json)}
      (begin : Structural '{' opening) (inner : Members cs members)
      (finish : Structural '}' closing) : Value (opening ++ cs ++ closing) (.object members)

/-- One value or more with a separator between them, `value *( value-separator value )`, §5. -/
inductive Values : List Char → List Json → Prop
  /-- One value. -/
  | one {cs : List Char} {value : Json} (first : Value cs value) : Values cs [value]
  /-- A value, then `value-separator = ws %x2C ws`, then the other values. -/
  | cons {cs separator rest : List Char} {value : Json} {values : List Json}
      (first : Value cs value) (comma : Structural ',' separator) (others : Values rest values) :
      Values (cs ++ separator ++ rest) (value :: values)

/-- One member or more with a separator between them, `member *( value-separator member )`, §4.

A member is `member = string name-separator value`, with `name-separator = ws %x3A ws`. -/
inductive Members : List Char → List (List Char × Json) → Prop
  /-- One member. -/
  | one {ks name colon cs : List Char} {value : Json} (key : Chars ks name)
      (separator : Structural ':' colon) (first : Value cs value) :
      Members ('"' :: ks ++ '"' :: colon ++ cs) [(name, value)]
  /-- A member, then `value-separator = ws %x2C ws`, then the other members. -/
  | cons {ks name colon cs separator rest : List Char} {value : Json}
      {members : List (List Char × Json)} (key : Chars ks name)
      (nameSeparator : Structural ':' colon) (first : Value cs value)
      (comma : Structural ',' separator) (others : Members rest members) :
      Members ('"' :: ks ++ '"' :: colon ++ cs ++ separator ++ rest) ((name, value) :: members)

end

/-- A JSON text, `JSON-text = ws value ws`, §2, and a value it writes. -/
def JsonText (cs : List Char) (value : Json) : Prop :=
  ∃ before body after, Ws before ∧ Value body value ∧ Ws after ∧ cs = before ++ body ++ after

end EthLib.Base.Models.Rfc8259
