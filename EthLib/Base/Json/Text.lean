module

public import EthLib.Base.Hex

/-!
# JSON text

A JSON reader for the grammar of [RFC 8259 §§2 to 7][json].

[json]: https://www.rfc-editor.org/rfc/rfc8259#section-2
-/

@[expose] public section

namespace EthLib.Base.Json

/-- A JSON number, RFC 8259 §6, kept exact as an integer times a power of ten.

For example, `-1.25e3` is `-125 * 10^1`. -/
structure Number where
  /-- The signed digits of the integer and the fraction parts together. -/
  mantissa : Int
  /-- The power of ten: the written exponent minus the count of fraction digits. -/
  exponent : Int
  deriving DecidableEq, Repr

/-- A JSON value, RFC 8259 §3. -/
inductive Value where
  /-- The literal `null`, RFC 8259 §3. -/
  | null
  /-- The literal `true` or `false`, RFC 8259 §3. -/
  | bool (b : Bool)
  /-- A number, RFC 8259 §6. -/
  | num (value : Number)
  /-- A string, with its escapes decoded, RFC 8259 §7. -/
  | str (text : String)
  /-- An array, with its items in the order of the text, RFC 8259 §5. -/
  | arr (items : List Value)
  /-- An object, with its members in text order and repeated names kept, RFC 8259 §4. -/
  | obj (members : List (String × Value))

/-- The four whitespace characters of RFC 8259 §2. -/
def whitespace (c : Char) : Bool :=
  -- RFC 8259 §2: `ws = *( %x20 / %x09 / %x0A / %x0D )`.
  -- Space.
  c = '\x20' ||
  -- Horizontal tab.
  c = '\x09' ||
  -- Line feed or new line.
  c = '\x0A' ||
  -- Carriage return.
  c = '\x0D'

/-- A decimal digit, `0` to `9`, RFC 8259 §6. -/
def digit (c : Char) : Bool :=
  -- RFC 8259 §6 uses `DIGIT`, the core rule `%x30-39` of RFC 5234, Appendix B.1.
  '0' ≤ c && c ≤ '9'

variable {text : String}

/-- Skip whitespace, RFC 8259 §2: the first non-whitespace position from here, or the end. -/
def skipWhitespace (p : text.Pos) : text.Pos :=
  -- At the end of the text: nothing is left to skip.
  if h : p = text.endPos then p
  -- A space, tab, line feed or carriage return: step over it and keep skipping.
  else if whitespace (p.get h) then skipWhitespace (p.next h)
  -- Any other character starts the next token: stop on it.
  else p
-- Each call moves one character forward, so the position measures the recursion.
termination_by p
-- The next position is strictly after the current one.
decreasing_by exact String.Pos.lt_next

/-- Read an expected character: the position just past it, or nothing if it does not come next. -/
def expect (p : text.Pos) (c : Char) : Option text.Pos :=
  -- At the end of the text: the expected character is missing.
  if h : p = text.endPos then none
  -- The expected character is here: step over it.
  else if p.get h = c then some (p.next h)
  -- Another character is here: the text does not match.
  else none

/-- A character that a string may hold as is, without an escape, RFC 8259 §7. -/
def plain (c : Char) : Bool :=
  -- RFC 8259 §7: `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`.
  --
  -- The gaps are the control characters U+0000 to U+001F, `"` (U+0022) and `\` (U+005C).
  --
  -- Space and `!`, the two characters before the quotation mark.
  (0x20 ≤ c.toNat && c.toNat ≤ 0x21) ||
  -- From `#` to `[`, the characters between the quotation mark and the reverse solidus.
  (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) ||
  -- From `]` to the last Unicode code point, every character after the reverse solidus.
  (0x5D ≤ c.toNat && c.toNat ≤ 0x10FFFF)

/-- Skip unescaped characters, RFC 8259 §7: the first one that needs an escape, or the end. -/
def plainEnd (p : text.Pos) : text.Pos :=
  -- At the end of the text: nothing is left to skip.
  if h : p = text.endPos then p
  -- A character the string holds as is: step over it and keep skipping.
  else if plain (p.get h) then plainEnd (p.next h)
  -- A quotation mark, a reverse solidus or a control character: stop on it.
  else p
-- Each call moves one character forward, so the position measures the recursion.
termination_by p
-- The next position is strictly after the current one.
decreasing_by exact String.Pos.lt_next

/-- Append one decimal digit to the value of the digits before it, `10 v + d`.

For example, the value 12 and the digit `7` give 127.

For a character that is not a decimal digit, the result means nothing. -/
def digitStep (value : Nat) (c : Char) : Nat :=
  -- Shift the value one decimal place to the left, then add the digit, its code point minus `0`.
  10 * value + c.toNat - '0'.toNat

/-- Read decimal digits, RFC 8259 §6: their value, their count and the position after them.

The value and the count go on from those of the digits read before. -/
def digits (p : text.Pos) (value count : Nat) : Nat × Nat × text.Pos :=
  -- At the end of the text: no digit is left to read.
  if h : p = text.endPos then (value, count, p)
  else
    let c := p.get h
    -- A digit: append it to the value, count it and read on.
    if digit c then digits (p.next h) (digitStep value c) (count + 1)
    -- Any other character ends the digits: stop on it.
    else (value, count, p)
-- Each call moves one character forward, so the position measures the recursion.
termination_by p
-- The next position is strictly after the current one.
decreasing_by exact String.Pos.lt_next

/-- Read one hexadecimal digit, RFC 8259 §7: its value and the position after it. -/
def hexDigit (p : text.Pos) : Option (Nat × text.Pos) :=
  -- At the end of the text: the digit is missing.
  if h : p = text.endPos then none
  -- `0` to `9`, `a` to `f` or `A` to `F` gives 0 to 15, and any other character fails.
  else (hexValue? (p.get h)).map fun v => (v.toNat, p.next h)

/-- Read four hexadecimal digits, RFC 8259 §7: their value and the position after them. -/
def hex4 (p : text.Pos) : Option (Nat × text.Pos) := do
  -- RFC 8259 §7: `4HEXDIG`, with the core rule `HEXDIG` of RFC 5234, Appendix B.1.
  -- §7 lets its letters A to F be uppercase or lowercase.
  --
  -- The four digits, the most significant first.
  let (a, p) ← hexDigit p
  let (b, p) ← hexDigit p
  let (c, p) ← hexDigit p
  let (d, p) ← hexDigit p
  -- The value of the four digits, `16^3 a + 16^2 b + 16 c + d`.
  --
  -- For example, `00E9` gives `16 * 14 + 9 = 233`, the code point U+00E9.
  return (4096 * a + 256 * b + 16 * c + d, p)

/-- Read what follows `\u` in a string, RFC 8259 §7: the character and the position after it.

It combines a surrogate pair into one character and refuses an unpaired surrogate. -/
def unicodeEscape (p : text.Pos) : Option (Char × text.Pos) := do
  -- RFC 8259 §7: four hexadecimal digits that encode a code point.
  let (n, rest) ← hex4 p
  -- A high surrogate, U+D800 to U+DBFF, starts a UTF-16 surrogate pair.
  --
  -- §7 escapes a character outside the Basic Multilingual Plane as such a pair, in 12 characters.
  if 0xd800 ≤ n && n < 0xdc00 then
    -- The pair goes on with `\u` and four more hexadecimal digits.
    let tail ← expect rest '\\'
    let tail ← expect tail 'u'
    let (low, tail) ← hex4 tail
    -- A low surrogate, U+DC00 to U+DFFF, completes the pair.
    if 0xdc00 ≤ low && low < 0xe000 then
      -- The code point is `0x10000 + 1024 (high - 0xD800) + (low - 0xDC00)`.
      --
      -- For example, `\uD834\uDD1E` gives U+1D11E, the G clef of §7.
      return (Char.ofNat (0x10000 + 1024 * (n - 0xd800) + low - 0xdc00), tail)
    -- Not in RFC 8259: its grammar admits an unpaired surrogate, such as `\uDEAD`.
    -- §8.2 leaves the meaning of one unpredictable, and EthLib refuses it, high or low.
    -- A Lean string holds no surrogate code point.
    else none
  -- A low surrogate with no high surrogate before it: refused for the same reason.
  else if 0xdc00 ≤ n && n < 0xe000 then none
  -- A character of the Basic Multilingual Plane is its code point.
  else return (Char.ofNat n, rest)

/-- The character that a two-character escape stands for, RFC 8259 §7. -/
def shortEscape (c : Char) : Option Char :=
  -- RFC 8259 §7: the character after the reverse solidus in `char = escape ( ... )`.
  match c with
  -- `%x22`: `\"` is the quotation mark U+0022.
  | '\x22' => some '\x22'
  -- `%x5C`: `\\` is the reverse solidus U+005C.
  | '\x5C' => some '\x5C'
  -- `%x2F`: `\/` is the solidus U+002F.
  | '\x2F' => some '\x2F'
  -- `%x62`: `\b` is the backspace U+0008.
  | '\x62' => some '\x08'
  -- `%x66`: `\f` is the form feed U+000C.
  | '\x66' => some '\x0C'
  -- `%x6E`: `\n` is the line feed U+000A.
  | '\x6E' => some '\x0A'
  -- `%x72`: `\r` is the carriage return U+000D.
  | '\x72' => some '\x0D'
  -- `%x74`: `\t` is the tab U+0009.
  | '\x74' => some '\x09'
  -- `%x75 4HEXDIG`, the escape `\uXXXX`, takes four more digits, so the Unicode escape reads it.
  --
  -- Any other character after a reverse solidus is not an escape.
  | _ => none

/-- Read a string after its opening quote, RFC 8259 §7: its characters and the next position.

The decoded characters are appended to those read before. -/
def string (fuel : Nat) (p : text.Pos) (acc : String) : Option (String × text.Pos) :=
  match fuel with
  -- Each step reads a run without an escape, then the closing quote or one escape.
  -- So the fuel bounds the count of escapes, not the length of the string.
  | 0 => none
  | n + 1 =>
    -- Copy at once the run of characters that need no escape.
    let q := plainEnd p
    let piece := text.extract p q
    let acc := if acc.isEmpty then piece else acc ++ piece
    -- At the end of the text: the closing quote is missing.
    if h : q = text.endPos then none
    else
      -- The character that ended the run, and the position after it.
      let c := q.get h
      let q := q.next h
      -- RFC 8259 §7: `string = quotation-mark *char quotation-mark`, so a quotation mark ends it.
      if c = '"' then some (acc, q)
      -- `char = escape ( ... )`: a reverse solidus starts an escape.
      else if c = '\\' then
        -- At the end of the text: the escape is cut short.
        if h : q = text.endPos then none
        -- `%x75 4HEXDIG`: `\u` and four hexadecimal digits, or a surrogate pair.
        else if q.get h = 'u' then do
          let (decoded, q) ← unicodeEscape (q.next h)
          string n q (acc.push decoded)
        -- One of the eight two-character escapes, such as `\n` for a line feed.
        else do
          let decoded ← shortEscape (q.get h)
          string n (q.next h) (acc.push decoded)
      -- `unescaped` excludes the control characters U+0000 to U+001F, so one fails.
      else none

/-- Read the optional fraction of a number, RFC 8259 §6: mantissa, digit count and next position.

The fraction digits go on from the integer part, so `12.34` gives the mantissa 1234 and 2 digits. -/
def fractionPart (p : text.Pos) (whole : Nat) : Option (Nat × Nat × text.Pos) :=
  -- RFC 8259 §6: `frac = decimal-point 1*DIGIT`.
  match expect p '.' with
  -- A decimal point: its digits continue the value of the integer part.
  | some q =>
    let (value, count, q) := digits q whole 0
    -- At least one digit must follow the decimal point.
    if count = 0 then none else some (value, count, q)
  -- No decimal point: the mantissa is the integer part, with no fraction digit.
  | none => some (whole, 0, p)

/-- Read the optional exponent of a number, RFC 8259 §6: its value and the position after it. -/
def exponentPart (p : text.Pos) : Option (Int × text.Pos) :=
  -- RFC 8259 §6: `exp = e [ minus / plus ] 1*DIGIT`, with `e = %x65 / %x45`.
  match expect p 'e' <|> expect p 'E' with
  -- An `e` or an `E`: an exponent follows.
  | some q =>
    -- A minus sign, or else a plus sign, may come before the digits.
    let minus := expect q '-'
    let q := minus.getD ((expect q '+').getD q)
    let (value, count, q) := digits q 0 0
    -- At least one digit must follow.
    if count = 0 then none
    -- A minus sign makes the exponent negative, so `e-07` gives -7.
    else some ((if minus.isSome then -(value : Int) else value), q)
  -- No exponent: the power of ten is 0.
  | none => some (0, p)

/-- Read a JSON number, RFC 8259 §6: its exact value and the position after it. -/
def number (p : text.Pos) : Option (Number × text.Pos) := do
  -- RFC 8259 §6: `number = [ minus ] int [ frac ] [ exp ]`.
  --
  -- An optional minus sign.
  let minus := expect p '-'
  let negative := minus.isSome
  let p := minus.getD p
  -- `int = zero / ( digit1-9 *DIGIT )`: one digit at least, and a leading zero only in 0 itself.
  let zero := (expect p '0').isSome
  let (whole, wholeCount, p) := digits p 0 0
  -- No digit, or a leading zero before more digits such as `012`: not a number.
  if wholeCount = 0 || (zero && wholeCount > 1) then none else do
  -- The optional fraction, whose digits extend the mantissa.
  let (mantissa, fractionCount, p) ← fractionPart p whole
  -- The optional exponent.
  let (exponent, p) ← exponentPart p
  -- The value is `m * 10^(x - f)`, for `m` the digits of the integer and the fraction together.
  -- `x` is the exponent and `f` the count of fraction digits, so no precision is lost.
  --
  -- For example, `-1.25e3` gives `-125 * 10^(3 - 2)`.
  return ({ mantissa := if negative then -(mantissa : Int) else mantissa
            exponent := exponent - fractionCount }, p)

mutual

/-- Read one JSON value, RFC 8259 §3: the value and the position after it. -/
def value (fuel : Nat) (p : text.Pos) : Option (Value × text.Pos) :=
  match fuel with
  -- No fuel left: the read fails.
  | 0 => none
  | n + 1 =>
    -- RFC 8259 §2: whitespace may come before a value.
    let p := skipWhitespace p
    -- At the end of the text: the value is missing.
    if h : p = text.endPos then none
    else
      -- The first character of the value decides its kind.
      let c := p.get h
      let q := p.next h
      -- §3: `value = false / null / true / object / array / number / string`.
      -- A string, §7.
      if c = '"' then do
        let (content, q) ← string n q ""
        return (.str content, q)
      -- An object, §4, `begin-object` with the whitespace after it.
      else if c = '{' then do
        let (members, q) ← object n (skipWhitespace q) [] true
        return (.obj members, q)
      -- An array, §5, `begin-array` with the whitespace after it.
      else if c = '[' then do
        let (items, q) ← array n (skipWhitespace q) [] true
        return (.arr items, q)
      -- The literal name `true`, §3, in lowercase.
      else if c = 't' then do
        let q ← expect (← expect (← expect q 'r') 'u') 'e'
        return (.bool true, q)
      -- The literal name `false`, §3, in lowercase.
      else if c = 'f' then do
        let q ← expect (← expect (← expect (← expect q 'a') 'l') 's') 'e'
        return (.bool false, q)
      -- The literal name `null`, §3, in lowercase.
      else if c = 'n' then do
        let q ← expect (← expect (← expect q 'u') 'l') 'l'
        return (.null, q)
      -- Otherwise a number, §6, read from its first character.
      else do
        let (num, q) ← number p
        return (.num num, q)

/-- Read an object after its opening brace, RFC 8259 §4: its members and the next position.

The members read so far come newest first, with a flag that is true while there is none. -/
def object (fuel : Nat) (p : text.Pos) (acc : List (String × Value)) (empty : Bool) :
    Option (List (String × Value) × text.Pos) :=
  match fuel with
  -- No fuel left: the read fails.
  | 0 => none
  | n + 1 =>
    -- At the end of the text: the closing brace is missing.
    if h : p = text.endPos then none
    else
      let c := p.get h
      let q := p.next h
      -- RFC 8259 §4: `object = begin-object [ member *( value-separator member ) ] end-object`.
      --
      -- `end-object` here closes `{}`, and fails after a `value-separator`, as in `{"a": 1,}`.
      if c = '}' then if empty then some (acc.reverse, q) else none
      -- `member = string name-separator value`: the name comes first.
      else if c = '"' then do
        let (key, q) ← string n q ""
        -- `name-separator`: a colon, with whitespace allowed before it.
        let q ← expect (skipWhitespace q) ':'
        -- The value of the member, which skips the whitespace before it.
        let (item, q) ← value n q
        -- Whitespace may follow the value.
        let q := skipWhitespace q
        -- At the end of the text: the closing brace is missing.
        if h : q = text.endPos then none
        else
          let c := q.get h
          -- `end-object` after the last member.
          if c = '}' then some (((key, item) :: acc).reverse, q.next h)
          -- `value-separator`, then another member.
          else if c = ',' then object n (skipWhitespace (q.next h)) ((key, item) :: acc) false
          -- Any other character after a member: not an object.
          else none
      -- Any other character where a member should start: not an object.
      else none

/-- Read an array after its opening bracket, RFC 8259 §5: its items and the next position.

The items read so far come newest first, with a flag that is true while there is none. -/
def array (fuel : Nat) (p : text.Pos) (acc : List Value) (empty : Bool) :
    Option (List Value × text.Pos) :=
  match fuel with
  -- No fuel left: the read fails.
  | 0 => none
  | n + 1 =>
    -- At the end of the text: the closing bracket is missing.
    if h : p = text.endPos then none
    -- RFC 8259 §5: `array = begin-array [ value *( value-separator value ) ] end-array`.
    --
    -- `end-array` here closes `[]`, and fails after a `value-separator`, as in `[1,]`.
    else if p.get h = ']' then if empty then some (acc.reverse, p.next h) else none
    else do
      -- The next item, which skips the whitespace before it.
      let (item, q) ← value n p
      -- Whitespace may follow the item.
      let q := skipWhitespace q
      -- At the end of the text: the closing bracket is missing.
      if h : q = text.endPos then none
      else
        let c := q.get h
        -- `end-array` after the last value.
        if c = ']' then some ((item :: acc).reverse, q.next h)
        -- `value-separator`, then another value.
        else if c = ',' then array n (skipWhitespace (q.next h)) (item :: acc) false
        -- Any other character after an item: not an array.
        else none

end

/-- The value of a text that matches `JSON-text = ws value ws`, RFC 8259 §2, or nothing.

A text with an unpaired surrogate escape, which the grammar admits, reads as nothing. -/
def read (text : String) : Option Value := do
  -- Fuel `2 n + 1` for `n` characters: each `begin-array` or `begin-object` spends two steps.
  --
  -- That fuel reads every JSON text without an unpaired surrogate, so no nesting limit applies.
  --
  -- The leading `ws`, then `value`.
  let (document, rest) ← value (2 * text.length + 1) text.startPos
  -- The trailing `ws`, then the end of the text.
  if skipWhitespace rest = text.endPos then some document else none

end EthLib.Base.Json
