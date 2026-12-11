module

public import EthLib.Base.Proofs.Models.Rfc8259
public import EthLib.Base.Proofs.Json.Escape
public import EthLib.Base.Proofs.Json.Number
import Mathlib.Data.List.TakeWhile

/-!
# Proofs: the JSON reader returns values of the grammar of RFC 8259

When the reader returns a value for a text, the model of [RFC 8259][rfc] derives the text with it.

So the reader accepts no text outside the grammar of the model, which has no lone surrogate escape.

No theorem here shows that the reader returns a value for every text of the model.

[rfc]: https://www.rfc-editor.org/rfc/rfc8259#section-2
-/

@[expose] public section

namespace EthLib.Base.Json

open EthLib.Base.Models

variable {text : String}

/-! ## The value of the model that the reader returns -/

mutual

/-- A value of the reader as a value of the model. -/
def Value.toModel (value : Value) : Rfc8259.Json :=
  match value with
  | .null => .null
  | .bool b => .bool b
  | .num n => .number n.mantissa n.exponent
  | .str s => .string s.toList
  | .arr items => .array (toModelItems items)
  | .obj members => .object (toModelMembers members)
termination_by structural value

/-- The items of an array as values of the model, in order. -/
def toModelItems (items : List Value) : List Rfc8259.Json :=
  match items with
  | [] => []
  | item :: rest => item.toModel :: toModelItems rest
termination_by structural items

/-- The members of an object as members of the model, in order. -/
def toModelMembers (members : List (String × Value)) : List (List Char × Rfc8259.Json) :=
  match members with
  | [] => []
  | (name, value) :: rest => (name.toList, value.toModel) :: toModelMembers rest
termination_by structural members

end

/-! ## Whitespace -/

/-- A list is whitespace of the model exactly when the reader calls each character whitespace. -/
theorem ws_iff_forall_whitespace {cs : List Char} :
    Rfc8259.Ws cs ↔ ∀ c ∈ cs, whitespace c = true := by
  simp [Rfc8259.Ws, whitespace, or_assoc]

/-- The whitespace that starts a list is whitespace of the model. -/
theorem ws_takeWhile_whitespace (cs : List Char) : Rfc8259.Ws (cs.takeWhile whitespace) :=
  ws_iff_forall_whitespace.mpr fun _ mem => List.mem_takeWhile_imp mem

/-- Whitespace of the model, then whitespace of the model, is whitespace of the model. -/
private theorem ws_append {a b : List Char} (first : Rfc8259.Ws a) (second : Rfc8259.Ws b) :
    Rfc8259.Ws (a ++ b) :=
  fun c mem => (List.mem_append.mp mem).elim (first c) (second c)

/-- The empty list is whitespace of the model. -/
private theorem ws_nil : Rfc8259.Ws [] := fun _ mem => nomatch mem

/-- The whitespace skipped at a position is whitespace of the model, before what is left. -/
private theorem exists_ws_skipWhitespace (p : text.Pos) :
    ∃ ws, Rfc8259.Ws ws ∧ after p = ws ++ after (skipWhitespace p) :=
  ⟨(after p).takeWhile whitespace, ws_takeWhile_whitespace _,
    by rw [after_skipWhitespace, List.takeWhile_append_dropWhile]⟩

/-! ## Numbers -/

/-- A character is a digit of the reader exactly when it is one of the model. -/
private theorem digit_iff {c : Char} : digit c = true ↔ Rfc8259.Digit c := by
  simp [digit, Rfc8259.Digit]

/-- A character that may come next is read, or the position stays where it is. -/
private theorem after_getD_expect (p : text.Pos) (c : Char) :
    after p = (if (expect p c).isSome then [c] else []) ++ after ((expect p c).getD p) := by
  rcases expect_cases p c with ⟨q, read, eq⟩ | ⟨read, -⟩
  · simp [read, eq]
  · simp [read]

/-- The letter of an exponent is read, in either case, or none comes next. -/
private theorem marker_cases (p : text.Pos) :
    (∃ letter q, (letter = 'e' ∨ letter = 'E') ∧ (expect p 'e' <|> expect p 'E') = some q ∧
        after p = letter :: after q) ∨
      (expect p 'e' <|> expect p 'E') = none := by
  rcases expect_cases p 'e' with ⟨q, read, eq⟩ | ⟨read, -⟩
  · exact .inl ⟨'e', q, .inl rfl, by simp [read], eq⟩
  · rcases expect_cases p 'E' with ⟨q, upper, eq⟩ | ⟨upper, -⟩
    · exact .inl ⟨'E', q, .inr rfl, by simp [read, upper], eq⟩
    · exact .inr (by simp [read, upper])

/-- The sign of an exponent is a minus sign, a plus sign or none, and the digits follow it. -/
private theorem exponentSign_cases {letter : Char} (isLetter : letter = 'e' ∨ letter = 'E')
    (q : text.Pos) :
    ∃ sign, after q = sign ++ after ((expect q '-').getD ((expect q '+').getD q)) ∧
      ∀ ds, Rfc8259.Digits ds → Rfc8259.Exp (letter :: sign ++ ds)
        (if (expect q '-').isSome then -(Rfc8259.decimal ds : Int) else Rfc8259.decimal ds) := by
  rcases expect_cases q '-' with ⟨r, minus, eq⟩ | ⟨minus, -⟩
  · exact ⟨['-'], by simpa [minus] using eq, fun _ ds => by simpa [minus] using .minus isLetter ds⟩
  · rcases expect_cases q '+' with ⟨r, plus, eq⟩ | ⟨plus, -⟩
    · exact ⟨['+'], by simpa [minus, plus] using eq,
        fun _ ds => by simpa [minus] using .plus isLetter ds⟩
    · exact ⟨[], by simp [minus, plus], fun _ ds => by simpa [minus] using .unsigned isLetter ds⟩

/-- The run of digits at a position is one digit or more of the model when it is not empty. -/
private theorem digits_takeWhile {cs : List Char} (some : (cs.takeWhile digit).length ≠ 0) :
    Rfc8259.Digits (cs.takeWhile digit) :=
  ⟨fun empty => some (by rw [empty]; rfl), fun _ mem => digit_iff.mp (List.mem_takeWhile_imp mem)⟩

/-- The model reads decimal digits in base 10, as the core library does. -/
private theorem decimal_eq (ds : List Char) : Rfc8259.decimal ds = Nat.ofDigitChars 10 ds 0 := by
  rw [Nat.ofDigitChars_eq_foldl]
  rfl

/-- The value that the reader gives a run of digits is its value in the model. -/
private theorem foldl_digitStep_takeWhile (cs : List Char) :
    (cs.takeWhile digit).foldl digitStep 0 = Rfc8259.decimal (cs.takeWhile digit) := by
  rw [decimal_eq]
  exact foldl_digitStep_eq_ofDigitChars (fun _ mem => List.mem_takeWhile_imp mem) 0

/-- An exponent that the reader returns is an exponent of the model. -/
private theorem exponentPart_eq_some {p q : text.Pos} {x : Int}
    (h : exponentPart p = some (x, q)) : ∃ e, Rfc8259.Exp e x ∧ after p = e ++ after q := by
  unfold exponentPart at h
  rcases marker_cases p with ⟨letter, q1, isLetter, marked, eq1⟩ | marked
  · obtain ⟨sign, eq2, exp⟩ := exponentSign_cases isLetter q1
    obtain ⟨q3, read, eq3⟩ := digits_eq ((expect q1 '-').getD ((expect q1 '+').getD q1)) 0 0
    simp only [marked, read, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have run := List.takeWhile_append_dropWhile (p := digit)
        (l := after ((expect q1 '-').getD ((expect q1 '+').getD q1)))
      rw [← eq3] at run
      rw [foldl_digitStep_takeWhile]
      exact ⟨_, exp _ (digits_takeWhile some), by simp [eq1, eq2, run]⟩
  · simp only [marked, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], .none, by simp⟩

/-- A fraction that the reader returns is a fraction of the model, with the value of its digits. -/
private theorem fractionPart_eq_some {p q : text.Pos} {whole mantissa count : Nat}
    (h : fractionPart p whole = some (mantissa, count, q)) :
    ∃ f fd, Rfc8259.Frac f fd ∧ after p = f ++ after q ∧ (∀ c ∈ fd, digit c = true) ∧
      mantissa = fd.foldl digitStep whole ∧ count = fd.length := by
  unfold fractionPart at h
  rcases expect_cases p '.' with ⟨q1, read, eq1⟩ | ⟨read, -⟩
  · obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    simp only [read, readDigits, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have run := List.takeWhile_append_dropWhile (p := digit) (l := after q1)
      rw [← eq2] at run
      exact ⟨_, _, .some (digits_takeWhile some), by simp [eq1, run],
        fun _ mem => List.mem_takeWhile_imp mem, rfl, rfl⟩
  · simp only [read, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], [], .none, by simp, by simp, rfl, rfl⟩

/-- The mantissa that the reader builds is the value of the digits in the model. -/
private theorem foldl_digitStep_append {whole fd : List Char}
    (wholeDigits : ∀ c ∈ whole, digit c = true) (fdDigits : ∀ c ∈ fd, digit c = true) :
    fd.foldl digitStep (whole.foldl digitStep 0) = Rfc8259.decimal (whole ++ fd) := by
  rw [foldl_digitStep_eq_ofDigitChars fdDigits, foldl_digitStep_eq_ofDigitChars wholeDigits,
    ← Nat.ofDigitChars_append, decimal_eq]

/-- The characters that the reader reads for a number match the number rule of the model.

The model gives that number the mantissa and the exponent that the reader returns. -/
theorem exists_number_of_number_eq_some {p q : text.Pos} {n : Number}
    (h : number p = some (n, q)) :
    ∃ cs, after p = cs ++ after q ∧ Rfc8259.Number cs n.mantissa n.exponent := by
  unfold number at h
  have eq1 := after_getD_expect p '-'
  obtain ⟨p2, read, eq2⟩ := digits_eq ((expect p '-').getD p) 0 0
  simp only [read, Nat.zero_add] at h
  split at h
  · cases h
  · rename_i ok
    obtain ⟨⟨mantissa, count, p3⟩, readFraction, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x, p4⟩, readExponent, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨f, fd, frac, eq3, fdDigits, rfl, rfl⟩ := fractionPart_eq_some readFraction
    obtain ⟨e, exp, eq4⟩ := exponentPart_eq_some readExponent
    have run := List.takeWhile_append_dropWhile (p := digit) (l := after ((expect p '-').getD p))
    rw [← eq2, eq3, eq4, ← List.append_assoc] at run
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at ok
    -- The digits read are an integer part: a leading zero is the number zero alone.
    have int : Rfc8259.IntPart ((after ((expect p '-').getD p)).takeWhile digit) := by
      by_cases zero : ((after ((expect p '-').getD p)).takeWhile digit).head? = some '0'
      · left
        obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp zero
        obtain ⟨_, found, -⟩ := expect_of_after (c := '0') (by rw [← run, eq]; rfl)
        have short := ok.2 (by rw [found]; rfl)
        rw [eq] at short ⊢
        simp only [List.length_cons] at short
        rw [List.length_eq_zero_iff.mp (by omega : rest.length = 0)]
      · exact .inr ⟨digits_takeWhile ok.1, zero⟩
    have value := foldl_digitStep_append
      (whole := (after ((expect p '-').getD p)).takeWhile digit)
      (fun _ mem => List.mem_takeWhile_imp mem) fdDigits
    cases negative : (expect p '-').isSome
    · refine ⟨(after ((expect p '-').getD p)).takeWhile digit ++ f ++ e, ?_, ?_⟩
      · rw [eq1, negative]
        simpa using run.symm
      · simp only [Bool.false_eq_true, ↓reduceIte, value]
        exact .positive int frac exp
    · refine ⟨'-' :: (after ((expect p '-').getD p)).takeWhile digit ++ f ++ e, ?_, ?_⟩
      · rw [eq1, negative]
        simpa using run.symm
      · simp only [↓reduceIte, value]
        exact .negative int frac exp

/-! ## The reader returns values of the model -/

/-- A value that the reader returns is a value of the model after whitespace. -/
private def ValueSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {v : Value}, value fuel p = some (v, q) →
    ∃ ws cs, Rfc8259.Ws ws ∧ after p = ws ++ cs ++ after q ∧ Rfc8259.Value cs v.toModel

/-- The items that the reader returns for the rest of an array are values of the model.

They come after whitespace and before the closing bracket.

There are none only in an array without a value. -/
private def ArraySound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc items : List Value} {empty : Bool},
    array fuel p acc empty = some (items, q) →
    ∃ ws cs closing rest, Rfc8259.Ws ws ∧ Rfc8259.Structural ']' closing ∧
      after p = ws ++ cs ++ closing ++ after q ∧ items = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Values cs (toModelItems rest))

/-- The members that the reader returns for the rest of an object are members of the model.

They come before the closing brace.

There are none only in an object without a member. -/
private def ObjectSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc members : List (String × Value)} {empty : Bool},
    object fuel p acc empty = some (members, q) →
    ∃ cs closing rest, Rfc8259.Structural '}' closing ∧
      after p = cs ++ closing ++ after q ∧ members = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Members cs (toModelMembers rest))

/-- One more unit of fuel keeps what the reader of an array returns in the model. -/
private theorem arraySound_succ {n : Nat} (values : ValueSound text n)
    (arrays : ArraySound text n) : ArraySound text (n + 1) := by
  intro p q acc items empty h
  rw [array] at h
  split at h
  · cases h
  · rename_i notEnd
    split at h
    · -- A closing bracket here ends an array without a value.
      rename_i bracket
      split at h
      · rename_i isEmpty
        obtain ⟨rfl, rfl⟩ : acc.reverse = items ∧ p.next notEnd = q := by simpa using h
        refine ⟨[], [], [']'], [], ws_nil, ⟨[], [], ws_nil, ws_nil, rfl⟩, ?_, by simp,
          .inl ⟨rfl, rfl, isEmpty⟩⟩
        rw [after_eq_get_cons notEnd, bracket]
        rfl
      · cases h
    · -- Otherwise a value comes first, then whitespace.
      obtain ⟨⟨item, q1⟩, read, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      obtain ⟨ws, cs1, space, eq1, first⟩ := values read
      obtain ⟨w1, space1, eq2⟩ := exists_ws_skipWhitespace q1
      split at h
      · cases h
      · rename_i notEnd2
        split at h
        · -- A closing bracket ends the array after its last value.
          rename_i bracket
          obtain ⟨rfl, rfl⟩ : (item :: acc).reverse = items ∧ _ = q := by simpa using h
          refine ⟨ws, cs1, w1 ++ [']'], [item], space, ⟨w1, [], space1, ws_nil, rfl⟩, ?_,
            by simp, .inr (.one first)⟩
          rw [eq1, eq2, after_eq_get_cons notEnd2, bracket]
          simp
        · split at h
          · -- A comma, then the other values.
            rename_i comma
            obtain ⟨w2, space2, eq3⟩ :=
              exists_ws_skipWhitespace ((skipWhitespace q1).next notEnd2)
            obtain ⟨ws2, cs2, closing, rest, space3, close, eq4, rfl, more⟩ := arrays h
            rcases more with ⟨-, -, absurd⟩ | more
            · cases absurd
            · refine ⟨ws, cs1 ++ (w1 ++ ',' :: (w2 ++ ws2)) ++ cs2, closing, item :: rest, space,
                close, ?_, by simp,
                .inr (.cons first ⟨w1, w2 ++ ws2, space1, ws_append space2 space3, rfl⟩ more)⟩
              rw [eq1, eq2, after_eq_get_cons notEnd2, comma, eq3, eq4]
              simp
          · cases h

/-- One more unit of fuel keeps what the reader of an object returns in the model. -/
private theorem objectSound_succ {n : Nat} (values : ValueSound text n)
    (objects : ObjectSound text n) : ObjectSound text (n + 1) := by
  intro p q acc members empty h
  rw [object] at h
  split at h
  · cases h
  · rename_i notEnd
    dsimp only at h
    split at h
    · -- A closing brace here ends an object without a member.
      rename_i brace
      split at h
      · rename_i isEmpty
        obtain ⟨rfl, rfl⟩ : acc.reverse = members ∧ p.next notEnd = q := by simpa using h
        refine ⟨[], ['}'], [], ⟨[], [], ws_nil, ws_nil, rfl⟩, ?_, by simp,
          .inl ⟨rfl, rfl, isEmpty⟩⟩
        rw [after_eq_get_cons notEnd, brace]
        rfl
      · cases h
    · split at h
      · -- Otherwise a member comes first: a string, a colon and a value, then whitespace.
        rename_i quote
        obtain ⟨⟨key, q1⟩, readKey, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        obtain ⟨ks, name, eq1, chars, rfl⟩ := exists_chars_of_string_eq_some n readKey
        obtain ⟨w1, space1, eq2⟩ := exists_ws_skipWhitespace q1
        obtain ⟨q2, eq3, h⟩ := exists_of_expect_bind_eq_some h
        obtain ⟨⟨item, q3⟩, readValue, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        obtain ⟨w2, cs1, space2, eq4, first⟩ := values readValue
        obtain ⟨w3, space3, eq5⟩ := exists_ws_skipWhitespace q3
        have member := chars
        have colon : Rfc8259.Structural ':' (w1 ++ ':' :: w2) := ⟨w1, w2, space1, space2, rfl⟩
        split at h
        · cases h
        · rename_i notEnd2
          split at h
          · -- A closing brace ends the object after its last member.
            rename_i brace
            obtain ⟨rfl, rfl⟩ :
                (("" ++ String.ofList name, item) :: acc).reverse = members ∧ _ = q := by
              simpa using h
            refine ⟨'"' :: ks ++ '"' :: (w1 ++ ':' :: w2) ++ cs1, w3 ++ ['}'],
              [("" ++ String.ofList name, item)], ⟨w3, [], space3, ws_nil, rfl⟩, ?_, by simp,
              .inr ?_⟩
            · rw [after_eq_get_cons notEnd, quote, eq1, eq2, eq3, eq4, eq5,
                after_eq_get_cons notEnd2, brace]
              simp
            · simpa [toModelMembers] using Rfc8259.Members.one member colon first
          · split at h
            · -- A comma, then the other members.
              rename_i comma
              obtain ⟨w4, space4, eq6⟩ :=
                exists_ws_skipWhitespace ((skipWhitespace q3).next notEnd2)
              obtain ⟨cs2, closing, rest, close, eq7, rfl, more⟩ := objects h
              rcases more with ⟨-, -, absurd⟩ | more
              · cases absurd
              · refine ⟨'"' :: ks ++ '"' :: (w1 ++ ':' :: w2) ++ cs1 ++ (w3 ++ ',' :: w4) ++ cs2,
                  closing, ("" ++ String.ofList name, item) :: rest, close, ?_, by simp,
                  .inr ?_⟩
                · rw [after_eq_get_cons notEnd, quote, eq1, eq2, eq3, eq4, eq5,
                    after_eq_get_cons notEnd2, comma, eq6, eq7]
                  simp
                · simpa [toModelMembers] using
                    Rfc8259.Members.cons member colon first ⟨w3, w4, space3, space4, rfl⟩ more
            · cases h
      · cases h

/-- One more unit of fuel keeps what the reader of a value returns in the model. -/
private theorem valueSound_succ {n : Nat} (arrays : ArraySound text n)
    (objects : ObjectSound text n) : ValueSound text (n + 1) := by
  intro p q v h
  rw [value] at h
  obtain ⟨w0, space0, eq0⟩ := exists_ws_skipWhitespace p
  dsimp only at h
  split at h
  · cases h
  · rename_i notEnd
    have start := after_eq_get_cons notEnd
    obtain ⟨w1, space1, eq1⟩ := exists_ws_skipWhitespace ((skipWhitespace p).next notEnd)
    split at h
    · -- A string.
      rename_i quote
      obtain ⟨⟨content, q1⟩, readString, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ks, chars, eq2, un, rfl⟩ := exists_chars_of_string_eq_some n readString
      refine ⟨w0, '"' :: ks ++ ['"'], space0, by rw [eq0, start, quote, eq2]; simp, ?_⟩
      simpa [Value.toModel] using Rfc8259.Value.string (un)
    · split at h
      · -- An object.
        rename_i brace
        obtain ⟨⟨members, q1⟩, readObject, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨cs, closing, rest, close, eq2, rfl, more⟩ := objects readObject
        have opening : Rfc8259.Structural '{' ('{' :: w1) := ⟨[], w1, ws_nil, space1, rfl⟩
        rcases more with ⟨rfl, rfl, -⟩ | more
        · refine ⟨w0, '{' :: w1 ++ closing, space0, by rw [eq0, start, brace, eq1, eq2]; simp, ?_⟩
          simpa [Value.toModel, toModelMembers] using Rfc8259.Value.emptyObject opening close
        · refine ⟨w0, '{' :: w1 ++ cs ++ closing, space0,
            by rw [eq0, start, brace, eq1, eq2]; simp, ?_⟩
          simpa [Value.toModel] using Rfc8259.Value.object opening more close
      · split at h
        · -- An array.
          rename_i bracket
          obtain ⟨⟨items, q1⟩, readArray, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w2, cs, closing, rest, space2, close, eq2, rfl, more⟩ := arrays readArray
          have opening : Rfc8259.Structural '[' ('[' :: (w1 ++ w2)) :=
            ⟨[], w1 ++ w2, ws_nil, ws_append space1 space2, rfl⟩
          rcases more with ⟨rfl, rfl, -⟩ | more
          · refine ⟨w0, '[' :: (w1 ++ w2) ++ closing, space0,
              by rw [eq0, start, bracket, eq1, eq2]; simp, ?_⟩
            simpa [Value.toModel, toModelItems] using Rfc8259.Value.emptyArray opening close
          · refine ⟨w0, '[' :: (w1 ++ w2) ++ cs ++ closing, space0,
              by rw [eq0, start, bracket, eq1, eq2]; simp, ?_⟩
            simpa [Value.toModel] using Rfc8259.Value.array opening more close
        · split at h
          · -- The literal name of true.
            rename_i letter
            obtain ⟨q1, e1, h⟩ := exists_of_expect_bind_eq_some h
            obtain ⟨q2, e2, h⟩ := exists_of_expect_bind_eq_some h
            obtain ⟨q3, e3, h⟩ := exists_of_expect_bind_eq_some h
            obtain ⟨rfl, rfl⟩ : Value.bool true = v ∧ q3 = q := by simpa using h
            exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .trueName⟩
          · split at h
            · -- The literal name of false.
              rename_i letter
              obtain ⟨q1, e1, h⟩ := exists_of_expect_bind_eq_some h
              obtain ⟨q2, e2, h⟩ := exists_of_expect_bind_eq_some h
              obtain ⟨q3, e3, h⟩ := exists_of_expect_bind_eq_some h
              obtain ⟨q4, e4, h⟩ := exists_of_expect_bind_eq_some h
              obtain ⟨rfl, rfl⟩ : Value.bool false = v ∧ q4 = q := by simpa using h
              exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3, e4]; simp, .falseName⟩
            · split at h
              · -- The literal name of null.
                rename_i letter
                obtain ⟨q1, e1, h⟩ := exists_of_expect_bind_eq_some h
                obtain ⟨q2, e2, h⟩ := exists_of_expect_bind_eq_some h
                obtain ⟨q3, e3, h⟩ := exists_of_expect_bind_eq_some h
                obtain ⟨rfl, rfl⟩ : Value.null = v ∧ q3 = q := by simpa using h
                exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .nullName⟩
              · -- Otherwise a number.
                obtain ⟨⟨num, q1⟩, readNumber, h⟩ := Option.bind_eq_some_iff.mp h
                simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨cs, eq2, isNumber⟩ := exists_number_of_number_eq_some readNumber
                exact ⟨w0, cs, space0, by rw [eq0, eq2]; simp, .number isNumber⟩

/-- At any fuel, what the three readers return is in the model. -/
private theorem sound (text : String) :
    ∀ fuel, ValueSound text fuel ∧ ArraySound text fuel ∧ ObjectSound text fuel
  | 0 => ⟨fun h => by simp [value] at h, fun h => by simp [array] at h,
      fun h => by simp [object] at h⟩
  | n + 1 =>
    have ⟨values, arrays, objects⟩ := sound text n
    ⟨valueSound_succ arrays objects, arraySound_succ values arrays,
      objectSound_succ values objects⟩

/-- When the reader returns a value for a text, the model derives the text with that value. -/
theorem jsonText_of_read {text : String} {v : Value} (h : read text = some v) :
    Rfc8259.JsonText text.toList v.toModel := by
  unfold read at h
  obtain ⟨⟨document, rest⟩, readValue, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i atEnd
    obtain rfl : document = v := by simpa using h
    obtain ⟨ws, cs, space, eq, isValue⟩ := (sound text _).1 readValue
    obtain ⟨trailing, space2, eq2⟩ := exists_ws_skipWhitespace rest
    rw [atEnd, after_eq_nil_iff.mpr rfl, List.append_nil] at eq2
    exact ⟨ws, cs, trailing, space, isValue, space2, by rw [← after_startPos, eq, eq2]⟩
  · cases h

end EthLib.Base.Json
