module

public import EthLib.Base.Proofs.Models.Rfc8259
public import EthLib.Base.Proofs.Json.Escape
public import EthLib.Base.Proofs.Json.Number
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.TakeWhile
import EthLib.Base.Proofs.List

/-!
# Proofs: the JSON reader reads the grammar of RFC 8259

The reader returns a value for a text exactly when the model of [RFC 8259][rfc] derives the text.

The model then derives the text with that value, and with no other.

So the reader returns a value for each text of the model, and for no other text.

The model has no lone surrogate escape, which the grammar of §7 admits.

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

mutual

/-- Two values of the reader that are one value of the model are equal. -/
theorem Value.toModel_injective : Function.Injective Value.toModel
  | .null, b, h => by cases b <;> simp [Value.toModel] at h ⊢
  | .bool _, b, h => by cases b <;> simp_all [Value.toModel]
  | .num ⟨mantissa, exponent⟩, b, h => by
    cases b with
    | num other => obtain ⟨_, _⟩ := other; simp_all [Value.toModel]
    | _ => simp [Value.toModel] at h
  | .str _, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.string.injEq] at h
    rw [String.toList_inj.mp h]
  | .arr items, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.array.injEq] at h
    rw [toModelItems_injective h]
  | .obj members, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.object.injEq] at h
    rw [toModelMembers_injective h]

/-- Two lists of items that are one list of values of the model are equal. -/
theorem toModelItems_injective : Function.Injective toModelItems
  | [], b, h => by cases b <;> simp [toModelItems] at h ⊢
  | item :: rest, b, h => by
    cases b <;> simp only [toModelItems, reduceCtorEq, List.cons.injEq] at h
    rw [Value.toModel_injective h.1, toModelItems_injective h.2]

/-- Two lists of members that are one list of members of the model are equal. -/
theorem toModelMembers_injective : Function.Injective toModelMembers
  | [], b, h => by
    cases b with
    | nil => rfl
    | cons member _ => obtain ⟨_, _⟩ := member; simp [toModelMembers] at h
  | (name, value) :: rest, b, h => by
    cases b with
    | nil => simp [toModelMembers] at h
    | cons member others =>
      obtain ⟨other, second⟩ := member
      simp only [toModelMembers, List.cons.injEq, Prod.mk.injEq] at h
      rw [String.toList_inj.mp h.1.1, Value.toModel_injective h.1.2, toModelMembers_injective h.2]

end

/-! ## Whitespace -/

/-- A list is whitespace of the model exactly when the reader calls each character whitespace. -/
theorem ws_iff_forall_whitespace {cs : List Char} :
    Rfc8259.Ws cs ↔ ∀ c ∈ cs, whitespace c = true := by
  simp [Rfc8259.Ws, whitespace, or_assoc]

/-- The whitespace that starts a list is whitespace of the model. -/
theorem ws_takeWhile_whitespace (cs : List Char) : Rfc8259.Ws (cs.takeWhile whitespace) :=
  ws_iff_forall_whitespace.mpr fun _ mem => List.mem_takeWhile_imp mem

/-- Dropping whitespace drops whitespace of the model that comes first. -/
private theorem dropWhile_ws_append {ws : List Char} (space : Rfc8259.Ws ws) (cs : List Char) :
    (ws ++ cs).dropWhile whitespace = cs.dropWhile whitespace :=
  List.dropWhile_append_of_pos (ws_iff_forall_whitespace.mp space)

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
theorem decimal_eq_ofDigitChars (ds : List Char) :
    Rfc8259.decimal ds = Nat.ofDigitChars 10 ds 0 := by
  rw [Nat.ofDigitChars_eq_foldl]
  rfl

/-- The value that the reader gives a run of digits is its value in the model. -/
private theorem foldl_digitStep_takeWhile (cs : List Char) :
    (cs.takeWhile digit).foldl digitStep 0 = Rfc8259.decimal (cs.takeWhile digit) := by
  rw [decimal_eq_ofDigitChars]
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
    ← Nat.ofDigitChars_append, decimal_eq_ofDigitChars]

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

/-! ## The reader reads the numbers of the model -/

/-- The next character is no digit, no decimal point and no exponent letter, or the text ends.

The reader of a number stops before such a character. -/
def EndsNumber (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

/-- The characters that may follow a value: whitespace, a comma, or a closing bracket or brace.

The end of the text may follow it too. -/
private def Follows (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, whitespace c = true ∨ c = ',' ∨ c = ']' ∨ c = '}'

/-- A character that may follow a value continues no number. -/
private theorem Follows.endsNumber {rest : List Char} (follows : Follows rest) :
    EndsNumber rest := by
  intro c mem
  have cases := follows c mem
  simp only [whitespace, Bool.or_eq_true, decide_eq_true_eq] at cases
  rcases cases with ((((rfl | rfl) | rfl) | rfl) | rfl | rfl | rfl) <;> decide

/-- An exponent of the model starts with no digit and no decimal point. -/
private theorem head_exp {e tail : List Char} {x : Int} (exp : Rfc8259.Exp e x)
    (stop : EndsNumber tail) :
    ∀ c ∈ (e ++ tail).head?, digit c = false ∧ c ≠ '.' := by
  cases exp with
  | none => exact fun c mem => ⟨(stop c mem).1, (stop c mem).2.1⟩
  | unsigned letter _ | plus letter _ | minus letter _ =>
    intro c mem
    obtain rfl : _ = c := by simpa using mem
    rcases letter with rfl | rfl <;> decide

/-- A fraction of the model starts with no digit. -/
private theorem head_frac {f fd tail : List Char} (frac : Rfc8259.Frac f fd)
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.') :
    ∀ c ∈ (f ++ tail).head?, digit c = false := by
  cases frac with
  | none => exact fun c mem => (stop c mem).1
  | some _ =>
    intro c mem
    obtain rfl : _ = c := by simpa using mem
    decide

/-- The letter of an exponent that comes next is read, in either case. -/
private theorem marker_of_after {p : text.Pos} {letter : Char} {rest : List Char}
    (isLetter : letter = 'e' ∨ letter = 'E') (eq : after p = letter :: rest) :
    ∃ q, (expect p 'e' <|> expect p 'E') = some q ∧ after q = rest := by
  rcases isLetter with rfl | rfl
  · obtain ⟨q, read, eq1⟩ := expect_of_after eq
    exact ⟨q, by simp [read], eq1⟩
  · have lower : expect p 'e' = none := expect_eq_none (by simp [eq])
    obtain ⟨q, read, eq1⟩ := expect_of_after eq
    exact ⟨q, by simp [lower, read], eq1⟩

/-- The sign of an exponent is read as the model writes it: a minus sign, a plus sign or none. -/
private theorem exponentSign_of_after {q : text.Pos} {minus : Bool} {sign rest : List Char}
    (signed : (minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
      (minus = false ∧ sign = [] ∧ rest.head? ≠ some '-' ∧ rest.head? ≠ some '+'))
    (eq : after q = sign ++ rest) :
    (expect q '-').isSome = minus ∧
      after ((expect q '-').getD ((expect q '+').getD q)) = rest := by
  rcases signed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, noMinus, noPlus⟩
  · obtain ⟨r, read, eq1⟩ := expect_of_after eq
    simp [read, eq1]
  · have noMinusRead : expect q '-' = .none := expect_eq_none (by simp [eq])
    obtain ⟨r, read, eq1⟩ := expect_of_after eq
    simp [noMinusRead, read, eq1]
  · rw [List.nil_append] at eq
    have noMinusRead : expect q '-' = .none := expect_eq_none (by rw [eq]; exact noMinus)
    have noPlusRead : expect q '+' = .none := expect_eq_none (by rw [eq]; exact noPlus)
    simpa [noMinusRead, noPlusRead] using eq

/-- The reader reads an exponent of the model when the next character continues no number. -/
private theorem exponentPart_of_exp {p : text.Pos} {e tail : List Char} {x : Int}
    (exp : Rfc8259.Exp e x) (eq : after p = e ++ tail) (stop : EndsNumber tail) :
    ∃ q, exponentPart p = some (x, q) ∧ after q = tail := by
  -- The three exponents with digits differ by their sign alone.
  have withDigits : ∀ {letter : Char} {sign ds : List Char} (minus : Bool),
      (letter = 'e' ∨ letter = 'E') → Rfc8259.Digits ds →
      ((minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
        (minus = false ∧ sign = [])) →
      after p = letter :: (sign ++ (ds ++ tail)) →
      ∃ q, exponentPart p = some
          ((if minus then -(Rfc8259.decimal ds : Int) else Rfc8259.decimal ds), q) ∧
        after q = tail := by
    intro letter sign ds minus isLetter digits signed eq
    have allDigits : ∀ c ∈ ds, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨d, more, rfl⟩ := List.exists_cons_of_ne_nil digits.1
    have first := allDigits d (by simp)
    -- The letter is read, then the sign.
    obtain ⟨q1, marked, eq1⟩ := marker_of_after isLetter eq
    obtain ⟨isMinus, eq2⟩ := exponentSign_of_after (minus := minus)
      (rest := d :: more ++ tail)
      (by
        rcases signed with one | one | ⟨isFalse, empty⟩
        · exact .inl one
        · exact .inr (.inl one)
        · refine .inr (.inr ⟨isFalse, empty, ?_, ?_⟩) <;>
            (simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
             rintro rfl
             exact absurd first (by decide))) eq1
    -- The digits are read up to the character that ends the number.
    obtain ⟨q3, read, eq3⟩ :=
      digits_eq ((expect q1 '-').getD ((expect q1 '+').getD q1)) 0 0
    have taken := List.takeWhile_append_of_head? allDigits (fun c mem => (stop c mem).1)
    have dropped := List.dropWhile_append_of_head? allDigits (fun c mem => (stop c mem).1)
    rw [eq2, taken, foldl_digitStep_eq_ofDigitChars allDigits, ← decimal_eq_ofDigitChars] at read
    rw [eq2, dropped] at eq3
    refine ⟨q3, ?_, eq3⟩
    have some : ¬(0 + (d :: more).length = 0) := by simp
    simp only [exponentPart, marked, read, isMinus, some, ↓reduceIte]
  cases exp with
  | none =>
    have lower : expect p 'e' = none :=
      expect_eq_none fun head => (stop 'e' (by simpa [eq] using head)).2.2.1 rfl
    have upper : expect p 'E' = none :=
      expect_eq_none fun head => (stop 'E' (by simpa [eq] using head)).2.2.2 rfl
    exact ⟨p, by simp [exponentPart, lower, upper], by simpa using eq⟩
  | unsigned letter digits =>
    simpa using withDigits (sign := []) false letter digits (.inr (.inr ⟨rfl, rfl⟩))
      (by simpa using eq)
  | plus letter digits =>
    simpa using withDigits (sign := ['+']) false letter digits (.inr (.inl ⟨rfl, rfl⟩))
      (by simpa using eq)
  | minus letter digits =>
    simpa using withDigits (sign := ['-']) true letter digits (.inl ⟨rfl, rfl⟩)
      (by simpa using eq)

/-- The reader reads a fraction of the model when no digit and no decimal point comes next. -/
private theorem fractionPart_of_frac {p : text.Pos} {whole : Nat} {f fd tail : List Char}
    (frac : Rfc8259.Frac f fd) (eq : after p = f ++ tail)
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.') :
    ∃ q, fractionPart p whole = some (fd.foldl digitStep whole, fd.length, q) ∧
      after q = tail := by
  cases frac with
  | none =>
    have read : expect p '.' = none := expect_eq_none fun head =>
      (stop '.' (by simpa [eq] using head)).2 rfl
    exact ⟨p, by simp [fractionPart, read], by simpa using eq⟩
  | some digits =>
    have allDigits : ∀ c ∈ fd, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨q1, read, eq1⟩ :=
      expect_of_after (by simpa using eq : after p = '.' :: (fd ++ tail))
    obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    have taken := List.takeWhile_append_of_head? allDigits (fun c mem => (stop c mem).1)
    have dropped := List.dropWhile_append_of_head? allDigits (fun c mem => (stop c mem).1)
    rw [eq1, taken] at readDigits
    rw [eq1, dropped] at eq2
    have some : ¬(fd.length = 0) := fun empty => digits.1 (List.length_eq_zero_iff.mp empty)
    exact ⟨q2, by simp only [fractionPart, read, readDigits, Nat.zero_add, some, ↓reduceIte],
      eq2⟩

/-- The digits of an integer part of the model are digits of the reader. -/
private theorem digit_of_intPart {ds : List Char} (int : Rfc8259.IntPart ds) :
    ∀ c ∈ ds, digit c = true := by
  rcases int with rfl | ⟨digits, -⟩
  · simp [digit]
  · exact fun c mem => digit_iff.mpr (digits.2 c mem)

/-- The reader reads the characters of the number rule of the model.

It assumes that the text ends there, or that no digit, decimal point or exponent letter is next.

It stops after the number.

It returns the mantissa and the exponent that the model gives those characters. -/
theorem exists_number_eq_some_of_number {p : text.Pos} {cs rest : List Char}
    {mantissa exponent : Int}
    (isNumber : Rfc8259.Number cs mantissa exponent) (eq : after p = cs ++ rest)
    -- Assume the character after the number is no digit, decimal point or exponent letter.
    (stop : EndsNumber rest) :
    ∃ q, number p = some (⟨mantissa, exponent⟩, q) ∧ after q = rest := by
  -- Both cases of the sign read one way.
  obtain ⟨negative, whole, f, fd, e, x, int, frac, exp, rfl, rfl, rfl⟩ :
      ∃ (negative : Bool) (whole f fd e : List Char) (x : Int),
      Rfc8259.IntPart whole ∧ Rfc8259.Frac f fd ∧ Rfc8259.Exp e x ∧
      cs = (if negative then ['-'] else []) ++ (whole ++ (f ++ e)) ∧
      mantissa = (if negative then -(Rfc8259.decimal (whole ++ fd) : Int)
        else Rfc8259.decimal (whole ++ fd)) ∧ exponent = x - fd.length := by
    cases isNumber with
    | positive int frac exp => exact ⟨false, _, _, _, _, _, int, frac, exp, by simp, rfl, rfl⟩
    | negative int frac exp => exact ⟨true, _, _, _, _, _, int, frac, exp, by simp, rfl, rfl⟩
  have wholeDigits := digit_of_intPart int
  have fdDigits : ∀ c ∈ fd, digit c = true := by
    cases frac with
    | none => simp
    | some digits => exact fun c mem => digit_iff.mpr (digits.2 c mem)
  obtain ⟨d, more, rfl⟩ : ∃ d more, whole = d :: more := by
    rcases int with rfl | ⟨digits, -⟩
    · exact ⟨_, _, rfl⟩
    · exact List.exists_cons_of_ne_nil digits.1
  have first := wholeDigits d (by simp)
  -- The sign is read.
  obtain ⟨isNegative, eq1⟩ : (expect p '-').isSome = negative ∧
      after ((expect p '-').getD p) = d :: more ++ (f ++ (e ++ rest)) := by
    cases negative
    · have none : expect p '-' = none := expect_eq_none (by
        simp only [eq, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
          List.head?_cons, ne_eq, Option.some.injEq]
        rintro rfl
        exact absurd first (by decide))
      simpa [none] using eq
    · obtain ⟨q, read, eq2⟩ := expect_of_after (by simpa using eq : after p = '-' :: _)
      simpa [read] using eq2
  -- The digits of the integer part are read up to the fraction, the exponent or the end.
  obtain ⟨p2, read, eq2⟩ := digits_eq ((expect p '-').getD p) 0 0
  have next := head_frac frac (head_exp exp stop)
  have taken := List.takeWhile_append_of_head? wholeDigits next
  have dropped := List.dropWhile_append_of_head? wholeDigits next
  rw [eq1, taken] at read
  rw [eq1, dropped] at eq2
  -- A leading zero is the number zero alone.
  have lead : ((expect ((expect p '-').getD p) '0').isSome &&
      decide ((d :: more).length > 1)) = false := by
    rcases int with one | ⟨-, head⟩
    · obtain ⟨-, rfl⟩ := List.cons.inj one
      simp
    · rw [expect_eq_none (by rw [eq1]; simpa using head)]
      rfl
  obtain ⟨p3, readFraction, eq3⟩ := fractionPart_of_frac
    (whole := (d :: more).foldl digitStep 0) frac eq2 (head_exp exp stop)
  obtain ⟨q, readExponent, eq4⟩ := exponentPart_of_exp exp eq3 stop
  refine ⟨q, ?_, eq4⟩
  have some : decide ((d :: more).length = 0) = false := by simp
  simp only [Json.number, read, Nat.zero_add, lead, some, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, readFraction, readExponent, isNegative, bind, Option.bind, pure,
    foldl_digitStep_append wholeDigits fdDigits]

/-! ## The reader reads the texts of the model -/

/-- Dropping whitespace of the model stops at the next character that is no whitespace. -/
private theorem dropWhile_structural {c : Char} {before tail : List Char}
    (space : Rfc8259.Ws before) (mark : whitespace c = false) :
    (before ++ c :: tail).dropWhile whitespace = c :: tail :=
  List.dropWhile_append_of_head? (ws_iff_forall_whitespace.mp space) (by simpa using mark)

/-- A separator or a closing character of the model, with its whitespace, may follow a value. -/
private theorem follows_structural {c : Char} {before tail : List Char}
    (space : Rfc8259.Ws before) (mark : c = ',' ∨ c = ']' ∨ c = '}') :
    Follows (before ++ c :: tail) := by
  intro head mem
  cases before with
  | nil =>
    obtain rfl : c = head := by simpa using mem
    exact .inr mark
  | cons first _ =>
    obtain rfl : first = head := by simpa using mem
    exact .inl (ws_iff_forall_whitespace.mp space _ (by simp))

/-- After whitespace of the model, a structural character comes next, and what follows it is left.

The reader skips the whitespace and finds that character at the position it reaches. -/
private theorem skipWhitespace_structural {q : text.Pos} {space before tail : List Char}
    {c : Char} (eq : after q = space ++ (before ++ c :: tail)) (isSpace : Rfc8259.Ws space)
    (spaceBefore : Rfc8259.Ws before) (mark : whitespace c = false) :
    ∃ notEnd : skipWhitespace q ≠ text.endPos,
      (skipWhitespace q).get notEnd = c ∧ after ((skipWhitespace q).next notEnd) = tail := by
  have eq2 := after_skipWhitespace q
  rw [eq, dropWhile_ws_append isSpace, dropWhile_structural spaceBefore mark] at eq2
  exact after_eq_cons eq2

/-- The characters of the number rule of the model start with a minus sign or a digit. -/
private theorem head_number {cs : List Char} {mantissa exponent : Int}
    (number : Rfc8259.Number cs mantissa exponent) :
    ∃ c tail, cs = c :: tail ∧ (c = '-' ∨ digit c = true) := by
  cases number with
  | positive int _ _ =>
    rcases int with rfl | ⟨some, -⟩
    · exact ⟨'0', _, rfl, .inr (by decide)⟩
    · obtain ⟨d, more, eq⟩ := List.exists_cons_of_ne_nil some.1
      subst eq
      exact ⟨d, _, rfl, .inr (digit_iff.mpr (some.2 d (by simp)))⟩
  | negative _ _ _ => exact ⟨'-', _, rfl, .inl rfl⟩

/-- A minus sign or a digit is no whitespace and starts no other value, and it closes no array. -/
private theorem starts_number {c : Char} (start : c = '-' ∨ digit c = true) :
    whitespace c = false ∧ c ≠ '"' ∧ c ≠ '{' ∧ c ≠ '[' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ 'n' ∧
      c ≠ ']' := by
  rcases start with rfl | isDigit
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases space : whitespace c with
      | false => rfl
      | true =>
        simp only [whitespace, Bool.or_eq_true, decide_eq_true_eq] at space
        rcases space with ((rfl | rfl) | rfl) | rfl <;> exact absurd isDigit (by decide)
    all_goals
      rintro rfl
      exact absurd isDigit (by decide)

/-- After whitespace, a value of the model starts with a character that closes no array. -/
private theorem head_value {cs : List Char} {m : Rfc8259.Json} (isValue : Rfc8259.Value cs m)
    (tail : List Char) :
    ∃ c rest, (cs ++ tail).dropWhile whitespace = c :: rest ∧ c ≠ ']' := by
  cases isValue with
  | nullName | trueName | falseName => exact ⟨_, _, rfl, by decide⟩
  | number isNumber =>
    obtain ⟨c, more, rfl, start⟩ := head_number isNumber
    exact ⟨c, _, List.dropWhile_cons_of_neg (by simp [(starts_number start).1]),
      (starts_number start).2.2.2.2.2.2.2⟩
  | string _ => exact ⟨'"', _, rfl, by decide⟩
  | emptyArray begin _ | array begin _ _ | emptyObject begin _ | object begin _ _ =>
    obtain ⟨before, after, space, -, rfl⟩ := begin
    exact ⟨_, _, by simp only [List.append_assoc, List.cons_append]
                    exact dropWhile_structural space (by decide), by decide⟩

/-- The members of an object of the model start with a quotation mark. -/
private theorem head_members {cs : List Char} {ms : List (List Char × Rfc8259.Json)}
    (members : Rfc8259.Members cs ms) : ∃ tail, cs = '"' :: tail := by
  cases members with
  | one _ _ _ | cons _ _ _ _ _ => exact ⟨_, rfl⟩

/-- The characters after the next position are one fewer. -/
private theorem length_after_next {p : text.Pos} (notEnd : p ≠ text.endPos) :
    (after p).length = (after (p.next notEnd)).length + 1 := by
  rw [after_eq_get_cons notEnd, List.length_cons]

/-- Skipping whitespace leaves no more characters. -/
private theorem length_after_skipWhitespace_le (p : text.Pos) :
    (after (skipWhitespace p)).length ≤ (after p).length := by
  rw [after_skipWhitespace]
  exact (List.dropWhile_sublist _).length_le

/-- A value that is read leaves fewer characters. -/
private theorem length_after_lt_of_value {fuel : Nat} {p q : text.Pos} {v : Value}
    (h : value fuel p = some (v, q)) : (after q).length < (after p).length := by
  obtain ⟨ws, cs, -, eq, isValue⟩ := (sound text fuel).1 h
  obtain ⟨c, rest, head, -⟩ := head_value isValue []
  have some : cs ≠ [] := by
    rintro rfl
    simp at head
  rw [eq]
  have := List.length_pos_iff.mpr some
  simp only [List.length_append]
  omega

/-- The reader reads each value of the model, after any whitespace before it.

It needs a character after the value that may follow one, and fuel above twice what is left. -/
private def ValueComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs rest : List Char} {m : Rfc8259.Json}, Rfc8259.Value cs m →
    (after p).dropWhile whitespace = (cs ++ rest).dropWhile whitespace → Follows rest →
    2 * (after p).length < fuel →
    ∃ v q trailing, value fuel p = some (v, q) ∧ v.toModel = m ∧ Rfc8259.Ws trailing ∧
      after q = trailing ++ rest

/-- The reader of an array reads the values of the model up to the closing bracket. -/
private def ArrayComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs closing rest : List Char} {ms : List Rfc8259.Json} {acc : List Value}
    {empty : Bool}, Rfc8259.Values cs ms → Rfc8259.Structural ']' closing →
    after p = (cs ++ (closing ++ rest)).dropWhile whitespace → 2 * (after p).length + 1 < fuel →
    ∃ items q trailing, array fuel p acc empty = some (acc.reverse ++ items, q) ∧
      toModelItems items = ms ∧ Rfc8259.Ws trailing ∧ after q = trailing ++ rest

/-- The reader of an object reads the members of the model up to the closing brace. -/
private def ObjectComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs closing rest : List Char} {ms : List (List Char × Rfc8259.Json)}
    {acc : List (String × Value)} {empty : Bool}, Rfc8259.Members cs ms →
    Rfc8259.Structural '}' closing → after p = cs ++ (closing ++ rest) →
    2 * (after p).length + 1 < fuel →
    ∃ members q trailing, object fuel p acc empty = some (acc.reverse ++ members, q) ∧
      toModelMembers members = ms ∧ Rfc8259.Ws trailing ∧ after q = trailing ++ rest

/-- One more unit of fuel lets the reader of an array read values of the model. -/
private theorem arrayComplete_succ {n : Nat} (values : ValueComplete text n)
    (arrays : ArrayComplete text n) : ArrayComplete text (n + 1) := by
  intro p cs closing rest ms acc empty inner finish eq fuel
  obtain ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ := finish
  -- The first value is read, and it starts with no closing bracket.
  have first : ∀ {cs1 tail : List Char} {m : Rfc8259.Json}, Rfc8259.Value cs1 m →
      after p = (cs1 ++ tail).dropWhile whitespace → Follows tail →
      ∃ (notEnd : p ≠ text.endPos) (v : Value) (q : text.Pos) (space : List Char),
        p.get notEnd ≠ ']' ∧ value n p = some (v, q) ∧ v.toModel = m ∧ Rfc8259.Ws space ∧
          after q = space ++ tail := by
    intro cs1 tail m isValue eq1 follows
    obtain ⟨c, more, head, open_⟩ := head_value isValue tail
    obtain ⟨notEnd, letter, -⟩ := after_eq_cons (eq1.trans head)
    obtain ⟨v, q, space, read, model, isSpace, eq2⟩ := values isValue
      (by rw [eq1, List.dropWhile_idempotent]) follows (by omega)
    exact ⟨notEnd, v, q, space, letter ▸ open_, read, model, isSpace, eq2⟩
  cases inner with
  | one isValue =>
    obtain ⟨notEnd, v, q1, space, open_, read, model, isSpace, eq1⟩ := first isValue eq
      (by simpa using follows_structural (tail := trailing ++ rest) spaceBefore (.inr (.inl rfl)))
    obtain ⟨notEnd2, bracket, eq3⟩ := skipWhitespace_structural (c := ']')
      (tail := trailing ++ rest) (by simpa using eq1) isSpace spaceBefore (by decide)
    refine ⟨[v], _, trailing, ?_, by simp [toModelItems, model], spaceTrailing, eq3⟩
    rw [array]
    simp [notEnd, open_, read, notEnd2, bracket, bind, Option.bind]
  | cons isValue comma others =>
    obtain ⟨before2, after2, spaceBefore2, spaceAfter2, rfl⟩ := comma
    simp only [List.append_assoc, List.cons_append] at eq
    obtain ⟨notEnd, v, q1, space, open_, read, model, isSpace, eq1⟩ := first isValue eq
      (follows_structural spaceBefore2 (.inl rfl))
    obtain ⟨notEnd2, isComma, eq3⟩ :=
      skipWhitespace_structural eq1 isSpace spaceBefore2 (by decide)
    have eq4 := after_skipWhitespace ((skipWhitespace q1).next notEnd2)
    rw [eq3, dropWhile_ws_append spaceAfter2] at eq4
    have shorter := length_after_lt_of_value read
    have skipped := length_after_skipWhitespace_le q1
    have stepped := length_after_next notEnd2
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace q1).next notEnd2)
    obtain ⟨items, q, space2, readRest, modelRest, isSpace2, eq5⟩ := arrays (acc := v :: acc)
      (empty := false) others ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩
      (by simpa using eq4) (by omega)
    refine ⟨v :: items, q, space2, ?_, by simp [toModelItems, model, modelRest], isSpace2, eq5⟩
    rw [array]
    simp [notEnd, open_, read, notEnd2, isComma, readRest, bind, Option.bind]

/-- One more unit of fuel lets the reader of an object read members of the model. -/
private theorem objectComplete_succ {n : Nat} (values : ValueComplete text n)
    (objects : ObjectComplete text n) : ObjectComplete text (n + 1) := by
  intro p cs closing rest ms acc empty inner finish eq fuel
  obtain ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ := finish
  -- A member is read: its name, the colon and its value.
  have member : ∀ {ks name colon cs1 tail : List Char} {m : Rfc8259.Json},
      Rfc8259.Chars ks name → Rfc8259.Structural ':' colon → Rfc8259.Value cs1 m →
      after p = '"' :: (ks ++ '"' :: (colon ++ (cs1 ++ tail))) → Follows tail →
      ∃ (notEnd : p ≠ text.endPos) (q1 q2 q3 : text.Pos) (v : Value) (space : List Char),
        p.get notEnd = '"' ∧ string n (p.next notEnd) "" = some ("" ++ String.ofList name, q1) ∧
          expect (skipWhitespace q1) ':' = some q2 ∧ value n q2 = some (v, q3) ∧ v.toModel = m ∧
          Rfc8259.Ws space ∧ after q3 = space ++ tail := by
    intro ks name colon cs1 tail m key separator isValue eq1 follows
    obtain ⟨beforeColon, afterColon, spaceBeforeColon, spaceAfterColon, rfl⟩ := separator
    obtain ⟨notEnd, quote, eq2⟩ := after_eq_cons eq1
    have length := congrArg List.length eq1
    simp only [List.length_cons, List.length_append] at length
    obtain ⟨q1, eq3, readKey⟩ := exists_string_eq_some_of_chars key (fuel := n)
      (acc := "") (by omega) eq2
    have eq4 := after_skipWhitespace q1
    rw [eq3, List.append_assoc, List.cons_append,
      dropWhile_structural spaceBeforeColon (by decide)] at eq4
    obtain ⟨q2, readColon, eq5⟩ := expect_of_after eq4
    have length2 := congrArg List.length eq5
    simp only [List.length_append] at length2
    obtain ⟨v, q3, space, read, model, isSpace, eq6⟩ := values isValue
      (by rw [eq5, dropWhile_ws_append spaceAfterColon]) follows (by omega)
    exact ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq6⟩
  cases inner with
  | @one ks name colon cs1 m key separator isValue =>
    have followsClose : Follows (before ++ '}' :: (trailing ++ rest)) :=
      follows_structural spaceBefore (.inr (.inr rfl))
    obtain ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq1⟩ :=
      member key separator isValue (by simpa using eq) followsClose
    obtain ⟨notEnd2, brace, eq3⟩ := skipWhitespace_structural eq1 isSpace spaceBefore (by decide)
    refine ⟨[("" ++ String.ofList name, v)], _, trailing, ?_, by simp [toModelMembers, model],
      spaceTrailing, eq3⟩
    rw [object]
    simp [notEnd, quote, readKey, readColon, read, notEnd2, brace, bind, Option.bind]
  | @cons ks name colon cs1 separator restText m members key nameSeparator isValue comma others =>
    obtain ⟨before2, after2, spaceBefore2, spaceAfter2, rfl⟩ := comma
    obtain ⟨more, rfl⟩ := head_members others
    obtain ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq1⟩ :=
      member
        (tail := before2 ++ ',' :: (after2 ++ ('"' :: more ++ (before ++ '}' :: trailing ++ rest))))
        key nameSeparator isValue (by simpa using eq)
        (follows_structural spaceBefore2 (.inl rfl))
    obtain ⟨notEnd2, isComma, eq3⟩ :=
      skipWhitespace_structural eq1 isSpace spaceBefore2 (by decide)
    have eq4 := after_skipWhitespace ((skipWhitespace q3).next notEnd2)
    rw [eq3, dropWhile_ws_append spaceAfter2, List.cons_append,
      List.dropWhile_cons_of_neg (by decide)] at eq4
    have shorter := length_after_lt_of_value read
    have length := congrArg List.length eq
    have length2 := congrArg List.length eq4
    simp only [List.length_cons, List.length_append] at length length2
    obtain ⟨rest2, q, space2, readRest, modelRest, isSpace2, eq5⟩ := objects
      (acc := ("" ++ String.ofList name, v) :: acc) (empty := false) others
      ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ (by simpa using eq4) (by omega)
    refine ⟨("" ++ String.ofList name, v) :: rest2, q, space2, ?_,
      by simp [toModelMembers, model, modelRest], isSpace2, eq5⟩
    rw [object]
    simpa [notEnd, quote, readKey, readColon, read, notEnd2, isComma, bind, Option.bind] using
      readRest

/-- One more unit of fuel lets the reader of a value read values of the model. -/
private theorem valueComplete_succ {n : Nat} (arrays : ArrayComplete text n)
    (objects : ObjectComplete text n) : ValueComplete text (n + 1) := by
  intro p cs rest m isValue eq follows fuel
  rw [← after_skipWhitespace] at eq
  have skipped := length_after_skipWhitespace_le p
  rw [value]
  cases isValue with
  | nullName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    exact ⟨.null, q3, [], by simp [notEnd, letter, read1, read2, read3, bind, Option.bind], rfl,
      ws_nil, eq3⟩
  | trueName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    exact ⟨.bool true, q3, [], by simp [notEnd, letter, read1, read2, read3, bind, Option.bind],
      rfl, ws_nil, eq3⟩
  | falseName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    obtain ⟨q4, read4, eq4⟩ := expect_of_after eq3
    exact ⟨.bool false, q4, [],
      by simp [notEnd, letter, read1, read2, read3, read4, bind, Option.bind], rfl, ws_nil, eq4⟩
  | @number _ mantissa exponent isNumber =>
    obtain ⟨c, more, rfl, start⟩ := head_number isNumber
    obtain ⟨space, quote, brace, bracket, t, f, n', -⟩ := starts_number start
    rw [List.cons_append, List.dropWhile_cons_of_neg (by simp [space])] at eq
    obtain ⟨notEnd, letter, -⟩ := after_eq_cons eq
    obtain ⟨q, read, eq1⟩ :=
      exists_number_eq_some_of_number isNumber (by simpa using eq) follows.endsNumber
    exact ⟨.num ⟨mantissa, exponent⟩, q, [],
      by simp [notEnd, letter, quote, brace, bracket, t, f, n', read, bind, Option.bind], rfl,
      ws_nil, eq1⟩
  | @string ks chars inner =>
    rw [List.cons_append, List.cons_append, List.dropWhile_cons_of_neg (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have length := congrArg List.length eq
    simp only [List.length_cons, List.length_append] at length
    obtain ⟨q, eq1, read⟩ := exists_string_eq_some_of_chars inner (fuel := n)
      (acc := "") (X := rest) (by omega) (by simpa using eq0)
    exact ⟨.str ("" ++ String.ofList chars), q, [],
      by simp [notEnd, letter, read, bind, Option.bind], by simp [Value.toModel], ws_nil, eq1⟩
  | emptyArray begin finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨beforeClose, trailing, spaceBeforeClose, spaceTrailing, rfl⟩ := finish
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨notEnd2, bracket, eq2⟩ :=
      skipWhitespace_structural eq0 spaceAfterOpen spaceBeforeClose (by decide)
    have stepped := length_after_next notEnd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨.arr [], _, trailing,
      by simp [notEnd, letter, array, notEnd2, bracket, bind, Option.bind],
      by simp [Value.toModel, toModelItems], spaceTrailing, eq2⟩
  | array begin inner finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen] at eq1
    have stepped := length_after_next notEnd
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace p).next notEnd)
    obtain ⟨items, q, space, read, model, isSpace, eq2⟩ := arrays (acc := []) (empty := true)
      inner finish eq1 (by omega)
    exact ⟨.arr items, q, space, by simp [notEnd, letter, read, bind, Option.bind],
      by simp [Value.toModel, model], isSpace, eq2⟩
  | emptyObject begin finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨beforeClose, trailing, spaceBeforeClose, spaceTrailing, rfl⟩ := finish
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨notEnd2, brace, eq2⟩ :=
      skipWhitespace_structural eq0 spaceAfterOpen spaceBeforeClose (by decide)
    have stepped := length_after_next notEnd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨.obj [], _, trailing,
      by simp [notEnd, letter, object, notEnd2, brace, bind, Option.bind],
      by simp [Value.toModel, toModelMembers], spaceTrailing, eq2⟩
  | object begin inner finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨more, rfl⟩ := head_members inner
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen, List.dropWhile_cons_of_neg (by decide)] at eq1
    have stepped := length_after_next notEnd
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace p).next notEnd)
    obtain ⟨members, q, space, read, model, isSpace, eq2⟩ := objects (acc := []) (empty := true)
      inner finish (by simpa using eq1) (by omega)
    exact ⟨.obj members, q, space, by simp [notEnd, letter, read, bind, Option.bind],
      by simp [Value.toModel, model], isSpace, eq2⟩

/-- The three readers read what the model derives, at any fuel above twice the characters left.

The readers of an array and of an object need one unit more. -/
private theorem complete (text : String) :
    ∀ fuel, ValueComplete text fuel ∧ ArrayComplete text fuel ∧ ObjectComplete text fuel
  | 0 => ⟨fun _ _ _ fuel => by omega, fun _ _ _ fuel => by omega, fun _ _ _ fuel => by omega⟩
  | n + 1 =>
    have ⟨values, arrays, objects⟩ := complete text n
    ⟨valueComplete_succ arrays objects, arrayComplete_succ values arrays,
      objectComplete_succ values objects⟩

/-- The reader returns a value for each text of the model: the value that the model derives. -/
theorem exists_read_eq_some_of_jsonText {text : String} {m : Rfc8259.Json}
    (derives : Rfc8259.JsonText text.toList m) : ∃ v, read text = some v ∧ v.toModel = m := by
  obtain ⟨before, body, trailing, spaceBefore, isValue, spaceTrailing, eq⟩ := derives
  -- Whitespace alone follows the value.
  --
  -- The fuel is above twice the number of characters of the text.
  have follows : Follows trailing := fun c mem =>
    .inl (ws_iff_forall_whitespace.mp spaceTrailing c (List.mem_of_mem_head? mem))
  obtain ⟨found, q, space, readValue, model, isSpace, eq1⟩ :=
    (complete text (2 * text.length + 1)).1 isValue
    (p := text.startPos) (rest := trailing)
    (by rw [after_startPos, eq, List.append_assoc, dropWhile_ws_append spaceBefore]) follows
    (by rw [after_startPos, String.length_toList]; omega)
  have atEnd : skipWhitespace q = text.endPos := by
    rw [← after_eq_nil_iff, after_skipWhitespace, eq1]
    simpa using dropWhile_ws_append (ws_append isSpace spaceTrailing) []
  exact ⟨found, by simp [read, readValue, atEnd, bind, Option.bind], model⟩

/-- The model derives a text with at most one value. -/
theorem jsonText_unique {cs : List Char} {m1 m2 : Rfc8259.Json}
    (first : Rfc8259.JsonText cs m1) (second : Rfc8259.JsonText cs m2) : m1 = m2 := by
  obtain ⟨v1, read1, rfl⟩ :=
    exists_read_eq_some_of_jsonText (text := String.ofList cs) (by simpa using first)
  obtain ⟨v2, read2, rfl⟩ :=
    exists_read_eq_some_of_jsonText (text := String.ofList cs) (by simpa using second)
  rw [read1, Option.some.injEq] at read2
  rw [read2]

/-- The reader returns a value for a text exactly when the model derives the text with it. -/
theorem read_eq_some_iff {text : String} {v : Value} :
    read text = some v ↔ Rfc8259.JsonText text.toList v.toModel := by
  refine ⟨jsonText_of_read, fun derives => ?_⟩
  obtain ⟨found, found_eq, model⟩ := exists_read_eq_some_of_jsonText derives
  rw [found_eq, Value.toModel_injective model]

end EthLib.Base.Json
