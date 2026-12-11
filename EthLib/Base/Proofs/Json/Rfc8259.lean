module

public import EthLib.Base.Proofs.Models.Rfc8259
public import EthLib.Base.Proofs.Json.Escape

/-!
# Proofs: the JSON reader reads the grammar of RFC 8259

The reader returns a value for a text exactly when the model of [RFC 8259][rfc] derives the text.

The value is then the one that the model gives the text.

The model has no lone surrogate escape, which the reader refuses.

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

/-- The items of an array are mapped one by one. -/
theorem toModelItems_eq (items : List Value) : toModelItems items = items.map Value.toModel := by
  induction items with
  | nil => rfl
  | cons item rest ih => rw [toModelItems, ih, List.map_cons]

/-- The members of an object are mapped one by one. -/
theorem toModelMembers_eq (members : List (String × Value)) :
    toModelMembers members = members.map fun member => (member.1.toList, member.2.toModel) := by
  induction members with
  | nil => rfl
  | cons member rest ih =>
    obtain ⟨name, value⟩ := member
    rw [toModelMembers, ih, List.map_cons]

mutual

/-- Two values of the reader that are one value of the model are equal. -/
theorem Value.toModel_inj : ∀ {a b : Value}, a.toModel = b.toModel → a = b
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
    rw [toModelItems_inj h]
  | .obj members, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.object.injEq] at h
    rw [toModelMembers_inj h]

/-- Two lists of items that are one list of values of the model are equal. -/
theorem toModelItems_inj : ∀ {a b : List Value}, toModelItems a = toModelItems b → a = b
  | [], b, h => by cases b <;> simp [toModelItems] at h ⊢
  | item :: rest, b, h => by
    cases b <;> simp only [toModelItems, reduceCtorEq, List.cons.injEq] at h
    rw [Value.toModel_inj h.1, toModelItems_inj h.2]

/-- Two lists of members that are one list of members of the model are equal. -/
theorem toModelMembers_inj : ∀ {a b : List (String × Value)},
    toModelMembers a = toModelMembers b → a = b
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
      rw [String.toList_inj.mp h.1.1, Value.toModel_inj h.1.2, toModelMembers_inj h.2]

end

/-! ## Whitespace -/

/-- A list is whitespace of the model exactly when the reader calls each character whitespace. -/
theorem ws_iff {cs : List Char} : Rfc8259.Ws cs ↔ ∀ c ∈ cs, whitespace c = true := by
  simp [Rfc8259.Ws, whitespace, or_assoc]

/-- The whitespace that starts a list is whitespace of the model. -/
theorem ws_takeWhile (cs : List Char) : Rfc8259.Ws (cs.takeWhile whitespace) := by
  refine ws_iff.mpr ?_
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i space
      simpa [space] using ih
    · simp

/-- Dropping whitespace drops whitespace of the model that comes first. -/
theorem dropWhile_ws_append {ws : List Char} (space : Rfc8259.Ws ws) (cs : List Char) :
    (ws ++ cs).dropWhile whitespace = cs.dropWhile whitespace :=
  List.dropWhile_append_of_pos (ws_iff.mp space)

/-! ## Strings -/

/-- A character is a hex digit of the reader exactly when it is one of the model. -/
private theorem hex_iff {c : Char} {n : Nat} :
    (∃ v : UInt8, hexValue? c = some v ∧ v.toNat = n) ↔ Rfc8259.Hex c n := by
  have e0 : ('0' : Char).val.toNat = 48 := rfl
  have e9 : ('9' : Char).val.toNat = 57 := rfl
  have ea : ('a' : Char).val.toNat = 97 := rfl
  have ef : ('f' : Char).val.toNat = 102 := rfl
  have eA : ('A' : Char).val.toNat = 65 := rfl
  have eF : ('F' : Char).val.toNat = 70 := rfl
  unfold hexValue? Rfc8259.Hex
  simp only [Char.le_def, Char.toNat, UInt32.le_iff_toNat_le, e0, e9, ea, ef, eA, eF, true_and]
  split
  · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  · split
    · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · split
      · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
        omega
      · simp only [reduceCtorEq, false_and, exists_false, false_iff]
        omega

/-- Four characters are hex digits of the reader exactly when they are hex digits of the model. -/
private theorem hexDigits_iff {a b c d : Char} {n : Nat} :
    HexDigits a b c d n ↔ Rfc8259.Hex4 a b c d n := by
  constructor
  · rintro ⟨va, vb, vc, vd, ha, hb, hc, hd, rfl⟩
    exact ⟨_, _, _, _, hex_iff.mp ⟨va, ha, rfl⟩, hex_iff.mp ⟨vb, hb, rfl⟩,
      hex_iff.mp ⟨vc, hc, rfl⟩, hex_iff.mp ⟨vd, hd, rfl⟩, rfl⟩
  · rintro ⟨_, _, _, _, ma, mb, mc, md, rfl⟩
    obtain ⟨va, ha, rfl⟩ := hex_iff.mpr ma
    obtain ⟨vb, hb, rfl⟩ := hex_iff.mpr mb
    obtain ⟨vc, hc, rfl⟩ := hex_iff.mpr mc
    obtain ⟨vd, hd, rfl⟩ := hex_iff.mpr md
    exact ⟨va, vb, vc, vd, ha, hb, hc, hd, rfl⟩

/-- The characters of a string stand for the same characters in the reader's proofs and the model.

Both leave out a lone surrogate escape. -/
theorem unescapes_iff_chars {cs ds : List Char} : Unescapes cs ds ↔ Rfc8259.Chars cs ds := by
  constructor
  · intro un
    induction un with
    | nil => exact .nil
    | unescaped low quote backslash _ ih => exact .unescaped low quote backslash ih
    | short mem _ ih => exact .short mem ih
    | unicode digits scalar _ ih => exact .unicode (hexDigits_iff.mp digits) scalar ih
    | pair high low h1 h2 h3 h4 _ ih =>
      exact .pair (hexDigits_iff.mp high) (hexDigits_iff.mp low) h1 h2 h3 h4 ih
  · intro chars
    induction chars with
    | nil => exact .nil
    | unescaped low quote backslash _ ih => exact .unescaped low quote backslash ih
    | short mem _ ih => exact .short mem ih
    | unicode digits scalar _ ih => exact .unicode (hexDigits_iff.mpr digits) scalar ih
    | pair high low h1 h2 h3 h4 _ ih =>
      exact .pair (hexDigits_iff.mpr high) (hexDigits_iff.mpr low) h1 h2 h3 h4 ih

/-! ## Numbers -/

/-- A character of a run that a test keeps passes the test. -/
private theorem of_mem_takeWhile {f : Char → Bool} {c : Char} :
    ∀ {cs : List Char}, c ∈ cs.takeWhile f → f c = true
  | [], mem => by simp at mem
  | d :: cs, mem => by
    rw [List.takeWhile_cons] at mem
    split at mem
    · rename_i holds
      rcases List.mem_cons.mp mem with rfl | mem
      · exact holds
      · exact of_mem_takeWhile mem
    · simp at mem

/-- A run that passes a test, then a character that fails it, splits at that character. -/
private theorem takeWhile_dropWhile_append {f : Char → Bool} {run tail : List Char}
    (all : ∀ c ∈ run, f c = true) (stop : ∀ c ∈ tail.head?, f c = false) :
    (run ++ tail).takeWhile f = run ∧ (run ++ tail).dropWhile f = tail := by
  rw [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
  rcases tail with _ | ⟨c, tail⟩
  · simp
  · have fails : ¬f c = true := by simpa using stop c rfl
    simp [List.takeWhile_cons_of_neg fails, List.dropWhile_cons_of_neg fails]

/-- A character is read, or it does not come next. -/
private theorem expect_cases (p : text.Pos) (c : Char) :
    (∃ q, expect p c = some q ∧ after p = c :: after q) ∨
      (expect p c = none ∧ (after p).head? ≠ some c) := by
  cases found : expect p c with
  | some q => exact .inl ⟨q, rfl, after_of_expect found⟩
  | none =>
    refine .inr ⟨rfl, fun head => ?_⟩
    obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp head
    obtain ⟨q, read, -⟩ := expect_of_after eq
    rw [found] at read
    cases read

/-- A character is a digit of the reader exactly when it is one of the model. -/
private theorem digit_iff {c : Char} : digit c = true ↔ Rfc8259.Digit c := by
  simp [digit, Rfc8259.Digit]

/-- The reader gives digits the value that the model gives them. -/
private theorem foldl_digitStep {ds : List Char} (digits : ∀ c ∈ ds, digit c = true)
    (value : Nat) :
    ds.foldl digitStep value = ds.foldl (fun value c => 10 * value + (c.toNat - 0x30)) value := by
  induction ds generalizing value with
  | nil => rfl
  | cons c ds ih =>
    have low := digits c (by simp)
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at low
    have low : '0'.toNat ≤ c.toNat := low.1
    rw [List.foldl_cons, List.foldl_cons, digitStep, Nat.add_sub_assoc low]
    exact ih (fun d mem => digits d (List.mem_cons_of_mem _ mem)) _

/-- The minus sign that may start a number, and the position after it. -/
private def minusSign (p : text.Pos) : Bool × text.Pos :=
  match expect p '-' with
  | some q => (true, q)
  | none => (false, p)

/-- The position after the letter of an exponent, if one comes next. -/
private def marker (p : text.Pos) : Option text.Pos :=
  match expect p 'e' with
  | some q => some q
  | none => expect p 'E'

/-- The sign that may start the digits of an exponent, and the position after it. -/
private def exponentSign (q : text.Pos) : Bool × text.Pos :=
  match expect q '-' with
  | some r => (true, r)
  | none => match expect q '+' with
    | some r => (false, r)
    | none => (false, q)

/-- What the number reader does from the exponent on. -/
private def exponentStage (negative : Bool) (mantissa fractionCount : Nat) (p : text.Pos) :
    Option (Number × text.Pos) := do
  let marker := marker p
  let (exponent, p) ← match marker with
    | some q =>
      let (minus, q) := exponentSign q
      let (value, count, q) := digits q 0 0
      if count = 0 then none else some ((if minus then -(value : Int) else value), q)
    | none => some (0, p)
  return (⟨if negative then -(mantissa : Int) else mantissa, exponent - fractionCount⟩, p)

/-- What the number reader does from the fraction on. -/
private def fractionStage (negative : Bool) (whole : Nat) (p : text.Pos) :
    Option (Number × text.Pos) := do
  let (mantissa, fractionCount, p) ← match expect p '.' with
    | some q =>
      let (value, count, q) := digits q whole 0
      if count = 0 then none else some (value, count, q)
    | none => some (whole, 0, p)
  exponentStage negative mantissa fractionCount p

/-- The number reader reads a sign and the integer part, then goes on from the fraction. -/
private theorem number_eq (p : text.Pos) : number p =
    (let (negative, p) := minusSign p
    let zero := (expect p '0').isSome
    let (whole, wholeCount, p) := digits p 0 0
    if wholeCount = 0 || (zero && wholeCount > 1) then none
    else fractionStage negative whole p) := by
  rfl

private theorem minusSign_cases (p : text.Pos) :
    (∃ q, minusSign p = (true, q) ∧ after p = '-' :: after q) ∨
      (minusSign p = (false, p) ∧ (after p).head? ≠ some '-') := by
  unfold minusSign
  rcases expect_cases p '-' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨q, by rw [read], eq⟩
  · exact .inr ⟨by rw [read], head⟩

private theorem marker_cases (p : text.Pos) :
    (∃ letter q, (letter = 'e' ∨ letter = 'E') ∧ marker p = some q ∧
        after p = letter :: after q) ∨
      (marker p = none ∧ (after p).head? ≠ some 'e' ∧ (after p).head? ≠ some 'E') := by
  unfold marker
  rcases expect_cases p 'e' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨'e', q, .inl rfl, by rw [read], eq⟩
  · rcases expect_cases p 'E' with ⟨q, upper, eq⟩ | ⟨upper, headUpper⟩
    · exact .inl ⟨'E', q, .inr rfl, by rw [read, upper], eq⟩
    · exact .inr ⟨by rw [read, upper], head, headUpper⟩

private theorem exponentSign_cases (p : text.Pos) :
    (∃ q, exponentSign p = (true, q) ∧ after p = '-' :: after q) ∨
      (∃ q, exponentSign p = (false, q) ∧ after p = '+' :: after q) ∨
      (exponentSign p = (false, p) ∧ (after p).head? ≠ some '-' ∧ (after p).head? ≠ some '+') := by
  unfold exponentSign
  rcases expect_cases p '-' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨q, by rw [read], eq⟩
  · rcases expect_cases p '+' with ⟨q, plus, eq⟩ | ⟨plus, headPlus⟩
    · exact .inr (.inl ⟨q, by rw [read, plus], eq⟩)
    · exact .inr (.inr ⟨by rw [read, plus], head, headPlus⟩)

/-- The run of digits at a position is one digit or more of the model when it is not empty. -/
private theorem digits_takeWhile {cs : List Char} (some : (cs.takeWhile digit).length ≠ 0) :
    Rfc8259.Digits (cs.takeWhile digit) :=
  ⟨fun empty => some (by rw [empty]; rfl), fun _ mem => digit_iff.mp (of_mem_takeWhile mem)⟩

/-- The value that the reader gives a run of digits is its value in the model. -/
private theorem foldl_digitStep_takeWhile (cs : List Char) :
    (cs.takeWhile digit).foldl digitStep 0 = Rfc8259.decimal (cs.takeWhile digit) :=
  foldl_digitStep (fun _ mem => of_mem_takeWhile mem) 0

/-- What the reader returns from the exponent on is an exponent of the model. -/
private theorem exponentStage_eq_some {negative : Bool} {mantissa fractionCount : Nat}
    {p q : text.Pos} {n : Number}
    (h : exponentStage negative mantissa fractionCount p = some (n, q)) :
    ∃ e x, Rfc8259.Exp e x ∧ after p = e ++ after q ∧
      n = ⟨if negative then -(mantissa : Int) else mantissa, x - fractionCount⟩ := by
  unfold exponentStage at h
  rcases marker_cases p with ⟨letter, q1, isLetter, marked, eq1⟩ | ⟨marked, -, -⟩
  · obtain ⟨minus, q2, sign, signed⟩ : ∃ minus q2, exponentSign q1 = (minus, q2) ∧
        ((minus = true ∧ after q1 = '-' :: after q2) ∨ (minus = false ∧ after q1 = '+' :: after q2) ∨
          (minus = false ∧ q2 = q1)) := by
      rcases exponentSign_cases q1 with ⟨q2, sign, eq⟩ | ⟨q2, sign, eq⟩ | ⟨sign, -, -⟩
      · exact ⟨true, q2, sign, .inl ⟨rfl, eq⟩⟩
      · exact ⟨false, q2, sign, .inr (.inl ⟨rfl, eq⟩)⟩
      · exact ⟨false, q1, sign, .inr (.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨q3, read, eq3⟩ := digits_eq q2 0 0
    simp only [marked, sign, read, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have run := List.takeWhile_append_dropWhile (p := digit) (l := after q2)
      rw [← eq3] at run
      rw [foldl_digitStep_takeWhile]
      rcases signed with ⟨rfl, eq2⟩ | ⟨rfl, eq2⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, .minus isLetter (digits_takeWhile some),
          by simp [eq1, eq2, run], by simp⟩
      · exact ⟨_, _, .plus isLetter (digits_takeWhile some),
          by simp [eq1, eq2, run], by simp⟩
      · exact ⟨_, _, .unsigned isLetter (digits_takeWhile some),
          by simp [eq1, run], by simp⟩
  · simp only [marked, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], 0, .none, by simp, by simp⟩

/-- The characters that may follow a value: whitespace, a comma, or a closing bracket or brace.

The grammar puts no other character after a value, and nothing may follow it at all. -/
def Follows (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, whitespace c = true ∨ c = ',' ∨ c = ']' ∨ c = '}'

/-- A character that may follow a value continues no number. -/
private theorem Follows.stop {rest : List Char} (follows : Follows rest) :
    ∀ c ∈ rest.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  intro c mem
  have cases := follows c mem
  simp only [whitespace, Bool.or_eq_true, decide_eq_true_eq] at cases
  rcases cases with ((((rfl | rfl) | rfl) | rfl) | rfl | rfl | rfl) <;> decide

/-- An exponent of the model starts with no digit and no decimal point. -/
private theorem head_exp {e tail : List Char} {x : Int} (exp : Rfc8259.Exp e x)
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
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

/-- The sign of an exponent is read as the model writes it. -/
private theorem exponentSign_of_after {q : text.Pos} {minus : Bool} {sign rest : List Char}
    (signed : (minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
      (minus = false ∧ sign = [] ∧ rest.head? ≠ some '-' ∧ rest.head? ≠ some '+'))
    (eq : after q = sign ++ rest) :
    ∃ q2, exponentSign q = (minus, q2) ∧ after q2 = rest := by
  rcases exponentSign_cases q with ⟨q2, read, eq2⟩ | ⟨q2, read, eq2⟩ | ⟨read, head, headPlus⟩
  all_goals first | rw [eq] at eq2 | rw [eq] at head headPlus
  all_goals rcases signed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, noMinus, noPlus⟩ <;> simp_all

/-- From the exponent on, the reader reads an exponent of the model that ends the number. -/
private theorem exponentStage_of_exp {negative : Bool} {mantissa fractionCount : Nat}
    {p : text.Pos} {e tail : List Char} {x : Int} (exp : Rfc8259.Exp e x)
    (eq : after p = e ++ tail)
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    ∃ q, exponentStage negative mantissa fractionCount p =
        some (⟨if negative then -(mantissa : Int) else mantissa, x - fractionCount⟩, q) ∧
      after q = tail := by
  -- The three exponents with digits differ by their sign alone.
  have withDigits : ∀ {letter : Char} {sign ds : List Char} (minus : Bool),
      (letter = 'e' ∨ letter = 'E') → Rfc8259.Digits ds →
      ((minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
        (minus = false ∧ sign = [])) →
      after p = letter :: (sign ++ (ds ++ tail)) →
      ∃ q, exponentStage negative mantissa fractionCount p =
          some (⟨if negative then -(mantissa : Int) else mantissa,
            (if minus then -(Rfc8259.decimal ds : Int) else Rfc8259.decimal ds) - fractionCount⟩, q) ∧
        after q = tail := by
    intro letter sign ds minus isLetter digits signed eq
    have allDigits : ∀ c ∈ ds, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨d, more, rfl⟩ := List.exists_cons_of_ne_nil digits.1
    have first := allDigits d (by simp)
    -- The letter is read.
    obtain ⟨q1, marked, eq1⟩ : ∃ q1, marker p = some q1 ∧ after q1 = sign ++ (d :: more ++ tail) := by
      rcases marker_cases p with ⟨other, q1, -, marked, eq1⟩ | ⟨-, lower, upper⟩
      · rw [eq1, List.cons.injEq] at eq
        exact ⟨q1, marked, eq.2⟩
      · rcases isLetter with rfl | rfl <;> simp [eq] at lower upper
    -- The sign is read.
    obtain ⟨q2, sign, eq2⟩ := exponentSign_of_after (minus := minus) (rest := d :: more ++ tail)
      (by
        rcases signed with one | one | ⟨isFalse, empty⟩
        · exact .inl one
        · exact .inr (.inl one)
        · refine .inr (.inr ⟨isFalse, empty, ?_, ?_⟩) <;>
            (simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
             rintro rfl
             revert first
             decide)) eq1
    -- The digits are read up to the character that ends the number.
    obtain ⟨q3, read, eq3⟩ := digits_eq q2 0 0
    obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append allDigits (fun c mem => (stop c mem).1)
    rw [eq2, taken, foldl_digitStep allDigits] at read
    rw [eq2, dropped] at eq3
    refine ⟨q3, ?_, eq3⟩
    unfold exponentStage
    have some : ¬(0 + (d :: more).length = 0) := by simp
    simp only [marked, sign, read, some, ↓reduceIte]
    rfl
  cases exp with
  | none =>
    have marked : marker p = none := by
      rcases marker_cases p with ⟨letter, q, isLetter, -, eq1⟩ | ⟨marked, -, -⟩
      · have := stop letter (by rw [List.nil_append] at eq; rw [← eq, eq1]; rfl)
        rcases isLetter with rfl | rfl <;> simp at this
      · exact marked
    exact ⟨p, by simp only [exponentStage, marked]; rfl, by simpa using eq⟩
  | unsigned letter digits =>
    simpa using withDigits (sign := []) false letter digits (.inr (.inr ⟨rfl, rfl⟩)) (by simpa using eq)
  | plus letter digits =>
    simpa using withDigits (sign := ['+']) false letter digits (.inr (.inl ⟨rfl, rfl⟩)) (by simpa using eq)
  | minus letter digits =>
    simpa using withDigits (sign := ['-']) true letter digits (.inl ⟨rfl, rfl⟩) (by simpa using eq)

/-- What the reader returns from the fraction on is a fraction and an exponent of the model. -/
private theorem fractionStage_eq_some {negative : Bool} {whole : Nat} {p q : text.Pos}
    {n : Number} (h : fractionStage negative whole p = some (n, q)) :
    ∃ f fd e x, Rfc8259.Frac f fd ∧ Rfc8259.Exp e x ∧ after p = f ++ e ++ after q ∧
      (∀ c ∈ fd, digit c = true) ∧
      n = ⟨if negative then -((fd.foldl digitStep whole : Nat) : Int)
        else (fd.foldl digitStep whole : Nat), x - fd.length⟩ := by
  unfold fractionStage at h
  rcases expect_cases p '.' with ⟨q1, read, eq1⟩ | ⟨read, -⟩
  · obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    simp only [read, readDigits, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [bind, Option.bind] at h
      obtain ⟨e, x, exp, eq3, rfl⟩ := exponentStage_eq_some h
      have run := List.takeWhile_append_dropWhile (p := digit) (l := after q1)
      rw [← eq2, eq3] at run
      exact ⟨_, _, e, x, .some (digits_takeWhile some), exp, by simp [eq1, run],
        fun _ mem => of_mem_takeWhile mem, rfl⟩
  · simp only [read, bind, Option.bind] at h
    obtain ⟨e, x, exp, eq3, rfl⟩ := exponentStage_eq_some h
    exact ⟨[], [], e, x, .none, exp, by simpa using eq3, by simp, by simp⟩

/-- From the fraction on, the reader reads a fraction and an exponent of the model. -/
private theorem fractionStage_of_frac {negative : Bool} {whole : Nat} {p : text.Pos}
    {f fd e tail : List Char} {x : Int} (frac : Rfc8259.Frac f fd) (exp : Rfc8259.Exp e x)
    (eq : after p = f ++ (e ++ tail))
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    ∃ q, fractionStage negative whole p =
        some (⟨if negative then -((fd.foldl digitStep whole : Nat) : Int)
          else (fd.foldl digitStep whole : Nat), x - fd.length⟩, q) ∧
      after q = tail := by
  have next := head_exp exp stop
  unfold fractionStage
  cases frac with
  | none =>
    have read : expect p '.' = none := expect_eq_none fun head => by
      rw [eq, List.nil_append] at head
      exact (next '.' head).2 rfl
    obtain ⟨q, rest, eq3⟩ := exponentStage_of_exp (negative := negative) (mantissa := whole)
      (fractionCount := 0) exp (by simpa using eq) stop
    exact ⟨q, by simp only [read]; exact rest, eq3⟩
  | some digits =>
    have allDigits : ∀ c ∈ fd, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨q1, read, eq1⟩ := expect_of_after (by simpa using eq : after p = '.' :: (fd ++ (e ++ tail)))
    obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append allDigits (fun c mem => (next c mem).1)
    rw [eq1, taken] at readDigits
    rw [eq1, dropped] at eq2
    obtain ⟨q, rest, eq3⟩ := exponentStage_of_exp (negative := negative)
      (mantissa := fd.foldl digitStep whole) (fractionCount := fd.length) exp eq2 stop
    have some : fd.length ≠ 0 := fun empty => digits.1 (List.length_eq_zero_iff.mp empty)
    exact ⟨q, by simp only [read, readDigits, Nat.zero_add, some, ↓reduceIte]; exact rest, eq3⟩

/-- The digits of an integer part of the model are digits of the reader. -/
private theorem digit_of_intPart {ds : List Char} (int : Rfc8259.IntPart ds) :
    ∀ c ∈ ds, digit c = true := by
  rcases int with rfl | ⟨digits, -⟩
  · simp [digit]
  · exact fun c mem => digit_iff.mpr (digits.2 c mem)

/-- The mantissa that the reader builds is the value of the digits in the model. -/
private theorem foldl_digitStep_append {whole fd : List Char}
    (wholeDigits : ∀ c ∈ whole, digit c = true) (fdDigits : ∀ c ∈ fd, digit c = true) :
    fd.foldl digitStep (whole.foldl digitStep 0) = Rfc8259.decimal (whole ++ fd) := by
  rw [foldl_digitStep fdDigits, foldl_digitStep wholeDigits, Rfc8259.decimal, List.foldl_append]

/-- A number that the reader returns is a number of the model, with its mantissa and exponent. -/
theorem exists_number_of_number_eq_some {p q : text.Pos} {n : Number}
    (h : number p = some (n, q)) :
    ∃ cs, after p = cs ++ after q ∧ Rfc8259.Number cs n.mantissa n.exponent := by
  rw [number_eq] at h
  obtain ⟨negative, p1, sign, eq1⟩ : ∃ negative p1, minusSign p = (negative, p1) ∧
      after p = (if negative then ['-'] else []) ++ after p1 := by
    rcases minusSign_cases p with ⟨q, sign, eq⟩ | ⟨sign, -⟩
    · exact ⟨true, q, sign, by simpa using eq⟩
    · exact ⟨false, p, sign, by simp⟩
  obtain ⟨p2, read, eq2⟩ := digits_eq p1 0 0
  simp only [sign, read, Nat.zero_add] at h
  split at h
  · cases h
  · rename_i ok
    obtain ⟨f, fd, e, x, frac, exp, eq3, fdDigits, rfl⟩ := fractionStage_eq_some h
    have run := List.takeWhile_append_dropWhile (p := digit) (l := after p1)
    rw [← eq2, eq3, List.append_assoc] at run
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at ok
    -- The digits read are an integer part: a leading zero is the number zero alone.
    have int : Rfc8259.IntPart ((after p1).takeWhile digit) := by
      by_cases zero : ((after p1).takeWhile digit).head? = some '0'
      · left
        obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp zero
        obtain ⟨_, found, -⟩ := expect_of_after (c := '0') (by rw [← run, eq]; rfl)
        have short := ok.2 (by rw [found]; rfl)
        rw [eq] at short ⊢
        simp only [List.length_cons] at short
        rw [List.length_eq_zero_iff.mp (by omega : rest.length = 0)]
      · exact .inr ⟨digits_takeWhile ok.1, zero⟩
    have value := foldl_digitStep_append (whole := (after p1).takeWhile digit)
      (fun _ mem => of_mem_takeWhile mem) fdDigits
    cases negative
    · refine ⟨(after p1).takeWhile digit ++ f ++ e, by simp [eq1, run], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, value]
      exact .positive int frac exp
    · refine ⟨'-' :: (after p1).takeWhile digit ++ f ++ e, by simp [eq1, run], ?_⟩
      simp only [↓reduceIte, value]
      exact .negative int frac exp

/-- The reader reads a number of the model that a character after a value follows. -/
theorem number_of_number {p : text.Pos} {cs rest : List Char} {mantissa exponent : Int}
    (number : Rfc8259.Number cs mantissa exponent) (eq : after p = cs ++ rest)
    (follows : Follows rest) :
    ∃ q, Json.number p = some (⟨mantissa, exponent⟩, q) ∧ after q = rest := by
  have stop := follows.stop
  -- Both cases of the sign read one way.
  obtain ⟨negative, whole, f, fd, e, x, int, frac, exp, rfl, rfl, rfl⟩ : ∃ (negative : Bool) (whole f fd e : List Char) (x : Int),
      Rfc8259.IntPart whole ∧ Rfc8259.Frac f fd ∧ Rfc8259.Exp e x ∧
      cs = (if negative then ['-'] else []) ++ (whole ++ (f ++ e)) ∧
      mantissa = (if negative then -(Rfc8259.decimal (whole ++ fd) : Int)
        else Rfc8259.decimal (whole ++ fd)) ∧ exponent = x - fd.length := by
    cases number with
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
  obtain ⟨p1, sign, eq1⟩ : ∃ p1, minusSign p = (negative, p1) ∧
      after p1 = d :: more ++ (f ++ (e ++ rest)) := by
    rcases minusSign_cases p with ⟨q, sign, eq2⟩ | ⟨sign, head⟩
    · cases negative
      · rw [eq] at eq2
        simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append,
          List.cons.injEq] at eq2
        have minus : digit '-' = true := by simpa [eq2.1] using first
        exact absurd minus (by decide)
      · rw [eq] at eq2
        exact ⟨q, sign, by simpa using eq2.symm⟩
    · cases negative
      · exact ⟨p, sign, by simpa using eq⟩
      · simp [eq] at head
  -- The digits of the integer part are read up to the fraction, the exponent or the end.
  obtain ⟨p2, read, eq2⟩ := digits_eq p1 0 0
  obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append (tail := f ++ (e ++ rest)) wholeDigits
    (head_frac frac (head_exp exp stop))
  rw [eq1, taken] at read
  rw [eq1, dropped] at eq2
  -- A leading zero is the number zero alone.
  have lead : ((expect p1 '0').isSome && decide ((d :: more).length > 1)) = false := by
    rcases int with one | ⟨-, head⟩
    · obtain ⟨-, rfl⟩ := List.cons.inj one
      simp
    · rw [expect_eq_none (by rw [eq1]; simpa using head)]
      rfl
  obtain ⟨q, stage, eq3⟩ := fractionStage_of_frac (negative := negative)
    (whole := (d :: more).foldl digitStep 0) frac exp eq2 stop
  refine ⟨q, ?_, eq3⟩
  rw [number_eq]
  have some : decide ((d :: more).length = 0) = false := by simp
  simp only [sign, read, Nat.zero_add, lead, some, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    stage, foldl_digitStep_append wholeDigits fdDigits]

end EthLib.Base.Json
