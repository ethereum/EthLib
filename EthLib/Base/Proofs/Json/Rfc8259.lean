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

/-- Whitespace of the model, then whitespace of the model, is whitespace of the model. -/
private theorem ws_append {a b : List Char} (first : Rfc8259.Ws a) (second : Rfc8259.Ws b) :
    Rfc8259.Ws (a ++ b) :=
  fun c mem => (List.mem_append.mp mem).elim (first c) (second c)

/-- No character is whitespace of the model. -/
private theorem ws_nil : Rfc8259.Ws [] := fun _ mem => nomatch mem

/-- The whitespace skipped at a position is whitespace of the model, before what is left. -/
private theorem exists_ws_skipWhitespace (p : text.Pos) :
    ∃ ws, Rfc8259.Ws ws ∧ after p = ws ++ after (skipWhitespace p) :=
  ⟨(after p).takeWhile whitespace, ws_takeWhile _,
    by rw [after_skipWhitespace, List.takeWhile_append_dropWhile]⟩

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

/-! ## The reader returns values of the model -/

/-- A value that the reader returns is a value of the model after whitespace. -/
private def ValueSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {v : Value}, value fuel p = some (v, q) →
    ∃ ws cs, Rfc8259.Ws ws ∧ after p = ws ++ cs ++ after q ∧ Rfc8259.Value cs v.toModel

/-- The items that the reader returns for the rest of an array are values of the model.

They come after whitespace and before the closing bracket, and there is none only in `[]`. -/
private def ArraySound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc items : List Value} {empty : Bool},
    array fuel p acc empty = some (items, q) →
    ∃ ws cs closing rest, Rfc8259.Ws ws ∧ Rfc8259.Structural ']' closing ∧
      after p = ws ++ cs ++ closing ++ after q ∧ items = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Values cs (toModelItems rest))

/-- The members that the reader returns for the rest of an object are members of the model.

They come before the closing brace, and there is none only in `{}`. -/
private def ObjectSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc members : List (String × Value)} {empty : Bool},
    object fuel p acc empty = some (members, q) →
    ∃ cs closing rest, Rfc8259.Structural '}' closing ∧
      after p = cs ++ closing ++ after q ∧ members = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Members cs (toModelMembers rest))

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
      cases read : value n p with
      | none => simp [read] at h
      | some result =>
        obtain ⟨item, q1⟩ := result
        simp only [read, bind, Option.bind] at h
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
        cases readKey : string n (p.next notEnd) "" with
        | none => simp [readKey] at h
        | some result =>
          obtain ⟨key, q1⟩ := result
          simp only [readKey, bind, Option.bind] at h
          obtain ⟨ks, name, eq1, chars, rfl⟩ := exists_unescapes_of_string_eq_some n readKey
          obtain ⟨w1, space1, eq2⟩ := exists_ws_skipWhitespace q1
          cases readColon : expect (skipWhitespace q1) ':' with
          | none => simp [readColon] at h
          | some q2 =>
            simp only [readColon] at h
            have eq3 := after_of_expect readColon
            cases readValue : value n q2 with
            | none => simp [readValue] at h
            | some result =>
              obtain ⟨item, q3⟩ := result
              simp only [readValue] at h
              obtain ⟨w2, cs1, space2, eq4, first⟩ := values readValue
              obtain ⟨w3, space3, eq5⟩ := exists_ws_skipWhitespace q3
              have member := unescapes_iff_chars.mp chars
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

/-- A character that is read before the rest of a reader comes next in the text. -/
private theorem expect_bind {α : Type} {p : text.Pos} {c : Char} {k : text.Pos → Option α}
    {r : α} (h : (expect p c).bind k = some r) : ∃ q, after p = c :: after q ∧ k q = some r := by
  cases read : expect p c with
  | none =>
    rw [read] at h
    cases h
  | some q =>
    rw [read] at h
    exact ⟨q, after_of_expect read, h⟩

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
      cases readString : string n ((skipWhitespace p).next notEnd) "" with
      | none => simp [readString] at h
      | some result =>
        obtain ⟨content, q1⟩ := result
        simp only [readString, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ks, chars, eq2, un, rfl⟩ := exists_unescapes_of_string_eq_some n readString
        refine ⟨w0, '"' :: ks ++ ['"'], space0, by rw [eq0, start, quote, eq2]; simp, ?_⟩
        simpa [Value.toModel] using Rfc8259.Value.string (unescapes_iff_chars.mp un)
    · split at h
      · -- An object.
        rename_i brace
        cases readObject : object n (skipWhitespace ((skipWhitespace p).next notEnd)) [] true with
        | none => simp [readObject] at h
        | some result =>
          obtain ⟨members, q1⟩ := result
          simp only [readObject, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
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
          cases readArray : array n (skipWhitespace ((skipWhitespace p).next notEnd)) [] true with
          | none => simp [readArray] at h
          | some result =>
            obtain ⟨items, q1⟩ := result
            simp only [readArray, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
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
            obtain ⟨q1, e1, h⟩ := expect_bind h
            obtain ⟨q2, e2, h⟩ := expect_bind h
            obtain ⟨q3, e3, h⟩ := expect_bind h
            obtain ⟨rfl, rfl⟩ : Value.bool true = v ∧ q3 = q := by simpa using h
            exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .trueName⟩
          · split at h
            · -- The literal name of false.
              rename_i letter
              obtain ⟨q1, e1, h⟩ := expect_bind h
              obtain ⟨q2, e2, h⟩ := expect_bind h
              obtain ⟨q3, e3, h⟩ := expect_bind h
              obtain ⟨q4, e4, h⟩ := expect_bind h
              obtain ⟨rfl, rfl⟩ : Value.bool false = v ∧ q4 = q := by simpa using h
              exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3, e4]; simp, .falseName⟩
            · split at h
              · -- The literal name of null.
                rename_i letter
                obtain ⟨q1, e1, h⟩ := expect_bind h
                obtain ⟨q2, e2, h⟩ := expect_bind h
                obtain ⟨q3, e3, h⟩ := expect_bind h
                obtain ⟨rfl, rfl⟩ : Value.null = v ∧ q3 = q := by simpa using h
                exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .nullName⟩
              · -- Otherwise a number.
                cases readNumber : number (skipWhitespace p) with
                | none => simp [readNumber] at h
                | some result =>
                  obtain ⟨num, q1⟩ := result
                  simp only [readNumber, bind, Option.bind, pure, Option.some.injEq,
                    Prod.mk.injEq] at h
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

/-- A value that the reader returns for a text is the value that the model gives the text. -/
theorem jsonText_of_read {text : String} {v : Value} (h : read text = some v) :
    Rfc8259.JsonText text.toList v.toModel := by
  unfold read at h
  cases readValue : value (2 * text.length + 1) text.startPos with
  | none => simp [readValue] at h
  | some result =>
    obtain ⟨document, rest⟩ := result
    simp only [readValue, bind, Option.bind] at h
    split at h
    · rename_i atEnd
      obtain rfl : document = v := by simpa using h
      obtain ⟨ws, cs, space, eq, isValue⟩ := (sound text _).1 readValue
      obtain ⟨trailing, space2, eq2⟩ := exists_ws_skipWhitespace rest
      rw [atEnd, after_eq_nil_iff.mpr rfl, List.append_nil] at eq2
      exact ⟨ws, cs, trailing, space, isValue, space2, by rw [← after_startPos, eq, eq2]⟩
    · cases h

end EthLib.Base.Json
