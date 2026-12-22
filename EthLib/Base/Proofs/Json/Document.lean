module

public import EthLib.Base.Json.Document
public import EthLib.Base.Proofs.Json.Object
public import EthLib.Base.Proofs.Models.Rfc8259
public import EthLib.Base.Proofs.Json.Rfc8259
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF

/-!
# Proofs: a printed document reads back

The printer writes a text that the reader reads back, for a document whose objects repeat no name.

The reader rebuilds each object from its members, in increasing order of names.

So the document read back holds the same names and values, though a tree may differ in shape.

A name looked up in a rebuilt object gives the rebuilt value that the object held under it.

The model of RFC 8259 derives the printed text of every document, so the value reader reads it.
-/

@[expose] public section

namespace EthLib.Base.Json

open Lean

/-- No object of a document repeats a name, at any depth. -/
inductive Distinct : Lean.Json → Prop
  | null : Distinct .null
  | bool (b : Bool) : Distinct (.bool b)
  | num (number : JsonNumber) : Distinct (.num number)
  | str (text : String) : Distinct (.str text)
  | arr {items : Array Lean.Json} (each : ∀ item ∈ items, Distinct item) : Distinct (.arr items)
  | obj {members : Std.TreeMap.Raw String Lean.Json} (names : members.keys.Nodup)
      (each : ∀ name item, (name, item) ∈ members.toList → Distinct item) :
      Distinct (.obj members)

mutual

/-- The document that the reader builds from the text of a document whose objects repeat no name.

Each object is rebuilt from its members, in increasing order of names. -/
def canonical (document : Lean.Json) : Lean.Json :=
  match document with
  | .arr ⟨items⟩ => .arr ⟨canonicalItems items⟩
  | .obj ⟨⟨members⟩⟩ => .obj (canonicalMembers members ∅)
  | document => document
termination_by structural document

/-- The rebuilt items of an array. -/
def canonicalItems (items : List Lean.Json) : List Lean.Json :=
  match items with
  | [] => []
  | item :: rest => canonical item :: canonicalItems rest
termination_by structural items

/-- The rebuilt members of an object, inserted in increasing order of names after the others. -/
def canonicalMembers (members : Std.DTreeMap.Internal.Impl String fun _ => Lean.Json)
    (acc : Std.TreeMap.Raw String Lean.Json) : Std.TreeMap.Raw String Lean.Json :=
  match members with
  | .leaf => acc
  | .inner _ name item left right =>
    canonicalMembers right ((canonicalMembers left acc).insert name (canonical item))
termination_by structural members

end

/-! ## The members of an object in order -/

/-- The members of a tree, in order. -/
private def inorder : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json) →
    List (String × Lean.Json)
  | .leaf => []
  | .inner _ name item left right => inorder left ++ (name, item) :: inorder right

private theorem inorder_eq (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    inorder t = t.toListModel.map fun e => (e.1, e.2) := by
  induction t with
  | leaf => rfl
  | inner _ k v l r ihl ihr => simp [inorder, ihl, ihr]

private theorem toList_mk (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    (⟨⟨t⟩⟩ : Std.TreeMap.Raw String Lean.Json).toList = inorder t := by
  rw [inorder_eq, ← Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
  rfl

private theorem keys_mk (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    (⟨⟨t⟩⟩ : Std.TreeMap.Raw String Lean.Json).keys = (inorder t).map Prod.fst := by
  rw [← toList_mk, Std.TreeMap.Raw.map_fst_toList_eq_keys]

/-- Induction over documents, with a hypothesis for each item and each member. -/
private theorem induct (P : Lean.Json → Prop) (null : P .null) (bool : ∀ b, P (.bool b))
    (num : ∀ n, P (.num n)) (str : ∀ s, P (.str s))
    (arr : ∀ items : List Lean.Json, (∀ x ∈ items, P x) → P (.arr ⟨items⟩))
    (obj : ∀ t, (∀ p ∈ inorder t, P p.2) → P (.obj ⟨⟨t⟩⟩)) (j : Lean.Json) : P j :=
  go j
where
  go (j : Lean.Json) : P j := match j with
    | .null => null
    | .bool b => bool b
    | .num n => num n
    | .str s => str s
    | .arr ⟨items⟩ => arr items (goItems items)
    | .obj ⟨⟨t⟩⟩ => obj t (goMembers t)
  termination_by structural j
  goItems (items : List Lean.Json) : ∀ x ∈ items, P x := match items with
    | [] => by simp
    | x :: xs => List.forall_mem_cons.2 ⟨go x, goItems xs⟩
  termination_by structural items
  goMembers (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
      ∀ p ∈ inorder t, P p.2 := match t with
    | .leaf => by simp [inorder]
    | .inner _ k v l r => by
      have hl := goMembers l
      have hv := go v
      have hr := goMembers r
      simp only [inorder, List.mem_append, List.mem_cons]
      rintro p (hp | rfl | hp)
      · exact hl p hp
      · exact hv
      · exact hr p hp
  termination_by structural t

/-! ## Inserting members in order -/

/-- The members of a list inserted in order, each value mapped first. -/
private def insertAll (g : Lean.Json → Lean.Json) (l : List (String × Lean.Json))
    (acc : Std.TreeMap.Raw String Lean.Json) : Std.TreeMap.Raw String Lean.Json :=
  l.foldl (fun a p => a.insert p.1 (g p.2)) acc

private theorem getElem?_insertAll_of_not_mem (g : Lean.Json → Lean.Json) {name : String} :
    ∀ (l : List (String × Lean.Json)) (acc : Std.TreeMap.Raw String Lean.Json), acc.WF →
      name ∉ l.map Prod.fst → (insertAll g l acc)[name]? = acc[name]?
  | [], _, _, _ => rfl
  | (k, v) :: r, acc, h, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [insertAll, List.foldl_cons]
    rw [← insertAll, getElem?_insertAll_of_not_mem g r _ h.insert hn.2,
      Std.TreeMap.Raw.getElem?_insert h]
    have : ¬ compare k name = .eq := fun e => hn.1 (Std.LawfulEqOrd.compare_eq_iff_eq.mp e).symm
    simp [this]

private theorem getElem?_insertAll_of_mem (g : Lean.Json → Lean.Json) {name : String}
    {v : Lean.Json} :
    ∀ (l : List (String × Lean.Json)) (acc : Std.TreeMap.Raw String Lean.Json), acc.WF →
      (l.map Prod.fst).Nodup → (name, v) ∈ l → (insertAll g l acc)[name]? = some (g v)
  | [], _, _, _, hm => by simp at hm
  | (k, w) :: r, acc, h, hd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [insertAll, List.foldl_cons]
    rw [← insertAll]
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      rw [getElem?_insertAll_of_not_mem g r _ h.insert hd.1,
        Std.TreeMap.Raw.getElem?_insert h]
      simp
    · exact getElem?_insertAll_of_mem g r _ h.insert hd.2 hm

/-- A string is its own rebuilt document. -/
@[simp] theorem canonical_str (text : String) : canonical (.str text) = .str text := by
  simp [canonical]

/-- The rebuilt items are the items rebuilt one by one. -/
private theorem canonicalItems_eq (items : List Lean.Json) :
    canonicalItems items = items.map canonical := by
  induction items with
  | nil => simp [canonicalItems]
  | cons x xs ih => simp [canonicalItems, ih]

/-- The rebuilt array holds the rebuilt items. -/
@[simp] theorem canonical_arr (items : Array Lean.Json) :
    canonical (.arr items) = .arr (items.map canonical) := by
  obtain ⟨items⟩ := items
  simp [canonical, canonicalItems_eq]

/-- The rebuilt members are inserted in order, each with its rebuilt value. -/
private theorem canonicalMembers_eq (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json))
    (acc : Std.TreeMap.Raw String Lean.Json) :
    canonicalMembers t acc = (inorder t).foldl (fun a p => a.insert p.1 (canonical p.2)) acc := by
  induction t generalizing acc with
  | leaf => simp [canonicalMembers, inorder]
  | inner _ k v l r ihl ihr => simp [canonicalMembers, inorder, ihl, ihr]

/-! ## The text of a document -/

/-- The text of one character of a string. -/
private def esc (c : Char) : List Char := (escape "" c).toList

private theorem escape_toList (acc : String) (c : Char) :
    (escape acc c).toList = acc.toList ++ esc c := by
  unfold esc escape
  repeat' split
  all_goals simp_all [String.toList_append, String.toList_push]

private theorem foldl_escape_toList :
    ∀ (cs : List Char) (acc : String), (cs.foldl escape acc).toList = acc.toList ++ cs.flatMap esc
  | [], _ => by simp
  | c :: cs, acc => by simp [foldl_escape_toList cs, escape_toList]

private theorem esc_of_plain {c : Char} (h : plain c = true) : esc c = [c] := by
  obtain ⟨low, h1, h2⟩ := plain_eq_true_iff.1 h
  have h3 : ¬c.toNat < 32 := by omega
  have h4 : c ≠ '\n' := by rintro rfl; exact h3 (by decide)
  have h5 : c ≠ '\r' := by rintro rfl; exact h3 (by decide)
  simp [esc, escape, h1, h2, h3, h4, h5]

/-- Characters that are all plain escape to themselves. -/
private theorem flatMap_esc_of_plain :
    ∀ cs : List Char, cs.dropWhile plain = [] → cs.flatMap esc = cs
  | [], _ => by simp
  | c :: cs, h => by
    by_cases hc : plain c = true
    · rw [List.dropWhile_cons_of_pos hc] at h
      simp [esc_of_plain hc, flatMap_esc_of_plain cs h]
    · simp [List.dropWhile_cons_of_neg hc] at h

private theorem writeString_toList (s acc : String) :
    (writeString s acc).toList = acc.toList ++ '"' :: (s.toList.flatMap esc ++ ['"']) := by
  unfold writeString
  split
  · rename_i all
    -- Every character is plain, so each one escapes to itself.
    have plainAll : s.toList.dropWhile plain = [] := by
      rw [← after_startPos, ← after_plainEnd, all, (after_eq_nil_iff).2 rfl]
    simp [flatMap_esc_of_plain _ plainAll, String.toList_push, String.toList_append]
  · simp [foldl_escape_toList, String.toList_push]

/-- The text of a natural number with a count of decimal places. -/
private def numBody (k e : Nat) : List Char :=
  let ds := Nat.toDigits 10 k
  if e = 0 then ds
  else if e < ds.length then ds.take (ds.length - e) ++ '.' :: ds.drop (ds.length - e)
  else if e - ds.length ≤ maxFractionZeros then
    '0' :: '.' :: (List.replicate (e - ds.length) '0' ++ ds)
  else '0' :: '.' :: ds ++ 'e' :: '-' :: Nat.toDigits 10 (e - ds.length)

/-- The text of a number. -/
private def numText (n : JsonNumber) : List Char :=
  (if n.mantissa < 0 then ['-'] else []) ++ numBody n.mantissa.natAbs n.exponent

/-- Pushing a character `j` times appends `j` copies of it. -/
private theorem toList_pushn (s : String) (c : Char) (j : Nat) :
    (s.pushn c j).toList = s.toList ++ List.replicate j c := by
  induction j with
  | zero => simp [String.pushn_eq_repeat_push, Nat.repeat]
  | succ j ih =>
    rw [String.pushn_eq_repeat_push] at ih ⊢
    simp only [Nat.repeat, String.toList_push, ih]
    simp [List.replicate_succ']

private theorem writeNumber_toList (n : JsonNumber) (acc : String) :
    (writeNumber n acc).toList = acc.toList ++ numText n := by
  unfold writeNumber numText
  -- The sign is written first, so the rest is the text of the magnitude.
  generalize hs : (if n.mantissa < 0 then acc.push '-' else acc) = a
  have ha : a.toList = acc.toList ++ if n.mantissa < 0 then ['-'] else [] := by
    rw [← hs]
    split <;> simp [String.toList_push]
  rw [← List.append_assoc, ← ha]
  unfold numBody
  have repr_length : ∀ k : Nat, k.repr.length = (Nat.toDigits 10 k).length := fun k => by
    rw [← String.length_toList, Nat.toList_repr]
  dsimp only
  simp only [repr_length]
  split <;> (try split) <;> (try split) <;>
    simp [String.toList_append, String.toList_push, toList_pushn]

/-- The members of a list as the text writes them, each after a comma but the first. -/
private def wm : List (String × Lean.Json) → String → Bool → String
  | [], acc, _ => acc
  | (k, v) :: r, acc, first =>
    wm r (write v ((writeString k (if first then acc else acc.push ',')).push ':')) false

private theorem wm_append :
    ∀ (l₁ l₂ : List (String × Lean.Json)) (acc : String) (first : Bool),
      wm (l₁ ++ l₂) acc first = wm l₂ (wm l₁ acc first) (first && l₁.isEmpty)
  | [], _, _, _ => by simp [wm]
  | (k, v) :: r, l₂, acc, first => by simp [wm, wm_append r]

private theorem writeMembers_eq (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    ∀ (acc : String) (first : Bool),
      writeMembers t acc first = (wm (inorder t) acc first, first && (inorder t).isEmpty) := by
  induction t with
  | leaf => intro acc first; simp [writeMembers, inorder, wm]
  | inner _ k v l r ihl ihr =>
    intro acc first
    rw [writeMembers, ihl]
    simp only [inorder, ihr, wm_append, wm]
    simp

/-- A document whose text after other text is that text, then its own. -/
private def Appends (j : Lean.Json) : Prop :=
  ∀ acc : String, (write j acc).toList = acc.toList ++ (write j "").toList

private theorem writeItems_toList :
    ∀ (l : List Lean.Json), (∀ x ∈ l, Appends x) → ∀ (acc : String) (first : Bool),
      (writeItems l acc first).toList = acc.toList ++ (writeItems l "" first).toList
  | [], _, _, _ => by simp [writeItems]
  | x :: xs, h, acc, first => by
    have hx := h x (by simp)
    have hxs := writeItems_toList xs (fun y hy => h y (by simp [hy]))
    simp only [writeItems]
    rw [hxs (write x (if first then acc else acc.push ',')),
      hxs (write x (if first then "" else "".push ',')), hx (if first then acc else acc.push ','),
      hx (if first then "" else "".push ',')]
    cases first <;> simp [String.toList_push]

private theorem wm_toList :
    ∀ (l : List (String × Lean.Json)), (∀ p ∈ l, Appends p.2) → ∀ (acc : String) (first : Bool),
      (wm l acc first).toList = acc.toList ++ (wm l "" first).toList
  | [], _, _, _ => by simp [wm]
  | (k, v) :: r, h, acc, first => by
    have hv := h (k, v) (by simp)
    have hr := wm_toList r (fun p hp => h p (by simp [hp]))
    simp only [wm]
    rw [hr, hr (write v _), hv, hv ((writeString k _).push ':')]
    cases first <;> simp [String.toList_push, writeString_toList]

/-- The text of a document after other text is that text, then its own. -/
private theorem write_toList (j : Lean.Json) :
    ∀ acc : String, (write j acc).toList = acc.toList ++ (write j "").toList := by
  refine induct Appends ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro acc; simp [write, String.toList_append]
  · intro b acc; cases b <;> simp [write, String.toList_append]
  · intro n acc; simp [write, writeNumber_toList]
  · intro s acc; simp [write, writeString_toList]
  · intro items h acc
    simp [write, String.toList_push, writeItems_toList items h (acc.push '['),
      writeItems_toList items h "["]
  · intro t h acc
    simp [write, writeMembers_eq, String.toList_push, wm_toList (inorder t) h (acc.push '{'),
      wm_toList (inorder t) h "{"]

/-- The text of a document, as characters. -/
private def text (j : Lean.Json) : List Char := (write j "").toList

private theorem text_arr (items : List Lean.Json) :
    text (.arr ⟨items⟩) = '[' :: ((writeItems items "" true).toList ++ [']']) := by
  simp [text, write, String.toList_push, writeItems_toList items (fun x _ => write_toList x) "["]

private theorem writeItems_cons_true (x : Lean.Json) (xs : List Lean.Json) :
    (writeItems (x :: xs) "" true).toList = text x ++ (writeItems xs "" false).toList := by
  simp [writeItems, text, writeItems_toList xs (fun x _ => write_toList x) (write x "")]

private theorem writeItems_cons_false (x : Lean.Json) (xs : List Lean.Json) :
    (writeItems (x :: xs) "" false).toList =
      ',' :: (text x ++ (writeItems xs "" false).toList) := by
  simp [writeItems, text, writeItems_toList xs (fun x _ => write_toList x) (write x _),
    write_toList x ","]

private theorem text_obj (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    text (.obj ⟨⟨t⟩⟩) = '{' :: ((wm (inorder t) "" true).toList ++ ['}']) := by
  simp [text, write, writeMembers_eq, String.toList_push,
    wm_toList (inorder t) (fun p _ => write_toList p.2) "{"]

private theorem wm_cons (k : String) (v : Lean.Json) (r : List (String × Lean.Json))
    (first : Bool) :
    (wm ((k, v) :: r) "" first).toList = (if first then [] else [',']) ++
      '"' :: (k.toList.flatMap esc ++ '"' :: ':' :: (text v ++ (wm r "" false).toList)) := by
  simp only [wm]
  rw [wm_toList r (fun p _ => write_toList p.2), write_toList v]
  cases first <;> simp [writeString_toList, String.toList_push, text]

/-! ## The value of a document -/

mutual

/-- The value that the reader builds from the printed text of a document. -/
def toValue (j : Lean.Json) : Value :=
  match j with
  | .null => .null
  | .bool b => .bool b
  -- Lean holds a number as its mantissa times ten to the power of minus its exponent.
  | .num n => .num { mantissa := n.mantissa, exponent := -(n.exponent : Int) }
  | .str s => .str s
  | .arr ⟨items⟩ => .arr (toValueItems items)
  | .obj ⟨⟨t⟩⟩ => .obj (toValueMembers t)
termination_by structural j

/-- The values of the items of an array. -/
def toValueItems (items : List Lean.Json) : List Value :=
  match items with
  | [] => []
  | x :: xs => toValue x :: toValueItems xs
termination_by structural items

/-- The members of an object as values, in order. -/
def toValueMembers (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    List (String × Value) :=
  match t with
  | .leaf => []
  | .inner _ k v l r => toValueMembers l ++ (k, toValue v) :: toValueMembers r
termination_by structural t

end

private theorem toValueItems_eq (items : List Lean.Json) :
    toValueItems items = items.map toValue := by
  induction items with
  | nil => simp [toValueItems]
  | cons x xs ih => simp [toValueItems, ih]

/-- The value of an array holds the values of its items. -/
@[simp] theorem toValue_arr (items : Array Lean.Json) :
    toValue (.arr items) = .arr (items.toList.map toValue) := by
  obtain ⟨items⟩ := items
  simp [toValue, toValueItems_eq]

private theorem toValueMembers_eq (t : Std.DTreeMap.Internal.Impl String (fun _ => Lean.Json)) :
    toValueMembers t = (inorder t).map fun p => (p.1, toValue p.2) := by
  induction t with
  | leaf => simp [toValueMembers, inorder]
  | inner _ k v l r ihl ihr => simp [toValueMembers, inorder, ihl, ihr]

/-! ## The text of a document in the model of RFC 8259 -/

/-- A hex digit that the printer writes is a hex digit of the model, with its value. -/
private theorem hex_hexDigitChar : ∀ n : Fin 16, Models.Rfc8259.Hex (hexDigitChar n) n := by
  unfold Models.Rfc8259.Hex
  decide

/-- The text of a character, then characters of a string in the model, are characters of a string.

It stands for that character, then for the characters of the text after it. -/
private theorem chars_esc {c : Char} {cs ds : List Char} (rest : Models.Rfc8259.Chars cs ds) :
    Models.Rfc8259.Chars (esc c ++ cs) (c :: ds) := by
  -- The printer writes four characters as a two-character escape of the table of §7.
  by_cases h1 : c = '"'
  · subst h1
    exact .short (e := '"') (by decide) rest
  by_cases h2 : c = '\\'
  · subst h2
    exact .short (e := '\\') (by decide) rest
  by_cases h3 : c = '\n'
  · subst h3
    exact .short (e := 'n') (by decide) rest
  by_cases h4 : c = '\r'
  · subst h4
    exact .short (e := 'r') (by decide) rest
  by_cases h5 : c.toNat < 0x20
  · -- It writes any other control character as a Unicode escape of `00` and two hex digits.
    have e : esc c = ['\\', 'u', '0', '0', hexDigitChar ⟨c.toNat / 16, by omega⟩,
        hexDigitChar ⟨c.toNat % 16, Nat.mod_lt _ (by decide)⟩] := by
      unfold esc escape
      simp only [h1, h2, h3, h4, h5, ite_false, dite_true, String.toList_push,
        String.toList_append]
      rw [show "\\u00".toList = ['\\', 'u', '0', '0'] from rfl]
      simp
    have zero : Models.Rfc8259.Hex '0' 0 := hex_hexDigitChar 0
    have escaped := Models.Rfc8259.Chars.unicode (n := c.toNat)
      ⟨0, 0, _, _, zero, zero, hex_hexDigitChar ⟨c.toNat / 16, by omega⟩,
        hex_hexDigitChar ⟨c.toNat % 16, Nat.mod_lt _ (by decide)⟩, by dsimp only; omega⟩
      (.inl (by omega)) rest
    rw [e]
    simpa [Char.ofNat_toNat] using escaped
  · -- It writes every other character as itself, which the rule `unescaped` of the model admits.
    rw [esc_of_plain (plain_eq_true_iff.2 ⟨by omega, h1, h2⟩)]
    exact .unescaped (by omega) h1 h2 rest

/-- The text of the characters of a string stands for those characters in the model. -/
private theorem chars_flatMap_esc : ∀ cs : List Char, Models.Rfc8259.Chars (cs.flatMap esc) cs
  | [] => .nil
  | c :: cs => by
    rw [List.flatMap_cons]
    exact chars_esc (chars_flatMap_esc cs)

/-- Leading zeros do not change the value of the digits of the model. -/
private theorem decimal_replicate_zero (j : Nat) (ds : List Char) :
    Models.Rfc8259.decimal (List.replicate j '0' ++ ds) = Models.Rfc8259.decimal ds := by
  simp only [Json.decimal_eq_ofDigitChars, Nat.ofDigitChars_append,
    Nat.ofDigitChars_replicate_zero, Nat.mul_zero]

/-- The magnitude of a number is written as an integer part, a fraction and an exponent. -/
private theorem numBody_cases (k e : Nat) :
    ∃ whole frac digits exp x, Models.Rfc8259.IntPart whole ∧ Models.Rfc8259.Frac frac digits ∧
      Models.Rfc8259.Exp exp x ∧ numBody k e = whole ++ frac ++ exp ∧
      Models.Rfc8259.decimal (whole ++ digits) = k ∧ x - digits.length = -(e : Int) := by
  -- The digits of a natural number are digits of the model, with that number as their value.
  have isDigits : ∀ k, Models.Rfc8259.Digits (Nat.toDigits 10 k) := fun k =>
    ⟨Nat.toDigits_ne_nil, fun c mem => by
      simpa [digit, Models.Rfc8259.Digit] using digit_of_mem_toDigits mem⟩
  have decimalOf : ∀ k, Models.Rfc8259.decimal (Nat.toDigits 10 k) = k := fun k => by
    rw [decimal_eq_ofDigitChars, Nat.ofDigitChars_ten_toDigits]
  -- They are an integer part: a positive number has no leading zero.
  have isInt : ∀ k, Models.Rfc8259.IntPart (Nat.toDigits 10 k) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | positive
    · exact .inl (Nat.toDigits_zero 10)
    · exact .inr ⟨isDigits k, head?_toDigits_ne_zero k positive⟩
  have nonempty : ∀ k, (Nat.toDigits 10 k).length ≠ 0 := fun k => by
    simp
  unfold numBody
  dsimp only
  -- No decimal places: the integer part is all the digits.
  by_cases h0 : e = 0
  · subst h0
    exact ⟨_, [], [], [], 0, isInt k, .none, .none, by simp, by simpa using decimalOf k, by simp⟩
  simp only [h0, ↓reduceIte]
  -- The point falls inside the digits: the integer part is the digits before it.
  by_cases h1 : e < (Nat.toDigits 10 k).length
  · simp only [h1, ↓reduceIte]
    have hd := isDigits k
    have hk : k ≠ 0 := by
      rintro rfl
      have := nonempty 0
      simp [Nat.toDigits_zero] at h1
      omega
    have hhead := head?_toDigits_ne_zero k (Nat.pos_of_ne_zero hk)
    have hj : 0 < (Nat.toDigits 10 k).length - e := by omega
    refine ⟨(Nat.toDigits 10 k).take ((Nat.toDigits 10 k).length - e),
      '.' :: (Nat.toDigits 10 k).drop ((Nat.toDigits 10 k).length - e),
      (Nat.toDigits 10 k).drop ((Nat.toDigits 10 k).length - e), [], 0, .inr ⟨⟨?_, ?_⟩, ?_⟩,
      .some ⟨?_, ?_⟩, .none, by simp, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · exact fun c mem => hd.2 c (List.mem_of_mem_take mem)
    · rw [List.head?_take]
      simpa [show (Nat.toDigits 10 k).length - e ≠ 0 by omega] using hhead
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · exact fun c mem => hd.2 c (List.mem_of_mem_drop mem)
    · rw [List.take_append_drop, decimalOf]
    · simp
      omega
  simp only [h1, ↓reduceIte]
  -- Up to the limit of zeros: the integer part is `0`, and the zeros start the fraction.
  by_cases h2 : e - (Nat.toDigits 10 k).length ≤ maxFractionZeros
  · simp only [h2, ↓reduceIte]
    refine ⟨['0'],
      '.' :: (List.replicate (e - (Nat.toDigits 10 k).length) '0' ++ Nat.toDigits 10 k),
      List.replicate (e - (Nat.toDigits 10 k).length) '0' ++ Nat.toDigits 10 k, [], 0,
      .inl rfl, .some ⟨?_, ?_⟩, .none, by simp, ?_, ?_⟩
    · simp [Nat.toDigits_ne_nil]
    · intro c mem
      rcases List.mem_append.1 mem with m | m
      · rw [(List.eq_of_mem_replicate m)]
        simp [Models.Rfc8259.Digit]
      · exact (isDigits k).2 c m
    · have := decimal_replicate_zero (e - (Nat.toDigits 10 k).length + 1) (Nat.toDigits 10 k)
      rw [List.replicate_succ] at this
      simpa [decimalOf] using this
    · have := nonempty k
      simp
      omega
  · simp only [h2, ↓reduceIte]
    -- Past the limit: `0.`, the digits, then `e-` and the places beyond the digits.
    refine ⟨['0'], '.' :: Nat.toDigits 10 k, Nat.toDigits 10 k,
      'e' :: '-' :: Nat.toDigits 10 (e - (Nat.toDigits 10 k).length),
      -((e - (Nat.toDigits 10 k).length : Nat) : Int), .inl rfl, .some (isDigits k),
      ?_, by simp, ?_, ?_⟩
    · simpa [decimalOf] using Models.Rfc8259.Exp.minus (.inl rfl) (isDigits _)
    · have := decimal_replicate_zero 1 (Nat.toDigits 10 k)
      simpa [decimalOf] using this
    · have := nonempty k
      omega

/-- The text of a number is a number of the model, with its mantissa and its negated exponent. -/
private theorem number_numText (n : JsonNumber) :
    Models.Rfc8259.Number (numText n) n.mantissa (-(n.exponent : Int)) := by
  obtain ⟨m, e⟩ := n
  obtain ⟨whole, frac, digits, exp, x, hi, hf, hx, hb, hd, hl⟩ := numBody_cases m.natAbs e
  unfold numText
  dsimp only
  rw [hb]
  -- A negative mantissa puts a minus sign before the text of its magnitude.
  by_cases hm : m < 0
  · simp only [hm, ↓reduceIte]
    have := Models.Rfc8259.Number.negative hi hf hx
    rw [hd, hl] at this
    have e1 : m = -(m.natAbs : Int) := by omega
    rw [e1]
    simpa using this
  · simp only [hm, ↓reduceIte]
    have := Models.Rfc8259.Number.positive hi hf hx
    rw [hd, hl] at this
    have e1 : m = (m.natAbs : Int) := by omega
    rw [e1]
    simpa using this

/-- The model derives the text of a document with the value of the document. -/
private def Derives (j : Lean.Json) : Prop :=
  Models.Rfc8259.Value (text j) (toValue j).toModel

/-- The texts of the items of an array, with a comma between them, are values of the model. -/
private theorem values_writeItems :
    ∀ (xs : List Lean.Json) (x : Lean.Json), (∀ y ∈ x :: xs, Derives y) →
      Models.Rfc8259.Values (text x ++ (writeItems xs "" false).toList)
        (toModelItems ((x :: xs).map toValue))
  | [], x, h => by
    simpa [writeItems, toModelItems] using Models.Rfc8259.Values.one (h x (by simp))
  | y :: ys, x, h => by
    rw [writeItems_cons_false]
    simpa [toModelItems] using Models.Rfc8259.Values.cons (h x (by simp)) (.single ',')
      (values_writeItems ys y fun z hz => h z (by simp [hz]))

/-- The texts of the members of an object, with a comma between them, are members of the model. -/
private theorem members_wm :
    ∀ (r : List (String × Lean.Json)) (k : String) (v : Lean.Json),
      (∀ p ∈ (k, v) :: r, Derives p.2) →
      Models.Rfc8259.Members (wm ((k, v) :: r) "" true).toList
        (toModelMembers (((k, v) :: r).map fun p => (p.1, toValue p.2)))
  | [], k, v, h => by
    rw [wm_cons]
    simpa [wm, toModelMembers] using Models.Rfc8259.Members.one (chars_flatMap_esc k.toList)
      (.single ':') (h (k, v) (by simp))
  | (k', v') :: r, k, v, h => by
    -- The members after the first start with a comma.
    have comma : (wm ((k', v') :: r) "" false).toList =
        ',' :: (wm ((k', v') :: r) "" true).toList := by
      rw [wm_cons, wm_cons]
      simp
    rw [wm_cons k v, comma]
    simpa [toModelMembers] using Models.Rfc8259.Members.cons (chars_flatMap_esc k.toList)
      (.single ':') (h (k, v) (by simp)) (.single ',')
      (members_wm r k' v' fun p hp => h p (by simp [hp]))

/-- The model of RFC 8259 derives the text of every document, with the value of the document. -/
private theorem derives (j : Lean.Json) : Derives j := by
  refine induct Derives ?_ ?_ ?_ ?_ ?_ ?_ j
  · exact Models.Rfc8259.Value.nullName
  · intro b
    cases b
    · exact Models.Rfc8259.Value.falseName
    · exact Models.Rfc8259.Value.trueName
  · intro n
    have isNumber := Models.Rfc8259.Value.number (number_numText n)
    simpa [Derives, text, write, writeNumber_toList, toValue, Value.toModel] using isNumber
  · intro s
    have isString := Models.Rfc8259.Value.string (chars_flatMap_esc s.toList)
    simpa [Derives, text, write, writeString_toList, toValue, Value.toModel] using isString
  · intro items h
    simp only [Derives, text_arr, toValue, toValueItems_eq, Value.toModel]
    cases items with
    | nil =>
      simpa [writeItems, toModelItems] using
        Models.Rfc8259.Value.emptyArray (.single '[') (.single ']')
    | cons x xs =>
      rw [writeItems_cons_true]
      simpa using Models.Rfc8259.Value.array (.single '[') (values_writeItems xs x h)
        (.single ']')
  · intro t h
    simp only [Derives, text_obj, toValue, toValueMembers_eq, Value.toModel]
    cases members : inorder t with
    | nil =>
      simpa [wm, toModelMembers] using
        Models.Rfc8259.Value.emptyObject (.single '{') (.single '}')
    | cons member r =>
      obtain ⟨k, v⟩ := member
      rw [members] at h
      simpa using Models.Rfc8259.Value.object (.single '{') (members_wm r k v h)
        (.single '}')

/-- The model of RFC 8259 derives the printed text of a document, with the value of the document.

It assumes nothing about the document: the names of an object need not be distinct. -/
theorem jsonText_toText (document : Lean.Json) :
    Models.Rfc8259.JsonText (toText document).toList (toValue document).toModel :=
  ⟨[], text document, [], Models.Rfc8259.Ws.nil, derives document, Models.Rfc8259.Ws.nil,
    by simp [text, toText]⟩

/-- The reader reads the printed text of a document as the value of the document. -/
theorem read_toText (document : Lean.Json) : read (toText document) = some (toValue document) :=
  read_eq_some_iff.2 (jsonText_toText document)

/-! ## The document of the value read back -/

/-- A document whose value read back gives its rebuilt document, when it repeats no name. -/
private def Builds (j : Lean.Json) : Prop :=
  Distinct j → (toValue j).toJson = .ok (canonical j)

private theorem itemsToJson_map :
    ∀ (l : List Lean.Json) (acc : Array Lean.Json),
      (∀ x ∈ l, (toValue x).toJson = .ok (canonical x)) →
      itemsToJson (l.map toValue) acc = .ok (acc ++ (l.map canonical).toArray)
  | [], acc, _ => by simp [itemsToJson]
  | x :: xs, acc, h => by
    have hx := h x (by simp)
    simp only [List.map_cons, itemsToJson, hx]
    show itemsToJson (xs.map toValue) (acc.push (canonical x)) = _
    rw [itemsToJson_map xs _ (fun y hy => h y (by simp [hy]))]
    simp

private theorem membersToJson_map :
    ∀ (l : List (String × Lean.Json)) (acc : Std.TreeMap.Raw String Lean.Json), acc.WF →
      (l.map Prod.fst).Nodup → (∀ p ∈ l, acc.contains p.1 = false) →
      (∀ p ∈ l, (toValue p.2).toJson = .ok (canonical p.2)) →
      membersToJson (l.map fun p => (p.1, toValue p.2)) acc = .ok (insertAll canonical l acc)
  | [], acc, _, _, _, _ => by simp [membersToJson, insertAll]
  | (k, v) :: r, acc, wf, hd, hc, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have hv := h (k, v) (by simp)
    have hk := hc (k, v) (by simp)
    simp only at hv hk
    simp only [List.map_cons, membersToJson, hk, hv, Bool.false_eq_true, ite_false]
    show membersToJson (r.map fun p => (p.1, toValue p.2)) (acc.insert k (canonical v)) = _
    rw [membersToJson_map r _ wf.insert hd.2 ?_ (fun p hp => h p (by simp [hp]))]
    · rfl
    · intro p hp
      rw [Std.TreeMap.Raw.contains_insert wf, hc p (by simp [hp])]
      have : ¬ compare k p.1 = .eq := fun e =>
        hd.1 ((Std.LawfulEqOrd.compare_eq_iff_eq.mp e) ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [this]

private theorem builds (j : Lean.Json) : Builds j := by
  refine induct Builds ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro _; simp [toValue, Value.toJson, canonical]
  · intro b _; simp [toValue, Value.toJson, canonical]
  · intro n _
    obtain ⟨m, e⟩ := n
    cases e with
    | zero => simp [toValue, Value.toJson, canonical, Number.toJsonNumber, maxExponent]
    | succ k =>
      have : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl
      simp only [toValue, Value.toJson, canonical, Number.toJsonNumber, this]
  · intro s _; simp [toValue, Value.toJson, canonical]
  · intro items h hd
    cases hd with
    | arr each =>
      simp only [toValue, toValueItems_eq, Value.toJson]
      rw [itemsToJson_map items #[] (fun x hx => h x hx (each x (by simpa using hx))),
        canonical_arr]
      simp
      rfl
  · intro t h hd
    cases hd with
    | obj names each =>
      rw [keys_mk] at names
      simp only [toValue, toValueMembers_eq, Value.toJson]
      rw [membersToJson_map (inorder t) ∅ Std.TreeMap.Raw.WF.emptyc names
        (fun p _ => Std.TreeMap.Raw.contains_emptyc)
        (fun p hp => h p hp (each p.1 p.2 (by rw [toList_mk]; exact hp)))]
      simp only [canonical, canonicalMembers_eq, insertAll]
      rfl

/-- A printed document whose objects repeat no name reads back as its rebuilt document. -/
theorem ofText_toText {document : Lean.Json} (distinct : Distinct document) :
    ofText (toText document) = .ok (canonical document) := by
  simp only [ofText, read_toText]
  exact builds document distinct

/-- An object built from pairs of distinct names, each value without a repeated name. -/
theorem distinct_mkObj {pairs : List (String × Lean.Json)}
    (names : pairs.Pairwise fun a b => a.1 ≠ b.1) (each : ∀ pair ∈ pairs, Distinct pair.2) :
    Distinct (Json.mkObj pairs) := by
  rw [Toolchain.Json.mkObj_eq]
  have wf : (Std.TreeMap.Raw.ofList pairs compare).WF := Std.TreeMap.Raw.WF.ofList
  have keys : pairs.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    names.imp fun different equal => different (Std.LawfulEqOrd.compare_eq_iff_eq.mp equal)
  refine .obj (Std.TreeMap.Raw.nodup_keys wf) fun name item mem => ?_
  rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf] at mem
  by_cases h : name ∈ pairs.map Prod.fst
  · obtain ⟨⟨k, v⟩, hp, rfl⟩ := List.mem_map.mp h
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem Std.ReflCmp.compare_self keys hp] at mem
    cases mem
    exact each _ hp
  · rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using h)] at mem
    cases mem

/-- A name in a rebuilt well-formed object gives the rebuilt value that the object holds under it.

A name that the object does not hold gives none. -/
theorem getObjVal?_canonical {members : Std.TreeMap.Raw String Lean.Json} (wf : members.WF)
    (name : String) :
    (canonical (.obj members)).getObjVal? name =
      ((Json.obj members).getObjVal? name).map canonical := by
  obtain ⟨⟨t⟩⟩ := members
  have hc : canonical (.obj ⟨⟨t⟩⟩) = .obj (insertAll canonical (inorder t) ∅) := by
    simp [canonical, canonicalMembers_eq, insertAll]
  have hd : ((inorder t).map Prod.fst).Nodup := by
    rw [← keys_mk]
    exact Std.TreeMap.Raw.nodup_keys wf
  have key : (insertAll canonical (inorder t) ∅)[name]? =
      ((⟨⟨t⟩⟩ : Std.TreeMap.Raw String Lean.Json)[name]?).map canonical := by
    by_cases h : name ∈ (inorder t).map Prod.fst
    · obtain ⟨⟨k, v⟩, hp, rfl⟩ := List.mem_map.mp h
      have hm := hp
      rw [← toList_mk, Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf] at hm
      rw [hm, getElem?_insertAll_of_mem canonical _ _ Std.TreeMap.Raw.WF.emptyc hd hp]
      rfl
    · rw [getElem?_insertAll_of_not_mem canonical _ _ Std.TreeMap.Raw.WF.emptyc h,
        Std.TreeMap.Raw.getElem?_emptyc]
      cases hg : (⟨⟨t⟩⟩ : Std.TreeMap.Raw String Lean.Json)[name]? with
      | none => rfl
      | some v =>
        rw [← Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some wf, toList_mk] at hg
        exact absurd (List.mem_map.mpr ⟨_, hg, rfl⟩) h
  rw [hc, Toolchain.Json.getObjVal?_eq, Toolchain.Json.getObjVal?_eq]
  simp only [Std.TreeMap.Raw.get?_eq_getElem?, key]
  cases (⟨⟨t⟩⟩ : Std.TreeMap.Raw String Lean.Json)[name]? <;> rfl

/-- A name of an object built from pairs of distinct names gives its rebuilt value. -/
theorem getObjVal?_canonical_mkObj {pairs : List (String × Lean.Json)} {name : String}
    {value : Lean.Json} (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1)
    (member : (name, value) ∈ pairs) :
    (canonical (Json.mkObj pairs)).getObjVal? name = .ok (canonical value) := by
  rw [Toolchain.Json.mkObj_eq, getObjVal?_canonical Std.TreeMap.Raw.WF.ofList,
    ← Toolchain.Json.mkObj_eq, getObjVal?_mkObj distinct member]
  rfl

/-- A name that the pairs of an object do not hold is not found in its rebuilt object. -/
theorem getObjVal?_canonical_mkObj_of_not_mem {pairs : List (String × Lean.Json)}
    {name : String} (absent : name ∉ pairs.map Prod.fst) :
    (canonical (Json.mkObj pairs)).getObjVal? name = .error s!"property not found: {name}" := by
  rw [Toolchain.Json.mkObj_eq, getObjVal?_canonical Std.TreeMap.Raw.WF.ofList,
    ← Toolchain.Json.mkObj_eq, getObjVal?_mkObj_of_not_mem absent]
  rfl


/-- A number converts to a Lean JSON number exactly when its exponent is within the limit. -/
theorem Number.toJsonNumber_eq_some_iff {number : Number} {result : Lean.JsonNumber} :
    -- The number converts to `result`
    number.toJsonNumber = some result ↔
      -- exactly when its exponent does not exceed the scaling limit
      number.exponent ≤ maxExponent ∧
        -- and `result` holds its scaled integer or negative-exponent form.
        result = if 0 ≤ number.exponent then
          ⟨number.mantissa * (10 ^ number.exponent.toNat : Nat), 0⟩
        else ⟨number.mantissa, (-number.exponent).toNat⟩ := by
  rcases number with ⟨mantissa, exponent⟩
  cases exponent with
  | ofNat x =>
    simp only [Number.toJsonNumber]
    have hto : (Int.ofNat x).toNat = x := rfl
    have hnonneg : (0 : Int) ≤ Int.ofNat x := Int.natCast_nonneg x
    rw [hto, ite_eq_left hnonneg]
    by_cases hx : x ≤ maxExponent
    · rw [ite_eq_left hx]
      constructor
      · intro h
        exact ⟨Int.ofNat_le.mpr hx, (Option.some.inj h).symm⟩
      · rintro ⟨-, h⟩
        rw [h]
    · rw [ite_eq_right hx]
      constructor
      · intro h
        cases h
      · rintro ⟨hle, -⟩
        omega
  | negSucc x =>
    simp only [Number.toJsonNumber]
    rw [ite_eq_right (by omega : ¬ (0 : Int) ≤ Int.negSucc x)]
    have hto : (-Int.negSucc x).toNat = x + 1 := by simp [Int.negSucc_eq]
    rw [hto]
    constructor
    · intro h
      exact ⟨by omega, (Option.some.inj h).symm⟩
    · rintro ⟨-, h⟩
      rw [h]

/-- Array items append their converted Lean JSON values onto the accumulator in order. -/
private theorem itemsToJson_eq_ok_iff :
    ∀ {items : List Value} {acc values : Array Lean.Json},
      itemsToJson items acc = .ok values ↔
        ∃ added : List Lean.Json,
          values.toList = acc.toList ++ added ∧ items.mapM Value.toJson = .ok added
  | [], acc, values => by
    rw [itemsToJson]
    constructor
    · intro h
      refine ⟨[], ?_, rfl⟩
      cases Except.ok.inj h
      exact (List.append_nil _).symm
    · rintro ⟨added, hlist, hmap⟩
      have hnil : [] = added := Except.ok.inj hmap
      subst hnil
      rw [List.append_nil] at hlist
      rw [Array.toList_inj.mp hlist]
  | item :: rest, acc, values => by
    rw [itemsToJson]
    cases hitem : item.toJson with
    | error err =>
      constructor
      · intro h
        cases h
      · rintro ⟨added, -, hmap⟩
        simp [List.mapM_cons, hitem, bind, Except.bind] at hmap
    | ok head =>
      constructor
      · intro h
        obtain ⟨tail, hlist, hmap⟩ := (itemsToJson_eq_ok_iff (items := rest)).mp h
        refine ⟨head :: tail, ?_, ?_⟩
        · rw [Array.toList_push, List.append_assoc] at hlist
          exact hlist
        · simp [List.mapM_cons, hitem, hmap, bind, Except.bind, pure, Except.pure]
      · rintro ⟨added, hlist, hmap⟩
        simp only [List.mapM_cons, hitem, bind, Except.bind, pure, Except.pure] at hmap
        cases hrest : rest.mapM Value.toJson with
        | error err => simp [hrest] at hmap
        | ok tail =>
          simp only [hrest, Except.ok.injEq] at hmap
          subst hmap
          apply (itemsToJson_eq_ok_iff (items := rest)).mpr
          refine ⟨tail, ?_, hrest⟩
          rw [Array.toList_push, List.append_assoc]
          exact hlist

/-- An array value converts to a Lean JSON array exactly when every item converts in order. -/
theorem Value.toJson_arr_eq_ok_iff {items : List Value} {values : Array Lean.Json} :
    -- Converting the array gives `values`
    (Value.arr items).toJson = .ok (.arr values) ↔
      -- exactly when mapping conversion over `items` gives `values.toList`.
      items.mapM Value.toJson = .ok values.toList := by
  have harr : (Value.arr items).toJson = .ok (.arr values) ↔
      itemsToJson items #[] = .ok values := by
    rw [Value.toJson]
    cases h : itemsToJson items #[] <;> simp [bind, Except.bind, pure, Except.pure]
  rw [harr, itemsToJson_eq_ok_iff]
  constructor
  · rintro ⟨added, hlist, hmap⟩
    simp only [List.nil_append] at hlist
    rw [hlist]
    exact hmap
  · intro hmap
    exact ⟨values.toList, by simp, hmap⟩

/-- Object members insert their converted values onto a well-formed table without repeated names. -/
private theorem membersToJson_eq_ok_iff :
    -- Converting `members` onto any well-formed `acc` yields `table`
    ∀ {members : List (String × Value)} {acc table : Std.TreeMap.Raw String Lean.Json},
      -- provided `acc` is well-formed,
      acc.WF →
      -- `membersToJson` gives `table`
      (membersToJson members acc = .ok table ↔
        -- exactly when the member names are distinct,
        (members.map Prod.fst).Nodup ∧
          -- every member name is absent from `acc`,
          (∀ pair ∈ members, acc.contains pair.1 = false) ∧
          -- and converting every member produces entries that fold into `table`.
          ∃ entries : List (String × Lean.Json),
            -- Every member converts to its entry
            members.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) = .ok entries ∧
              -- and folding those entries onto `acc` yields `table`.
              table = entries.foldl (fun cur pair => cur.insert pair.1 pair.2) acc)
  | [], acc, table, _ => by
    rw [membersToJson]
    constructor
    · intro h
      refine ⟨List.nodup_nil, by simp, [], rfl, (Except.ok.inj h).symm⟩
    · rintro ⟨-, -, entries, hmap, htab⟩
      cases Except.ok.inj hmap
      rw [htab]
      rfl
  | (name, item) :: rest, acc, table, wf => by
    rw [membersToJson]
    cases hcont : acc.contains name with
    | true =>
      constructor
      · intro h
        cases h
      · rintro ⟨-, hfresh, -⟩
        have hfalse := hfresh (name, item) List.mem_cons_self
        rw [hcont] at hfalse
        cases hfalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hitem : item.toJson with
      | error err =>
        constructor
        · intro h
          cases h
        · rintro ⟨-, -, entries, hmap, -⟩
          simp [List.mapM_cons, hitem, Except.map, bind, Except.bind] at hmap
      | ok val =>
        have wf' : (acc.insert name val).WF := wf.insert
        constructor
        · intro h
          obtain ⟨hnodup, hfresh, entries, hmap, htab⟩ :=
            (membersToJson_eq_ok_iff (members := rest) wf').mp h
          have hnotmem : name ∉ rest.map Prod.fst := by
            intro hmem
            obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hmem
            have hfalse := hfresh pair hp
            rw [Std.TreeMap.Raw.contains_insert_self wf] at hfalse
            cases hfalse
          refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, ?_, (name, val) :: entries, ?_, htab⟩
          · intro pair hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hcont
            · have hfalse := hfresh pair hp
              rw [Std.TreeMap.Raw.contains_insert wf] at hfalse
              exact (Bool.or_eq_false_iff.mp hfalse).2
          · rw [List.mapM_cons, hitem]
            change Except.bind (Except.ok (name, val))
              (fun hd => Except.bind (rest.mapM (fun pair => pair.2.toJson.map (pair.1, ·)))
                (fun tl => pure (hd :: tl))) = .ok ((name, val) :: entries)
            rw [hmap]
            rfl
        · rintro ⟨hnodup, hfresh, entries, hmap, htab⟩
          rw [List.mapM_cons, hitem] at hmap
          cases hrest : rest.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) with
          | error err =>
            rw [hrest] at hmap
            cases hmap
          | ok tail =>
            rw [hrest] at hmap
            have hmap : (name, val) :: tail = entries := Except.ok.inj hmap
            subst hmap
            obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
            apply (membersToJson_eq_ok_iff (members := rest) wf').mpr
            refine ⟨hnodup', ?_, tail, hrest, htab⟩
            intro pair hp
            have hne : name ≠ pair.1 := fun heq =>
              hnotmem (List.mem_map.mpr ⟨pair, hp, heq.symm⟩)
            have hcmp : (compare name pair.1 == .eq) = false := by
              cases hc : compare name pair.1 with
              | eq => exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc) hne
              | lt | gt => rfl
            rw [Std.TreeMap.Raw.contains_insert wf, hcmp, Bool.false_or]
            exact hfresh pair (List.mem_cons_of_mem _ hp)

/-- An object converts to a JSON object exactly when its names are distinct and values convert. -/
theorem Value.toJson_obj_eq_ok_iff {members : List (String × Value)}
    {table : Std.TreeMap.Raw String Lean.Json} :
    -- Converting the object gives `table`
    (Value.obj members).toJson = .ok (.obj table) ↔
      -- exactly when the member names are distinct
      (members.map Prod.fst).Nodup ∧
        -- and converting each member yields entries that fold into `table`.
        ∃ entries : List (String × Lean.Json),
          members.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) = .ok entries ∧
            table = entries.foldl (fun acc pair => acc.insert pair.1 pair.2) ∅ := by
  have hobj : (Value.obj members).toJson = .ok (.obj table) ↔
      membersToJson members ∅ = .ok table := by
    rw [Value.toJson]
    cases h : membersToJson members ∅ <;> simp [bind, Except.bind, pure, Except.pure]
  rw [hobj, membersToJson_eq_ok_iff Std.TreeMap.Raw.WF.emptyc]
  constructor
  · rintro ⟨hnodup, -, entries, hmap, htab⟩
    exact ⟨hnodup, entries, hmap, htab⟩
  · rintro ⟨hnodup, entries, hmap, htab⟩
    exact ⟨hnodup, fun _ _ => Std.TreeMap.Raw.contains_emptyc, entries, hmap, htab⟩

/-- Folding distinct entries into a well-formed table stores each entry under its name. -/
private theorem getElem?_foldl_insert :
    -- Folding distinct fresh entries onto a well-formed table stores each entry under its name.
    ∀ {entries : List (String × Lean.Json)} {acc : Std.TreeMap.Raw String Lean.Json},
      -- The accumulator table is well-formed.
      acc.WF →
      -- The inserted entry names are distinct.
      (entries.map Prod.fst).Nodup →
      -- No inserted name is already present in `acc`.
      (∀ pair ∈ entries, acc.contains pair.1 = false) →
      -- Looking up `name` after folding gives `value` exactly when `acc` or `entries` holds it.
      ∀ name value,
        (entries.foldl (fun cur pair => cur.insert pair.1 pair.2) acc)[name]? = some value ↔
          acc[name]? = some value ∨ (name, value) ∈ entries
  | [], acc, _, _, _, name, value => by simp
  | (k, v) :: rest, acc, wf, hnodup, hfresh, name, value => by
    obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hfresh' : ∀ pair ∈ rest, (acc.insert k v).contains pair.1 = false := by
      intro pair hp
      have hne : k ≠ pair.1 := fun heq =>
        hnotmem (List.mem_map.mpr ⟨pair, hp, heq.symm⟩)
      have hcmp : (compare k pair.1 == .eq) = false := by
        cases hc : compare k pair.1 with
        | eq => exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc) hne
        | lt | gt => rfl
      rw [Std.TreeMap.Raw.contains_insert wf, hcmp, Bool.false_or]
      exact hfresh pair (List.mem_cons_of_mem _ hp)
    rw [List.foldl_cons, getElem?_foldl_insert wf.insert hnodup' hfresh',
      Std.TreeMap.Raw.getElem?_insert wf]
    by_cases hkn : k = name
    · subst hkn
      have hcmp : compare k k = .eq := Std.ReflCmp.compare_self
      have hnone : acc[k]? = none := by
        have hfalse := hfresh (k, v) List.mem_cons_self
        rw [Std.TreeMap.Raw.contains_eq_isSome_getElem? wf] at hfalse
        cases hg : acc[k]? with
        | none => rfl
        | some _ => rw [hg] at hfalse; cases hfalse
      simp only [hcmp, ↓reduceIte, hnone, reduceCtorEq, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and, false_or]
      exact or_congr_left eq_comm
    · have hcmp : compare k name ≠ .eq := fun hc =>
        hkn (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc)
      simp only [hcmp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
        Ne.symm hkn, false_and, false_or]

/-- Converting object members preserves their names. -/
private theorem map_fst_of_mapM_members :
    ∀ {members : List (String × Value)} {entries : List (String × Lean.Json)},
      members.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) = .ok entries →
      entries.map Prod.fst = members.map Prod.fst
  | [], entries, hmap => by
    cases Except.ok.inj hmap
    rfl
  | (k, v) :: rest, entries, hmap => by
    rw [List.mapM_cons] at hmap
    cases hv : v.toJson with
    | error _ =>
      rw [hv] at hmap
      cases hmap
    | ok j =>
      rw [hv] at hmap
      cases hrest : rest.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) with
      | error _ =>
        rw [hrest] at hmap
        cases hmap
      | ok tail =>
        rw [hrest] at hmap
        have hmap : (k, j) :: tail = entries := Except.ok.inj hmap
        subst hmap
        simp [map_fst_of_mapM_members hrest]

/-- Membership in converted object entries matches member conversion. -/
private theorem mem_of_mapM_members :
    ∀ {members : List (String × Value)} {entries : List (String × Lean.Json)},
      members.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) = .ok entries →
      ∀ name value, (name, value) ∈ entries ↔
        ∃ item : Value, (name, item) ∈ members ∧ item.toJson = .ok value
  | [], entries, hmap, name, value => by
    cases Except.ok.inj hmap
    simp
  | (k, v) :: rest, entries, hmap, name, value => by
    rw [List.mapM_cons] at hmap
    cases hv : v.toJson with
    | error _ =>
      rw [hv] at hmap
      cases hmap
    | ok j =>
      rw [hv] at hmap
      cases hrest : rest.mapM (fun pair => pair.2.toJson.map (pair.1, ·)) with
      | error _ =>
        rw [hrest] at hmap
        cases hmap
      | ok tail =>
        rw [hrest] at hmap
        have hmap : (k, j) :: tail = entries := Except.ok.inj hmap
        subst hmap
        constructor
        · intro hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨v, List.mem_cons_self, hv⟩
          · obtain ⟨item, hmi, hvi⟩ := (mem_of_mapM_members hrest name value).mp hmem
            exact ⟨item, List.mem_cons_of_mem _ hmi, hvi⟩
        · rintro ⟨item, hmem, hvi⟩
          rcases List.mem_cons.mp hmem with heq | hmem
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [hv] at hvi
            cases Except.ok.inj hvi
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              ((mem_of_mapM_members hrest name value).mpr ⟨item, hmem, hvi⟩)

/-- A converted object holds a value under a name exactly when that member converted to it. -/
theorem getElem?_of_toJson_obj {members : List (String × Value)}
    {table : Std.TreeMap.Raw String Lean.Json}
    -- The object converts to `table`.
    (converted : (Value.obj members).toJson = .ok (.obj table))
    -- The member name and looked-up JSON value.
    (name : String) (value : Lean.Json) :
    -- Looking up `name` in `table` gives `value`
    table[name]? = some value ↔
      -- exactly when `(name, item)` is a member whose conversion gives `value`.
      ∃ item : Value, (name, item) ∈ members ∧ item.toJson = .ok value := by
  obtain ⟨hnodup, entries, hmap, rfl⟩ := Value.toJson_obj_eq_ok_iff.mp converted
  rw [getElem?_foldl_insert Std.TreeMap.Raw.WF.emptyc
    (map_fst_of_mapM_members hmap ▸ hnodup)
    (fun _ _ => Std.TreeMap.Raw.contains_emptyc)]
  simp only [Std.TreeMap.Raw.getElem?_emptyc, reduceCtorEq, false_or]
  exact mem_of_mapM_members hmap name value

end EthLib.Base.Json
