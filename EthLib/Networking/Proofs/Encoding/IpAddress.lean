module

public import EthLib.Networking.Encoding.IpAddress
public import EthLib.Base.Proofs.Digits
public import EthLib.Base.Proofs.Decimal
import EthLib.Base.Proofs.List

/-!
# Proofs: the text forms of IP addresses

The compressed text of an IPv6 address reads back as that address, so two addresses never share it.

Compression replaces the first longest run of zero groups, by RFC 5952 section 4.2.3.

Text reads as an IPv4 address exactly when it is that address in dotted decimal.

Each number of IPv4 text reads exactly when it is the decimal form of a number up to 255.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Encoding.IpAddress

open EthLib.Networking.Encoding.IpAddress

/-! ## Hexadecimal groups -/

/-- A hexadecimal digit reads back as its value, and is ASCII. -/
private theorem hexValue?_digitChar {d : Nat} (hd : d < 16) :
    Base.hexValue? (Nat.digitChar d) = some (UInt8.ofNat d) ∧ (Nat.digitChar d).toNat < 128 := by
  match d, hd with
  | 0, _ => rw [show Nat.digitChar 0 = '0' by simp]; decide
  | 1, _ => rw [show Nat.digitChar 1 = '1' by simp]; decide
  | 2, _ => rw [show Nat.digitChar 2 = '2' by simp]; decide
  | 3, _ => rw [show Nat.digitChar 3 = '3' by simp]; decide
  | 4, _ => rw [show Nat.digitChar 4 = '4' by simp]; decide
  | 5, _ => rw [show Nat.digitChar 5 = '5' by simp]; decide
  | 6, _ => rw [show Nat.digitChar 6 = '6' by simp]; decide
  | 7, _ => rw [show Nat.digitChar 7 = '7' by simp]; decide
  | 8, _ => rw [show Nat.digitChar 8 = '8' by simp]; decide
  | 9, _ => rw [show Nat.digitChar 9 = '9' by simp]; decide
  | 10, _ => rw [show Nat.digitChar 10 = 'a' by simp]; decide
  | 11, _ => rw [show Nat.digitChar 11 = 'b' by simp]; decide
  | 12, _ => rw [show Nat.digitChar 12 = 'c' by simp]; decide
  | 13, _ => rw [show Nat.digitChar 13 = 'd' by simp]; decide
  | 14, _ => rw [show Nat.digitChar 14 = 'e' by simp]; decide
  | 15, _ => rw [show Nat.digitChar 15 = 'f' by simp]; decide
  | _ + 16, h => omega

/-- Each digit of a number in base 16 is the character of a digit below 16. -/
private theorem exists_digitChar_of_mem_toDigits {n : Nat} {c : Char} (hc : c ∈ Nat.toDigits 16 n) :
    ∃ d < 16, c = Nat.digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)] at hc
    split at hc
    · exact ⟨n, by omega, by simpa using hc⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 16) (by omega) hc
      · exact ⟨n % 16, Nat.mod_lt _ (by decide), hc⟩

/-- The digits of a number in base 16 read back as that number. -/
private theorem foldlM_toDigits (n : Nat) :
    (Nat.toDigits 16 n).foldlM (fun acc c => (acc * 16 + ·.toNat) <$> Base.hexValue? c) 0 =
      some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp [(hexValue?_digitChar ‹_›).1]
      omega
    · rw [List.foldlM_append, ih (n / 16) (by omega)]
      simp [(hexValue?_digitChar (Nat.mod_lt n (by decide : 16 > 0))).1]
      omega

/-- A group in hexadecimal is not empty. -/
theorem hexGroup_ne_nil (g : UInt16) : hexGroup g ≠ [] := Nat.toDigits_ne_nil

/-- Each character of a group in hexadecimal is a hexadecimal digit and ASCII. -/
theorem mem_hexGroup {g : UInt16} {c : Char} (hc : c ∈ hexGroup g) :
    (∃ d, Base.hexValue? c = some d) ∧ c.toNat < 128 := by
  obtain ⟨d, hd, rfl⟩ := exists_digitChar_of_mem_toDigits hc
  exact ⟨⟨UInt8.ofNat d, (hexValue?_digitChar hd).1⟩, (hexValue?_digitChar hd).2⟩

/-- A group in hexadecimal holds no colon. -/
theorem colon_not_mem_hexGroup (g : UInt16) : ':' ∉ hexGroup g := by
  intro h
  obtain ⟨⟨d, hd⟩, -⟩ := mem_hexGroup h
  rw [show Base.hexValue? _ = none by decide] at hd
  cases hd

/-- A group in hexadecimal holds no dot. -/
theorem dot_not_mem_hexGroup (g : UInt16) : '.' ∉ hexGroup g := by
  intro h
  obtain ⟨⟨d, hd⟩, -⟩ := mem_hexGroup h
  rw [show Base.hexValue? _ = none by decide] at hd
  cases hd

/-- A group in hexadecimal reads back as that group. -/
theorem parseHexGroup_hexGroup (g : UInt16) : parseHexGroup (hexGroup g) = some g := by
  have hlen : (hexGroup g).length ≤ 4 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (by simpa using g.toNat_lt)
  have hc : ¬(hexGroup g = [] ∨ 4 < (hexGroup g).length) := by
    simp only [hexGroup_ne_nil g, false_or]
    omega
  simp only [parseHexGroup, hc, ite_false]
  rw [hexGroup, foldlM_toDigits]
  simp

/-! ## Decimal octets -/

/-- The reader of a decimal octet accepts exactly the decimal form of a number up to 255. -/
theorem parseDecOctet_eq_some_iff (cs : List Char) (n : Nat) :
    parseDecOctet cs = some n ↔ n ≤ 255 ∧ Nat.toDigits 10 n = cs := by
  rw [parseDecOctet, Base.parseCanonicalDecimal_eq_some_iff]
  constructor <;> rintro ⟨hn, hcs⟩ <;> exact ⟨by omega, hcs⟩

/-! ## IPv4 text -/

/-- The reader of IPv4 text reads dotted decimal back as its bytes. -/
theorem parseIpv4_ipv4Text (address : Vector UInt8 4) :
    parseIpv4 (ipv4Text address) = some address := by
  have hdigits : ∀ b : UInt8, parseDecOctet (Nat.toDigits 10 b.toNat) = some b.toNat :=
    fun b => (parseDecOctet_eq_some_iff _ _).2 ⟨by have := b.toNat_lt; omega, rfl⟩
  have hdot : ∀ l ∈ address.toList.map (fun byte => Nat.toDigits 10 byte.toNat), '.' ∉ l := by
    intro l hl hmem
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hl
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem
    revert this
    decide
  have hsplit := List.splitOn_intercalate '.' hdot (by simp)
  unfold parseIpv4 ipv4Text
  rw [hsplit]
  obtain ⟨⟨l⟩, hl⟩ := address
  match l, hl with
  | [a, b, c, d], _ =>
    simp [hdigits]

/-- Text reads as an IPv4 address exactly when it is that address in dotted decimal. -/
theorem parseIpv4_eq_some_iff (cs : List Char) (address : Vector UInt8 4) :
    parseIpv4 cs = some address ↔ cs = ipv4Text address := by
  refine ⟨fun h => ?_, fun h => h ▸ parseIpv4_ipv4Text address⟩
  have octet {s : List Char} {n : Nat} (hs : parseDecOctet s = some n) :
      s = Nat.toDigits 10 n.toUInt8.toNat := by
    obtain ⟨hn, rfl⟩ := (parseDecOctet_eq_some_iff _ _).1 hs
    simp [Nat.mod_eq_of_lt (by omega : n < 256)]
  unfold parseIpv4 at h
  split at h
  · rename_i a b c d hsplit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨na, ha, nb, hb, nc, hc, nd, hd, rfl⟩ := h
    rw [← List.intercalate_splitOn (xs := cs) (x := '.'), hsplit, octet ha, octet hb, octet hc,
      octet hd]
    rfl
  · simp at h

/-- Dotted decimal holds only digits and dots. -/
theorem mem_ipv4Text {address : Vector UInt8 4} {c : Char} (hc : c ∈ ipv4Text address) :
    c.isDigit = true ∨ c = '.' := by
  rcases Base.mem_intercalate hc with h | ⟨l, hl, hcl⟩
  · exact .inr (by simpa using h)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hl
    exact .inl (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hcl)

/-! ## Splitting at a double colon -/

/-- A character other than a colon is kept on the left of the split. -/
theorem splitDoubleColon_cons {c : Char} (hc : c ≠ ':') (t : List Char) :
    splitDoubleColon (c :: t) = (fun p => (c :: p.1, p.2)) <$> splitDoubleColon t := by
  cases t with
  | nil => simp [splitDoubleColon]
  | cons d t => simp [splitDoubleColon, hc]

/-- A colon followed by a character other than a colon is kept on the left of the split. -/
theorem splitDoubleColon_colon_cons {c : Char} (hc : c ≠ ':') (t : List Char) :
    splitDoubleColon (':' :: c :: t) =
      (fun p => (':' :: p.1, p.2)) <$> splitDoubleColon (c :: t) := by
  simp [splitDoubleColon, hc]

/-- Text without colons is kept on the left of the split. -/
theorem splitDoubleColon_append {h : List Char} (hh : ':' ∉ h) (s : List Char) :
    splitDoubleColon (h ++ s) = (fun p => (h ++ p.1, p.2)) <$> splitDoubleColon s := by
  induction h with
  | nil => simp
  | cons c h ih =>
    simp only [List.mem_cons, not_or] at hh
    rw [List.cons_append, splitDoubleColon_cons (Ne.symm hh.1), ih hh.2]
    simp [Function.comp_def]

/-- Groups in hexadecimal separated by colons start with the first group and a colon. -/
theorem joinGroups_cons_cons (g g' : UInt16) (gs : List UInt16) :
    joinGroups (g :: g' :: gs) = hexGroup g ++ ':' :: joinGroups (g' :: gs) := by
  simp [joinGroups]

/-- Groups in hexadecimal start with a character other than a colon. -/
theorem joinGroups_cons_append (g : UInt16) (gs : List UInt16) (s : List Char) :
    ∃ c t, joinGroups (g :: gs) ++ s = c :: t ∧ c ≠ ':' := by
  obtain ⟨c, t, ht⟩ := List.exists_cons_of_ne_nil (hexGroup_ne_nil g)
  refine ⟨c, ?_, ?_, ?_⟩
  · exact (joinGroups (g :: gs) ++ s).tail
  · cases gs <;> simp [joinGroups, ht]
  · intro hc
    exact colon_not_mem_hexGroup g (hc ▸ ht ▸ List.mem_cons_self)

/-- Fields separated by colons are kept whole on the left of the split. -/
theorem splitDoubleColon_intercalate_append :
    ∀ fs : List (List Char), (∀ f ∈ fs, f ≠ [] ∧ ':' ∉ f) → fs ≠ [] → ∀ s,
      splitDoubleColon ([':'].intercalate fs ++ s) =
        (fun p => ([':'].intercalate fs ++ p.1, p.2)) <$> splitDoubleColon s
  | [], _, h, _ => absurd rfl h
  | [f], hf, _, s => by
    simpa using splitDoubleColon_append (hf f (by simp)).2 s
  | f :: f' :: fs, hf, _, s => by
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (hf f' (by simp)).1
    have hc : c ≠ ':' := fun hc => (hf f' (by simp)).2 (hc ▸ hct ▸ List.mem_cons_self)
    have hrest := splitDoubleColon_intercalate_append (f' :: fs)
      (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (by simp) s
    obtain ⟨u, hu⟩ : ∃ u, [':'].intercalate (f' :: fs) ++ s = c :: u := by
      cases fs <;> simp [List.intercalate_cons_cons, hct]
    have hjoin : [':'].intercalate (f :: f' :: fs) ++ s =
        f ++ ':' :: ([':'].intercalate (f' :: fs) ++ s) := by
      simp [List.intercalate_cons_cons]
    rw [hjoin, splitDoubleColon_append (hf f (by simp)).2, hu, splitDoubleColon_colon_cons hc,
      ← hu, hrest]
    simp [Function.comp_def, List.intercalate_cons_cons]

/-- Fields separated by colons hold no double colon. -/
theorem splitDoubleColon_intercalate {fs : List (List Char)}
    (hf : ∀ f ∈ fs, f ≠ [] ∧ ':' ∉ f) :
    splitDoubleColon ([':'].intercalate fs) = none := by
  rcases fs with _ | ⟨f, fs⟩
  · simp [splitDoubleColon]
  · simpa [splitDoubleColon] using splitDoubleColon_intercalate_append _ hf (by simp) []

/-- The split of fields, a double colon and more text is at that double colon. -/
theorem splitDoubleColon_intercalate_colon {fs : List (List Char)}
    (hf : ∀ f ∈ fs, f ≠ [] ∧ ':' ∉ f) (r : List Char) :
    splitDoubleColon ([':'].intercalate fs ++ ':' :: ':' :: r) =
      some ([':'].intercalate fs, r) := by
  rcases fs with _ | ⟨f, fs⟩
  · simp [splitDoubleColon]
  · rw [splitDoubleColon_intercalate_append _ hf (by simp)]
    simp [splitDoubleColon]

/-- Groups in hexadecimal are fields that are not empty and hold no colon. -/
private theorem hexGroups_wellFormed (gs : List UInt16) :
    ∀ f ∈ gs.map hexGroup, f ≠ [] ∧ ':' ∉ f := by
  simp [hexGroup_ne_nil, colon_not_mem_hexGroup]

/-- Groups in hexadecimal are kept whole on the left of the split. -/
theorem splitDoubleColon_joinGroups_append (gs : List UInt16) (nonempty : gs ≠ [])
    (s : List Char) : splitDoubleColon (joinGroups gs ++ s) =
      (fun p => (joinGroups gs ++ p.1, p.2)) <$> splitDoubleColon s :=
  splitDoubleColon_intercalate_append _ (hexGroups_wellFormed gs) (by simpa using nonempty) s

/-- The split of compressed text is at its double colon. -/
theorem splitDoubleColon_joinGroups_colon (gs : List UInt16) (r : List Char) :
    splitDoubleColon (joinGroups gs ++ ':' :: ':' :: r) = some (joinGroups gs, r) :=
  splitDoubleColon_intercalate_colon (hexGroups_wellFormed gs) r

/-- Groups in hexadecimal hold no double colon. -/
theorem splitDoubleColon_joinGroups (gs : List UInt16) :
    splitDoubleColon (joinGroups gs) = none :=
  splitDoubleColon_intercalate (hexGroups_wellFormed gs)

/-! ## Reading groups back -/

/-- A group in hexadecimal reads back as a field. -/
theorem parseField_hexGroup (last : Bool) (g : UInt16) :
    parseField last (hexGroup g) = some [g] := by
  have hc : ¬(last = true ∧ '.' ∈ hexGroup g) := fun h => dot_not_mem_hexGroup g h.2
  simp only [parseField, hc, ite_false, parseHexGroup_hexGroup]
  rfl

/-- Groups in hexadecimal read back as fields. -/
theorem parseFields_map_hexGroup (ipv4Tail : Bool) :
    ∀ gs : List UInt16, parseFields ipv4Tail (gs.map hexGroup) = some gs :=
  fun
  | [] => rfl
  | [g] => parseField_hexGroup ipv4Tail g
  | g :: g' :: gs => by
    have := parseFields_map_hexGroup ipv4Tail (g' :: gs)
    simp only [List.map_cons] at this ⊢
    rw [parseFields, parseHexGroup_hexGroup, this]
    · rfl
    · simp

/-- Text of fields separated by colons reads field by field. -/
theorem parseGroups_intercalate (ipv4Tail : Bool) {fs : List (List Char)}
    (hf : ∀ f ∈ fs, f ≠ [] ∧ ':' ∉ f) :
    parseGroups ipv4Tail ([':'].intercalate fs) = parseFields ipv4Tail fs := by
  rcases fs with _ | ⟨f, rest⟩
  · rfl
  have hsplit : ([':'].intercalate (f :: rest)).splitOn ':' = f :: rest :=
    List.splitOn_intercalate ':' (fun l hl => (hf l hl).2) (by simp)
  have hne : [':'].intercalate (f :: rest) ≠ [] := by
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (hf f (by simp)).1
    cases rest <;> simp [List.intercalate_cons_cons, hct]
  simp only [parseGroups, hne, ite_false, hsplit]

/-- Groups in hexadecimal separated by colons read back as those groups. -/
theorem parseGroups_joinGroups (ipv4Tail : Bool) (gs : List UInt16) :
    parseGroups ipv4Tail (joinGroups gs) = some gs := by
  rw [joinGroups, parseGroups_intercalate ipv4Tail (hexGroups_wellFormed gs),
    parseFields_map_hexGroup]

/-! ## The first longest run of zero groups -/

/-- A property that holds at the start of a left fold and that each step keeps holds at its end. -/
private theorem foldl_induction {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ b a, P b → P (f b a)) : ∀ (xs : List α) (b : β), P b → P (xs.foldl f b) :=
  fun
  | [], _, hb => hb
  | a :: xs, b, hb => foldl_induction P f hf xs (f b a) (hf b a hb)

/-- The run that compression replaces holds at least two groups, all of them zero. -/
theorem zeroRun_spec {gs : List UInt16} {s l : Nat} (h : zeroRun gs = some (s, l)) :
    2 ≤ l ∧ l = ((gs.drop s).takeWhile (· = 0)).length := by
  unfold zeroRun at h
  refine foldl_induction (fun best => ∀ s l, best = some (s, l) →
    2 ≤ l ∧ l = ((gs.drop s).takeWhile (· = 0)).length) _ ?_ _ none (by simp) s l h
  intro best start hb s l h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨‹_ ∧ _›.1, rfl⟩
  · exact hb s l h

/-- After the starts below `k`, the search holds the first longest run of two or more zeros. -/
private theorem zeroRun_foldl (gs : List UInt16) (k : Nat) :
    -- When the search over the starts below `k` finds a run `(s, l)`, that run is as below.
    (∀ s l, (List.range k).foldl (fun best start =>
        let length := ((gs.drop start).takeWhile (· = 0)).length
        if 2 ≤ length ∧ best.all (·.2 < length) then some (start, length) else best)
          none = some (s, l) →
      -- The run starts below `k`.
      s < k ∧
      -- The run has two or more zero groups.
      2 ≤ l ∧
      -- Every start `t` below `k` has a run of at most `l` zero groups.
      ∀ t < k, ((gs.drop t).takeWhile (· = 0)).length ≤ l ∧
        -- A start `t` whose run has the same length is at or after `s`.
        (((gs.drop t).takeWhile (· = 0)).length = l → s ≤ t)) ∧
    -- Without a found run, no start below `k` has two or more zeros.
    ((List.range k).foldl (fun best start =>
        let length := ((gs.drop start).takeWhile (· = 0)).length
        if 2 ≤ length ∧ best.all (·.2 < length) then some (start, length) else best)
          none = none →
      ∀ t < k, ((gs.drop t).takeWhile (· = 0)).length < 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihs, ihn⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hb : (List.range k).foldl _ none = best at ihs ihn
    dsimp only
    split
    · rename_i hc
      refine ⟨fun s l h => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, hc.1, fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · cases best with
        | none => have := ihn rfl t ht; omega
        | some p =>
          obtain ⟨s', l'⟩ := p
          obtain ⟨-, -, hmax⟩ := ihs s' l' rfl
          have hlt : l' < ((gs.drop k).takeWhile (· = 0)).length := by simpa using hc.2
          have := (hmax t ht).1
          omega
      · exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
    · rename_i hc
      refine ⟨fun s l h => ?_, fun h => ?_⟩
      · subst h
        obtain ⟨hs, hl, hmax⟩ := ihs s l rfl
        have hk : ((gs.drop k).takeWhile (· = 0)).length ≤ l :=
          Nat.le_of_not_lt fun hgt => hc ⟨by omega, by simpa using hgt⟩
        refine ⟨by omega, hl, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact hmax t ht
        · exact ⟨hk, fun _ => by omega⟩
      · subst h
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact ihn rfl t ht
        · exact Nat.lt_of_not_le fun h2 => hc ⟨h2, rfl⟩

/-- The run compression replaces is a longest run of zero groups, and the first of the longest. -/
theorem zeroRun_longest {gs : List UInt16} {s l : Nat} (h : zeroRun gs = some (s, l)) (t : Nat) :
    -- No run of zero groups is longer.
    ((gs.drop t).takeWhile (· = 0)).length ≤ l ∧
    -- A run of the same length starts at `s` or later.
    (((gs.drop t).takeWhile (· = 0)).length = l → s ≤ t) := by
  obtain ⟨hs, hl, hmax⟩ := (zeroRun_foldl gs gs.length).1 s l h
  by_cases ht : t < gs.length
  · exact hmax t ht
  · rw [List.drop_of_length_le (by omega)]
    simp only [List.takeWhile_nil, List.length_nil]
    exact ⟨by omega, fun h0 => by omega⟩

/-- Without a run to replace, no two consecutive groups are both zero. -/
theorem zeroRun_eq_none {gs : List UInt16} (h : zeroRun gs = none) (t : Nat) :
    ((gs.drop t).takeWhile (· = 0)).length < 2 := by
  by_cases ht : t < gs.length
  · exact (zeroRun_foldl gs gs.length).2 h t ht
  · rw [List.drop_of_length_le (by omega)]
    simp

/-- The groups around a run of zero groups, with the run put back, are all the groups. -/
theorem take_append_replicate_append_drop {gs : List UInt16} {s l : Nat}
    (hl : l = ((gs.drop s).takeWhile (· = 0)).length) :
    gs.take s ++ List.replicate l 0 ++ gs.drop (s + l) = gs := by
  have hrep : List.replicate l 0 = (gs.drop s).takeWhile (· = 0) := by
    refine (List.eq_replicate_iff.2 ⟨hl.symm, fun b hb => ?_⟩).symm
    simpa using List.all_eq_true.1 List.all_takeWhile b hb
  have hdrop : gs.drop (s + l) = (gs.drop s).dropWhile (· = 0) := by
    rw [← List.drop_drop, hl]
    generalize gs.drop s = D
    have hD := List.takeWhile_append_dropWhile (p := fun x : UInt16 => decide (x = 0)) (l := D)
    calc List.drop (D.takeWhile (· = 0)).length D
        = List.drop (D.takeWhile (· = 0)).length (D.takeWhile (· = 0) ++ D.dropWhile (· = 0)) := by
          rw [hD]
      _ = D.dropWhile (· = 0) := List.drop_left
  rw [List.append_assoc, hrep, hdrop, List.takeWhile_append_dropWhile, List.take_append_drop]

/-- Groups that list an address read as that address. -/
private theorem groups_eq {address : Vector UInt16 8} {gs : List UInt16} (h : gs = address.toList) :
    (if h : gs.length = 8 then some (⟨gs.toArray, by simpa using h⟩ : Vector UInt16 8) else none) =
      some address := by
  subst h
  simp only [Vector.length_toList, ↓reduceDIte, Option.some.injEq]
  exact Vector.ext fun i hi => by simp

/-- The groups of an IPv6 address in hexadecimal, compressed, read back as that address. -/
theorem parseIpv6_compressGroups (address : Vector UInt16 8) :
    parseIpv6 (String.ofList (compressGroups address.toList)) = some address := by
  unfold compressGroups parseIpv6
  simp only [String.toList_ofList]
  cases hz : zeroRun address.toList with
  | none =>
    simp only [splitDoubleColon_joinGroups, parseGroups_joinGroups, Option.bind_eq_bind,
      Option.bind_some]
    exact groups_eq rfl
  | some run =>
    obtain ⟨s, l⟩ := run
    obtain ⟨hl2, hl⟩ := zeroRun_spec hz
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      splitDoubleColon_joinGroups_colon, parseGroups_joinGroups]
    have hle : l ≤ 8 - s := by
      rw [hl]
      exact Nat.le_trans (List.takeWhile_sublist _).length_le (by simp)
    have hrun := take_append_replicate_append_drop hl
    have hlen : 8 - (s + (8 - (s + l))) = l := by omega
    simp [show s ≤ 8 by omega, show s + (8 - (s + l)) ≤ 7 by omega, hlen]
    refine ⟨by omega, ?_⟩
    rw [← List.append_assoc, hrun, Vector.toArray_toList]

/-- The two groups of an IPv4 address in dotted decimal read back as those groups. -/
theorem parseIpv4Groups_ipv4OfGroups (high low : UInt16) :
    parseIpv4Groups (ipv4Text (ipv4OfGroups high low)) = some [high, low] := by
  have hh := high.toNat_lt
  have hl := low.toNat_lt
  have hgroup : ∀ g : UInt16, g.toNat < 2 ^ 16 →
      ((g.toNat / 256).toUInt8.toNat * 256 + (g.toNat % 256).toUInt8.toNat).toUInt16 = g := by
    intro g hg
    apply UInt16.toNat_inj.mp
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.toUInt16_eq, UInt16.toNat_ofNat']
    omega
  unfold parseIpv4Groups
  rw [parseIpv4_ipv4Text]
  show some [((high.toNat / 256).toUInt8.toNat * 256 + (high.toNat % 256).toUInt8.toNat).toUInt16,
    ((low.toNat / 256).toUInt8.toNat * 256 + (low.toNat % 256).toUInt8.toNat).toUInt16] =
    some [high, low]
  rw [hgroup high hh, hgroup low hl]

/-- An IPv4-mapped address in the mixed notation reads back as that address. -/
theorem parseIpv6_mapped {address : Vector UInt16 8} (h : isIpv4Mapped address = true) :
    parseIpv6 (String.ofList
      ([':', ':'] ++ hexGroup 0xffff ++ ':' :: ipv4Text (ipv4OfGroups address[6] address[7]))) =
      some address := by
  obtain ⟨⟨l⟩, hl⟩ := address
  match l, hl with
  | [g0, g1, g2, g3, g4, g5, g6, g7], _ =>
    simp only [isIpv4Mapped, Vector.toList_mk, List.take_succ_cons, List.take_zero, beq_iff_eq,
      List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    show parseIpv6 (String.ofList
      ([':', ':'] ++ hexGroup 0xffff ++ ':' :: ipv4Text (ipv4OfGroups g6 g7))) = some _
    have hcolon : ':' ∉ ipv4Text (ipv4OfGroups g6 g7) := fun hm => by
      rcases mem_ipv4Text hm with hd | hd
      · revert hd
        decide
      · cases hd
    have hdot : '.' ∈ ipv4Text (ipv4OfGroups g6 g7) := by
      simp [ipv4Text, ipv4OfGroups, List.intercalate_cons_cons]
    have hsplit : (hexGroup 0xffff ++ ':' :: ipv4Text (ipv4OfGroups g6 g7)).splitOn ':' =
        [hexGroup 0xffff, ipv4Text (ipv4OfGroups g6 g7)] :=
      have := List.splitOn_intercalate (ls := [hexGroup 0xffff, ipv4Text (ipv4OfGroups g6 g7)])
        ':' (by simp [hcolon, colon_not_mem_hexGroup]) (by simp)
      by simpa [List.intercalate_cons_cons] using this
    have hne : hexGroup 0xffff ++ ':' :: ipv4Text (ipv4OfGroups g6 g7) ≠ [] := by simp
    have htail : parseField true (ipv4Text (ipv4OfGroups g6 g7)) = some [g6, g7] := by
      simp [parseField, hdot, parseIpv4Groups_ipv4OfGroups]
    simp only [String.toList_ofList, List.append_assoc, List.cons_append, List.nil_append,
      parseIpv6, splitDoubleColon]
    simp [parseGroups, hne, hsplit, parseFields, parseHexGroup_hexGroup, htail]

/-- The compressed text of an IPv6 address reads back as that address, in either notation. -/
theorem parseIpv6_compressIpv6 (dottedTail : Bool) (address : Vector UInt16 8) :
    parseIpv6 (compressIpv6 dottedTail address) = some address := by
  unfold compressIpv6
  split
  · rename_i h
    exact parseIpv6_mapped (Bool.and_eq_true_iff.mp h).2
  · exact parseIpv6_compressGroups address

/-- Two IPv6 addresses with the same compressed text are equal, in either notation. -/
theorem compressIpv6_injective (dottedTail : Bool) :
    Function.Injective (compressIpv6 dottedTail) := by
  intro a b h
  have hb := parseIpv6_compressIpv6 dottedTail b
  rw [← h, parseIpv6_compressIpv6] at hb
  injection hb

/-! ## IPv6 bytes -/

/-- The bytes of the pieces of an IPv6 address are its bytes. -/
theorem bytesOfGroups_groupsOfBytes (bytes : Vector UInt8 16) :
    bytesOfGroups (groupsOfBytes bytes) = bytes := by
  refine Vector.ext fun j hj => ?_
  simp only [bytesOfGroups, groupsOfBytes, Vector.getElem_ofFn]
  have hhi := bytes[2 * (j / 2)].toNat_lt
  have hlo := bytes[2 * (j / 2) + 1].toNat_lt
  have hpiece : (bytes[2 * (j / 2)].toNat * 256 + bytes[2 * (j / 2) + 1].toNat).toUInt16.toNat =
      bytes[2 * (j / 2)].toNat * 256 + bytes[2 * (j / 2) + 1].toNat := by
    simp only [Nat.toUInt16_eq, UInt16.toNat_ofNat']
    omega
  rw [hpiece]
  split
  · have hj2 : 2 * (j / 2) = j := by omega
    rw [show (bytes[2 * (j / 2)].toNat * 256 + bytes[2 * (j / 2) + 1].toNat) / 256 =
      bytes[2 * (j / 2)].toNat by omega]
    simp only [hj2, Nat.toUInt8_eq, UInt8.ofNat_toNat]
  · have hj2 : 2 * (j / 2) + 1 = j := by omega
    rw [show (bytes[2 * (j / 2)].toNat * 256 + bytes[2 * (j / 2) + 1].toNat) % 256 =
      bytes[2 * (j / 2) + 1].toNat by omega]
    simp only [hj2, Nat.toUInt8_eq, UInt8.ofNat_toNat]

/-- The compressed text of an IPv6 address given as bytes reads back as those bytes. -/
theorem parseIpv6Bytes_ipv6Text (dottedTail : Bool) (bytes : Vector UInt8 16) :
    parseIpv6Bytes (ipv6Text dottedTail bytes) = some bytes := by
  simp [parseIpv6Bytes, ipv6Text, parseIpv6_compressIpv6, bytesOfGroups_groupsOfBytes]

/-- Each character of groups in hexadecimal separated by colons is in a group or a colon. -/
theorem mem_joinGroups {gs : List UInt16} {c : Char} (hc : c ∈ joinGroups gs) :
    (∃ g, c ∈ hexGroup g) ∨ c = ':' := by
  match gs, hc with
  | [], hc => simp [joinGroups] at hc
  | [g], hc => exact .inl ⟨g, by simpa [joinGroups] using hc⟩
  | g :: g' :: gs, hc =>
    rw [joinGroups_cons_cons] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact .inl ⟨g, hc⟩
    · exact .inr rfl
    · exact mem_joinGroups hc

/-! ## The characters of IPv6 text -/

/-- Each character of compressed groups is in a group or a colon. -/
theorem mem_compressGroups {groups : List UInt16} {c : Char} (hc : c ∈ compressGroups groups) :
    (∃ g, c ∈ hexGroup g) ∨ c = ':' := by
  simp only [compressGroups] at hc
  split at hc
  · exact mem_joinGroups hc
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | rfl | rfl) | hc
    · exact mem_joinGroups hc
    · exact .inr rfl
    · exact .inr rfl
    · exact mem_joinGroups hc

/-- Each character of compressed IPv6 text is in a group, or is a colon, a digit or a dot. -/
theorem mem_compressIpv6 {dottedTail : Bool} {address : Vector UInt16 8} {c : Char}
    (hc : c ∈ (compressIpv6 dottedTail address).toList) :
    (∃ g, c ∈ hexGroup g) ∨ c = ':' ∨ c.isDigit = true ∨ c = '.' := by
  simp only [compressIpv6, String.toList_ofList] at hc
  split at hc
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl) | hc) | rfl | hc
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inl ⟨_, hc⟩
    · exact .inr (.inl rfl)
    · rcases mem_ipv4Text hc with hd | rfl
      · exact .inr (.inr (.inl hd))
      · exact .inr (.inr (.inr rfl))
  · rcases mem_compressGroups hc with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-! ## The length of IPv6 text -/

/-- A group in hexadecimal has at most 4 digits. -/
theorem length_hexGroup_le (g : UInt16) : (hexGroup g).length ≤ 4 := by
  unfold hexGroup
  rw [Nat.length_toDigits_le_iff (by decide) (by decide)]
  have := g.toNat_lt
  omega

/-- Groups in hexadecimal separated by colons take at most 5 characters a group, less one. -/
theorem length_joinGroups_le : ∀ gs : List UInt16, (joinGroups gs).length ≤ 5 * gs.length - 1
  | [] => by simp [joinGroups]
  | [g] => by
    have := length_hexGroup_le g
    simp [joinGroups]
    omega
  | g :: g' :: gs => by
    have one := length_hexGroup_le g
    have rest := length_joinGroups_le (g' :: gs)
    rw [joinGroups_cons_cons]
    simp only [List.length_append, List.length_cons] at rest ⊢
    omega

/-- Compressed groups take at most 5 characters a group, less one. -/
theorem length_compressGroups_le (gs : List UInt16) :
    (compressGroups gs).length ≤ 5 * gs.length - 1 := by
  unfold compressGroups
  split
  · exact length_joinGroups_le gs
  · rename_i start length run
    -- The run has at least two groups, all after its start.
    obtain ⟨two, counted⟩ := zeroRun_spec run
    have within : length ≤ (gs.drop start).length :=
      counted ▸ (List.takeWhile_sublist _).length_le
    have front := length_joinGroups_le (gs.take start)
    have back := length_joinGroups_le (gs.drop (start + length))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop] at within front back ⊢
    omega

/-- Compressed IPv6 text in hexadecimal has at most 39 characters: 8 groups of 4, 7 colons. -/
theorem length_compressIpv6_le (address : Vector UInt16 8) :
    (compressIpv6 false address).toList.length ≤ 39 := by
  have := length_compressGroups_le address.toList
  simpa [compressIpv6] using this

/-- The length of the joined text of groups. -/
private def joinedLength : List UInt16 → Nat
  | [] => 0
  | [g] => (hexGroup g).length
  | g :: g' :: gs => (hexGroup g).length + 1 + joinedLength (g' :: gs)

private theorem length_joinGroups_eq_joinedLength :
    ∀ gs, (joinGroups gs).length = joinedLength gs
  | [] => rfl
  | [g] => by simp [joinGroups, joinedLength, List.intercalate]
  | g :: g' :: gs => by
    rw [joinGroups_cons_cons, joinedLength, ← length_joinGroups_eq_joinedLength (g' :: gs)]
    simp
    omega

private theorem length_hexGroup_le_of_lt {g : UInt16} {k : Nat} (pos : 0 < k)
    (lt : g.toNat < 16 ^ k) : (hexGroup g).length ≤ k :=
  (Nat.length_toDigits_le_iff (by decide) pos).2 lt

private theorem length_hexGroup_le_four (g : UInt16) : (hexGroup g).length ≤ 4 :=
  length_hexGroup_le_of_lt (by decide) (by simpa using g.toNat_lt)

private theorem hexValue_lt_sixteen {c : Char} {d : UInt8} (ok : Base.hexValue? c = some d) :
    d.toNat < 16 := by
  unfold Base.hexValue? at ok
  simp only [Char.le_def, UInt32.le_iff_toNat_le] at ok
  split at ok
  · rename_i hc
    cases ok
    have h1 : '9'.val.toNat = 57 := rfl
    have h2 : '0'.toNat = 48 := rfl
    have h3 : c.toNat = c.val.toNat := rfl
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  · split at ok
    · rename_i hc
      cases ok
      have h1 : 'f'.val.toNat = 102 := rfl
      have h2 : 'a'.toNat = 97 := rfl
      have h3 : c.toNat = c.val.toNat := rfl
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    · split at ok
      · rename_i hc
        cases ok
        have h1 : 'F'.val.toNat = 70 := rfl
        have h2 : 'A'.toNat = 65 := rfl
        have h3 : c.toNat = c.val.toNat := rfl
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']
        omega
      · cases ok

private theorem hexFold_lt : ∀ (cs : List Char) (acc v : Nat),
    cs.foldlM (fun acc c => (acc * 16 + ·.toNat) <$> Base.hexValue? c) acc = some v →
      v < (acc + 1) * 16 ^ cs.length
  | [], acc, v, ok => by simp at ok; subst ok; simp
  | c :: cs, acc, v, ok => by
    rw [List.foldlM_cons] at ok
    cases hd : Base.hexValue? c with
    | none => simp [hd] at ok
    | some d =>
      simp only [hd, Option.map_eq_map, Option.map_some, Option.bind_eq_bind,
        Option.bind_some] at ok
      have ih := hexFold_lt cs _ v ok
      have hlt := hexValue_lt_sixteen hd
      refine Nat.lt_of_lt_of_le ih ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (16 ^ cs.length) 16, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

private theorem length_hexGroup_le_of_parseHexGroup {cs : List Char} {g : UInt16}
    (ok : parseHexGroup cs = some g) : (hexGroup g).length ≤ cs.length := by
  unfold parseHexGroup at ok
  split at ok
  · cases ok
  · rename_i hc
    simp only [not_or] at hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 ok
    have bound := hexFold_lt cs 0 v hv
    refine length_hexGroup_le_of_lt (List.length_pos_iff.2 hc.1)
      (Nat.lt_of_le_of_lt ?_ (by simpa using bound))
    simp only [Nat.toUInt16, UInt16.toNat_ofNat']
    exact Nat.mod_le _ _

private theorem parseDecOctet_length {cs : List Char} {n : Nat}
    (ok : parseDecOctet cs = some n) :
    n < 256 ∧ 1 ≤ cs.length ∧ (cs.length ≤ 1 → n < 10) := by
  unfold parseDecOctet Base.parseCanonicalDecimal at ok
  dsimp only at ok
  split at ok
  · rename_i hc
    cases ok
    obtain ⟨lt, text⟩ := hc
    refine ⟨lt, ?_, fun short => ?_⟩
    · rw [← text]
      exact List.length_pos_iff.2 Nat.toDigits_ne_nil
    · rw [← text] at short
      simpa using (Nat.length_toDigits_le_iff (by decide) (by decide)).1 short
  · cases ok

private theorem intercalate_length_sum (c : Char) : ∀ {ls : List (List Char)}, ls ≠ [] →
    (ls.map (·.length + 1)).sum = ([c].intercalate ls).length + 1
  | [], ne => absurd rfl ne
  | [x], _ => by simp [List.intercalate]
  | x :: y :: ls, _ => by
    have ih := intercalate_length_sum c (ls := y :: ls) (by simp)
    simp only [List.intercalate, List.intersperse, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem splitOn_length_sum (c : Char) (cs : List Char) :
    ((cs.splitOn c).map (·.length + 1)).sum = cs.length + 1 := by
  simpa [List.intercalate_splitOn] using
    intercalate_length_sum c (List.splitOn_ne_nil (a := c) (xs := cs))

private theorem length_hexGroup_pair_le {a b la lb : Nat} (ha : a < 256) (hb : b < 256)
    (la1 : 1 ≤ la) (lb1 : 1 ≤ lb) (singleA : la ≤ 1 → a < 10) :
    (hexGroup (a.toUInt8.toNat * 256 + b.toUInt8.toNat).toUInt16).length ≤ la + 1 + lb := by
  have ea : a.toUInt8.toNat = a := by simp [Nat.toUInt8, Nat.mod_eq_of_lt ha]
  have eb : b.toUInt8.toNat = b := by simp [Nat.toUInt8, Nat.mod_eq_of_lt hb]
  rw [ea, eb]
  by_cases h : la ≤ 1
  · refine Nat.le_trans (length_hexGroup_le_of_lt (k := 3) (by decide) ?_) (by omega)
    have := singleA h
    simp only [Nat.toUInt16, UInt16.toNat_ofNat']
    omega
  · exact Nat.le_trans (length_hexGroup_le_four _) (by omega)

private theorem parseIpv4Groups_joinedLength_le {cs : List Char} {gs : List UInt16}
    (ok : parseIpv4Groups cs = some gs) : gs ≠ [] ∧ joinedLength gs ≤ cs.length := by
  unfold parseIpv4Groups at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨v, hv, ok⟩ := ok
  cases ok
  refine ⟨by simp, ?_⟩
  unfold parseIpv4 at hv
  have len := splitOn_length_sum '.' cs
  rcases hs : cs.splitOn '.' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    simp only [hs, reduceCtorEq] at hv
  · rw [hs] at len
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨a', ha, b', hb, c', hc, d', hd, hv⟩ := hv
    cases hv
    obtain ⟨a1, a2, a3⟩ := parseDecOctet_length ha
    obtain ⟨b1, b2, -⟩ := parseDecOctet_length hb
    obtain ⟨c1, c2, c3⟩ := parseDecOctet_length hc
    obtain ⟨d1, d2, -⟩ := parseDecOctet_length hd
    have p := length_hexGroup_pair_le a1 b1 a2 b2 a3
    have q := length_hexGroup_pair_le c1 d1 c2 d2 c3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at len
    simp only [joinedLength]
    change (hexGroup (a'.toUInt8.toNat * 256 + b'.toUInt8.toNat).toUInt16).length + 1 +
      (hexGroup (c'.toUInt8.toNat * 256 + d'.toUInt8.toNat).toUInt16).length ≤ _
    omega

private theorem parseFields_joinedLength_le {tail : Bool} :
    ∀ {fs : List (List Char)} {gs : List UInt16},
      parseFields tail fs = some gs → fs ≠ [] →
        gs ≠ [] ∧ joinedLength gs + 1 ≤ (fs.map (·.length + 1)).sum
  | [], _, _, ne => absurd rfl ne
  | [f], gs, ok, _ => by
    simp only [parseFields, parseField] at ok
    split at ok
    · simpa using parseIpv4Groups_joinedLength_le ok
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 ok
      simpa [joinedLength] using length_hexGroup_le_of_parseHexGroup hg
  | f :: f' :: fs, gs, ok, _ => by
    simp only [parseFields, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨g, hg, gs', hgs, ok⟩ := ok
    cases ok
    obtain ⟨ne, le⟩ := parseFields_joinedLength_le hgs (by simp)
    have first := length_hexGroup_le_of_parseHexGroup hg
    refine ⟨by simp, ?_⟩
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil ne
    simp only [joinedLength, List.map_cons, List.sum_cons] at le ⊢
    omega

/-- A text that reads as groups is at least as long as their joined text. -/
private theorem parseGroups_joinedLength_le {tail : Bool} {cs : List Char} {gs : List UInt16}
    (ok : parseGroups tail cs = some gs) : joinedLength gs ≤ cs.length := by
  unfold parseGroups at ok
  split at ok
  · cases ok
    simp [joinedLength]
  · have le := (parseFields_joinedLength_le ok (List.splitOn_ne_nil _ _)).2
    rw [splitOn_length_sum] at le
    omega

private theorem splitDoubleColon_length : ∀ {cs left right : List Char},
    splitDoubleColon cs = some (left, right) → cs.length = left.length + 2 + right.length := by
  intro cs
  induction cs with
  | nil => intro _ _ ok; simp [splitDoubleColon] at ok
  | cons c cs ih =>
    intro left right ok
    by_cases both : c = ':' ∧ ∃ rest, cs = ':' :: rest
    · obtain ⟨rfl, rest, rfl⟩ := both
      change some ([], rest) = some (left, right) at ok
      cases ok
      simp
      omega
    · have step : splitDoubleColon (c :: cs) =
          (fun (left, right) => (c :: left, right)) <$> splitDoubleColon cs :=
        splitDoubleColon.eq_2 c cs fun rest hc hs => both ⟨hc, rest, hs⟩
      rw [step] at ok
      obtain ⟨⟨l, r⟩, hs, ok⟩ := Option.map_eq_some_iff.1 ok
      cases ok
      have tail := ih hs
      simp
      omega

/-- Every accepted text is as long as all groups joined, or as a cut around some zero groups. -/
private theorem parseIpv6_cut_length {text : String} {address : Vector UInt16 8}
    (ok : parseIpv6 text = some address) :
    joinedLength address.toList ≤ text.toList.length ∨
      ∃ left right m, 0 < m ∧ address.toList = left ++ List.replicate m 0 ++ right ∧
        joinedLength left + 2 + joinedLength right ≤ text.toList.length := by
  unfold parseIpv6 at ok
  cases hs : splitDoubleColon text.toList with
  | some p =>
    obtain ⟨l, r⟩ := p
    simp only [hs, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨left, hl, right, hr, ok⟩ := ok
    split at ok
    · simp only [Option.bind_some] at ok
      split at ok
      · cases ok
        refine .inr ⟨left, right, 8 - (left.length + right.length), by omega, by simp, ?_⟩
        have leftLe := parseGroups_joinedLength_le hl
        have rightLe := parseGroups_joinedLength_le hr
        have splitLen := splitDoubleColon_length hs
        omega
      · cases ok
    · simp at ok
  | none =>
    simp only [hs, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨gs, hgs, ok⟩ := ok
    split at ok
    · cases ok
      exact .inl (by simpa using parseGroups_joinedLength_le hgs)
    · cases ok

/-- The hexadecimal digits that the text of groups holds. -/
private def groupDigits (gs : List UInt16) : Nat := (gs.map fun g => (hexGroup g).length).sum

private theorem joinedLength_eq : ∀ gs, joinedLength gs = groupDigits gs + (gs.length - 1)
  | [] => rfl
  | [g] => by simp [joinedLength, groupDigits]
  | g :: g' :: gs => by
    have tail := joinedLength_eq (g' :: gs)
    simp only [joinedLength, tail, groupDigits, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem groupDigits_cut (left right : List UInt16) (m : Nat) :
    groupDigits (left ++ List.replicate m 0 ++ right) =
      groupDigits left + m + groupDigits right := by
  have one : (hexGroup 0).length = 1 := by
    have hi := length_hexGroup_le_of_lt (g := 0) (k := 1) (by decide) (by decide)
    have lo : 0 < (hexGroup 0).length := List.length_pos_iff.2 Nat.toDigits_ne_nil
    omega
  simp [groupDigits, one, Nat.add_assoc]

private theorem zeroRun_at_cut_ge {left right : List UInt16} {m : Nat} :
    m ≤ (((left ++ List.replicate m 0 ++ right).drop left.length).takeWhile (· = 0)).length := by
  rw [List.append_assoc, List.drop_left, List.takeWhile_append_of_pos (by simp)]
  simp

/-- The standard text writes all groups, or cuts around the first longest run of zero groups. -/
private theorem compressIpv6_length_cases (address : Vector UInt16 8) :
    (zeroRun address.toList = none ∧
      (compressIpv6 false address).length = groupDigits address.toList + 7) ∨
    ∃ start length, zeroRun address.toList = some (start, length) ∧ 2 ≤ length ∧
      start + length ≤ 8 ∧
      (compressIpv6 false address).length + length =
        groupDigits address.toList + (start - 1) + 2 + (8 - start - length - 1) := by
  have size : address.toList.length = 8 := by simp
  unfold compressIpv6 compressGroups
  cases hz : zeroRun address.toList with
  | none => exact .inl ⟨rfl, by simp [length_joinGroups_eq_joinedLength, joinedLength_eq]⟩
  | some run =>
    obtain ⟨start, length⟩ := run
    obtain ⟨two, hl⟩ := zeroRun_spec hz
    have whole := take_append_replicate_append_drop hl
    have fits : start + length ≤ 8 := by
      have le : length ≤ (address.toList.drop start).length :=
        hl ▸ (List.takeWhile_sublist _).length_le
      rw [List.length_drop, size] at le
      omega
    refine .inr ⟨start, length, rfl, two, fits, ?_⟩
    have total := groupDigits_cut (address.toList.take start)
      (address.toList.drop (start + length)) length
    rw [whole] at total
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, String.length_ofList,
      List.length_append, length_joinGroups_eq_joinedLength, joinedLength_eq, List.length_take,
      List.length_drop, size, List.length_cons, List.length_nil]
    omega

/-- A cut around zero groups reads back as all the groups. -/
private theorem parseIpv6_of_cut {address : Vector UInt16 8} {left right : List UInt16} {m : Nat}
    (pos : 0 < m) (whole : address.toList = left ++ List.replicate m 0 ++ right) :
    parseIpv6 (String.ofList (joinGroups left ++ ':' :: ':' :: joinGroups right)) =
      some address := by
  have size := congrArg List.length whole
  simp only [Vector.length_toList, List.length_append, List.length_replicate] at size
  have rest : 8 - (left.length + right.length) = m := by omega
  unfold parseIpv6
  simp only [String.toList_ofList, splitDoubleColon_joinGroups_colon, parseGroups_joinGroups,
    Option.bind_eq_bind, Option.bind_some, rest, ← whole]
  rw [ite_eq_left (by omega)]
  simp [Vector.toList]

/-- Size, digit sum, and longest-run facts for a cut around zero groups. -/
private theorem cut_facts {address : Vector UInt16 8} {left right : List UInt16} {m : Nat}
    (pos : 0 < m) (whole : address.toList = left ++ List.replicate m 0 ++ right) :
    left.length + m + right.length = 8 ∧
    groupDigits address.toList = groupDigits left + m + groupDigits right ∧
    (zeroRun address.toList = none → m = 1) ∧
    ∀ s l, zeroRun address.toList = some (s, l) → m ≤ l ∧ (m = l → s ≤ left.length) := by
  have size := congrArg List.length whole
  simp only [Vector.length_toList, List.length_append, List.length_replicate] at size
  have run : m ≤ ((address.toList.drop left.length).takeWhile (· = 0)).length :=
    whole ▸ zeroRun_at_cut_ge
  refine ⟨size.symm, whole ▸ groupDigits_cut left right m, fun none => ?_, fun s l some => ?_⟩
  · have := zeroRun_eq_none none left.length
    omega
  · obtain ⟨longest, first⟩ := zeroRun_longest some left.length
    exact ⟨by omega, fun same => first (by omega)⟩

/-- The RFC 5952 text of an IPv6 address is at most one character longer than any accepted text. -/
theorem length_compressIpv6_le_succ_of_parseIpv6 {text : String} {address : Vector UInt16 8}
    -- The text parses to the address.
    (parsed : parseIpv6 text = some address) :
    (compressIpv6 false address).length ≤ text.length + 1 := by
  have standard := compressIpv6_length_cases address
  rw [← String.length_toList (s := text)]
  rcases parseIpv6_cut_length parsed with all | ⟨left, right, m, pos, whole, le⟩
  · rw [joinedLength_eq, Vector.length_toList] at all
    rcases standard with ⟨-, len⟩ | ⟨s, l, -, two, fits, len⟩ <;> omega
  · obtain ⟨size, total, single, longest⟩ := cut_facts pos whole
    rw [joinedLength_eq, joinedLength_eq] at le
    rcases standard with ⟨none, len⟩ | ⟨s, l, some, two, fits, len⟩
    · have := single none
      omega
    · have := longest s l some
      omega

/-- Some accepted text is one character shorter than the RFC 5952 form in two cases.

Either an inner zero run ties a longest run at an end, or all zero runs have length one. -/
theorem exists_parseIpv6_length_succ_eq_compressIpv6_iff (address : Vector UInt16 8) :
    -- Some accepted text is one character shorter than the RFC 5952 form.
    (∃ text, parseIpv6 text = some address ∧
      text.length + 1 = (compressIpv6 false address).length) ↔
    -- An inner run of zero groups starts after 0 and ends before 8.
    ∃ start count, 0 < start ∧ 0 < count ∧ start + count < 8 ∧
      -- Those groups are all zero.
      (address.toList.drop start).take count = List.replicate count 0 ∧
      -- Any chosen compression run has the same length and touches an end of the address.
      ∀ first length, zeroRun address.toList = some (first, length) →
        length = count ∧ (first = 0 ∨ first + length = 8) := by
  have standard := compressIpv6_length_cases address
  constructor
  · rintro ⟨text, read, shorter⟩
    rw [← String.length_toList (s := text)] at shorter
    rcases parseIpv6_cut_length read with all | ⟨left, right, m, pos, whole, le⟩
    · rw [joinedLength_eq, Vector.length_toList] at all
      rcases standard with ⟨-, len⟩ | ⟨s, l, -, two, fits, len⟩ <;> omega
    · obtain ⟨size, total, single, longest⟩ := cut_facts pos whole
      rw [joinedLength_eq, joinedLength_eq] at le
      have zeros : (address.toList.drop left.length).take m = List.replicate m 0 := by
        rw [whole, List.append_assoc, List.drop_left, List.take_left' (by simp)]
      rcases standard with ⟨none, len⟩ | ⟨s, l, some, two, fits, len⟩
      · have := single none
        exact ⟨left.length, m, by omega, pos, by omega, zeros, by simp [none]⟩
      · have := longest s l some
        refine ⟨left.length, m, by omega, pos, by omega, zeros, fun first length same => ?_⟩
        rw [some] at same
        cases same
        omega
  · rintro ⟨start, count, inside, pos, before, zeros, ends⟩
    have whole : address.toList = address.toList.take start ++ List.replicate count 0 ++
        address.toList.drop (start + count) := by
      rw [← zeros, List.append_assoc, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    refine ⟨_, parseIpv6_of_cut pos whole, ?_⟩
    obtain ⟨-, total, single, -⟩ := cut_facts pos whole
    simp only [String.length_ofList, List.length_append, List.length_cons,
      length_joinGroups_eq_joinedLength, joinedLength_eq, List.length_take, List.length_drop,
      Vector.length_toList]
    rcases standard with ⟨none, len⟩ | ⟨s, l, some, two, fits, len⟩
    · have := single none
      omega
    · have := ends s l some
      omega

end EthLib.Networking.Proofs.Encoding.IpAddress
