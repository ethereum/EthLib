module

public import EthLib.Networking.Encoding.IpAddress
public import EthLib.Base.Proofs.Digits
public import EthLib.Base.Proofs.Decimal
import EthLib.Base.Proofs.List

/-!
# Proofs: the text forms of IP addresses

The compressed text of an IPv6 address reads back as that address, so two addresses never share it.

Compression replaces the first longest run of zero groups, by RFC 5952 section 4.2.3.

The dotted decimal text of an IPv4 address reads back as that address.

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

/-- The reader of IPv4 text accepts text as an address exactly when it is its dotted decimal. -/
theorem parseIpv4_eq_some_iff (cs : List Char) (address : Vector UInt8 4) :
    parseIpv4 cs = some address ↔ cs = ipv4Text address := by
  constructor
  · intro h
    unfold parseIpv4 at h
    cases hsplit : cs.splitOn '.' with
    | nil => simp [hsplit] at h
    | cons a rest =>
      cases rest with
      | nil => simp [hsplit] at h
      | cons b rest =>
        cases rest with
        | nil => simp [hsplit] at h
        | cons c rest =>
          cases rest with
          | nil => simp [hsplit] at h
          | cons d rest =>
            cases rest with
            | cons e rest => simp [hsplit] at h
            | nil =>
              rw [hsplit] at h
              cases ha : parseDecOctet a with
              | none => simp [ha] at h
              | some na =>
              cases hb : parseDecOctet b with
              | none => simp [ha, hb] at h
              | some nb =>
              cases hc : parseDecOctet c with
              | none => simp [ha, hb, hc] at h
              | some nc =>
              cases hd : parseDecOctet d with
              | none => simp [ha, hb, hc, hd] at h
              | some nd =>
              have hvec : #v[na.toUInt8, nb.toUInt8, nc.toUInt8, nd.toUInt8] = address := by
                simpa [ha, hb, hc, hd] using h
              have hna := (parseDecOctet_eq_some_iff a na).mp ha
              have hnb := (parseDecOctet_eq_some_iff b nb).mp hb
              have hnc := (parseDecOctet_eq_some_iff c nc).mp hc
              have hnd := (parseDecOctet_eq_some_iff d nd).mp hd
              have hcs : cs = ['.'].intercalate [a, b, c, d] := by
                rw [← List.intercalate_splitOn (xs := cs), hsplit]
              rw [hcs]
              unfold ipv4Text
              have hlist : address.toList = [na.toUInt8, nb.toUInt8, nc.toUInt8, nd.toUInt8] := by
                rw [← hvec]; rfl
              rw [hlist]
              simp only [List.map_cons, List.map_nil]
              have e1 : na.toUInt8.toNat = na := by
                simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : na < 256)]
              have e2 : nb.toUInt8.toNat = nb := by
                simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : nb < 256)]
              have e3 : nc.toUInt8.toNat = nc := by
                simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : nc < 256)]
              have e4 : nd.toUInt8.toNat = nd := by
                simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : nd < 256)]
              rw [e1, e2, e3, e4, hna.2, hnb.2, hnc.2, hnd.2]
  · intro h
    rw [h]
    exact parseIpv4_ipv4Text address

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

end EthLib.Networking.Proofs.Encoding.IpAddress
