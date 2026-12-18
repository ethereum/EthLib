module

public import EthLib.Networking.Proofs.Encoding.IpAddress

/-!
# Proofs: the IPv6 reader accepts every text form of RFC 4291

[RFC 4291] section 2.2 gives three text forms of an IPv6 address.

The first writes eight fields of one to four hexadecimal digits, separated by colons.

The second writes one run of zero groups as `::`, and the third ends in an IPv4 address.

The reader reads each form, and their combinations, as the groups that the text writes.

[RFC 4291]: https://www.rfc-editor.org/rfc/rfc4291#section-2.2
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Encoding.IpAddress

open EthLib.Networking.Encoding.IpAddress

/-! ## The text forms -/

/-- The fields of an optional IPv4 tail: none, or the dotted decimal of the two groups. -/
def ipv4TailFields : Option (UInt16 × UInt16) → List (List Char)
  | none => []
  | some (high, low) => [ipv4Text (ipv4OfGroups high low)]

/-- The groups of an optional IPv4 tail: none, or the two groups that it fills. -/
def ipv4TailGroups : Option (UInt16 × UInt16) → List UInt16
  | none => []
  | some (high, low) => [high, low]

/-! ## Fields -/

/-- A character with no hexadecimal value stops the read of a group. -/
private theorem foldlM_hexValue_isSome {cs : List Char} {init r : Nat}
    (h : cs.foldlM (fun acc c => (acc * 16 + ·.toNat) <$> Base.hexValue? c) init = some r) :
    ∀ c ∈ cs, (Base.hexValue? c).isSome := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldlM_cons] at h
    cases hc : Base.hexValue? c with
    | none => simp [hc] at h
    | some v =>
      simp only [hc, Option.map_eq_map, Option.map_some, Option.bind_eq_bind,
        Option.bind_some] at h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp [hc]
      · exact ih h d hd

/-- A field that reads as a group is not empty and holds no colon and no dot. -/
theorem parseHexGroup_eq_some {cs : List Char} {g : UInt16} (h : parseHexGroup cs = some g) :
    cs ≠ [] ∧ ':' ∉ cs ∧ '.' ∉ cs := by
  unfold parseHexGroup at h
  split at h
  · cases h
  rename_i hlen
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
  have hsome := foldlM_hexValue_isSome hr
  refine ⟨fun hnil => hlen (.inl hnil), fun hc => ?_, fun hc => ?_⟩
  · have := hsome _ hc
    revert this
    decide
  · have := hsome _ hc
    revert this
    decide

/-- A read of hexadecimal digits succeeds from any start. -/
private theorem foldlM_hexValue_isSome_of {cs : List Char} (init : Nat)
    (h : ∀ c ∈ cs, (Base.hexValue? c).isSome) :
    (cs.foldlM (fun acc c => (acc * 16 + ·.toNat) <$> Base.hexValue? c) init).isSome := by
  induction cs generalizing init with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h c (by simp))
    simp only [List.foldlM_cons, hv, Option.map_eq_map, Option.map_some, Option.bind_eq_bind,
      Option.bind_some]
    exact ih _ fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- One to four hexadecimal digits, in either case and with leading zeros, read as a group. -/
theorem parseHexGroup_isSome {cs : List Char} (nonempty : cs ≠ []) (short : cs.length ≤ 4)
    (digits : ∀ c ∈ cs, (Base.hexValue? c).isSome) : (parseHexGroup cs).isSome := by
  unfold parseHexGroup
  simp only [nonempty, false_or, show ¬4 < cs.length by omega, ite_false, Option.isSome_map]
  exact foldlM_hexValue_isSome_of 0 digits

/-- The dotted decimal of two groups is not empty, and holds a dot and no colon. -/
theorem ipv4Text_ipv4OfGroups (high low : UInt16) :
    ipv4Text (ipv4OfGroups high low) ≠ [] ∧ ':' ∉ ipv4Text (ipv4OfGroups high low) ∧
      '.' ∈ ipv4Text (ipv4OfGroups high low) := by
  have hdot : '.' ∈ ipv4Text (ipv4OfGroups high low) := by
    simp [ipv4Text, ipv4OfGroups, List.intercalate_cons_cons]
  refine ⟨List.ne_nil_of_mem hdot, fun hm => ?_, hdot⟩
  rcases mem_ipv4Text hm with hd | hd
  · revert hd
    decide
  · cases hd

/-- Every field of hexadecimal fields and a tail is not empty and holds no colon. -/
theorem fields_wellFormed {ps : List (List Char × UInt16)}
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    (tail : Option (UInt16 × UInt16)) :
    ∀ f ∈ ps.map Prod.fst ++ ipv4TailFields tail, f ≠ [] ∧ ':' ∉ f := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact ⟨(parseHexGroup_eq_some (hps p hp)).1, (parseHexGroup_eq_some (hps p hp)).2.1⟩
  · rcases tail with _ | ⟨high, low⟩
    · cases hf
    · rw [ipv4TailFields, List.mem_singleton] at hf
      subst hf
      exact ⟨(ipv4Text_ipv4OfGroups high low).1, (ipv4Text_ipv4OfGroups high low).2.1⟩

/-! ## Splitting at a double colon -/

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

/-! ## Reading the fields -/

/-- Fields read one group each, and an IPv4 tail two, where the reader allows a tail. -/
theorem parseFields_append_ipv4TailFields (ipv4Tail : Bool) {ps : List (List Char × UInt16)}
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    (tail : Option (UInt16 × UInt16)) (allowed : tail = none ∨ ipv4Tail = true) :
    parseFields ipv4Tail (ps.map Prod.fst ++ ipv4TailFields tail) =
      some (ps.map Prod.snd ++ ipv4TailGroups tail) := by
  induction ps with
  | nil =>
    rcases tail with _ | ⟨high, low⟩
    · rfl
    · obtain rfl : ipv4Tail = true := by simpa using allowed
      simp [ipv4TailFields, ipv4TailGroups, parseFields, parseField,
        (ipv4Text_ipv4OfGroups high low).2.2, parseIpv4Groups_ipv4OfGroups]
  | cons p ps ih =>
    have hg := hps p (by simp)
    have ih := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rcases hrest : ps.map Prod.fst ++ ipv4TailFields tail with _ | ⟨f', rest⟩
    · obtain ⟨hnil, htail⟩ := List.append_eq_nil_iff.mp hrest
      obtain rfl : ps = [] := List.map_eq_nil_iff.mp hnil
      rcases tail with _ | ⟨high, low⟩
      · have hdot := (parseHexGroup_eq_some hg).2.2
        simp [ipv4TailFields, ipv4TailGroups, parseFields, parseField, hdot, hg]
      · simp [ipv4TailFields] at htail
    · rw [hrest] at ih
      rw [List.map_cons, List.cons_append, hrest, parseFields, hg, ih]
      · rfl
      · simp

/-- Fields separated by colons read as their groups, with a tail where the reader allows one. -/
theorem parseGroups_intercalate (ipv4Tail : Bool) {ps : List (List Char × UInt16)}
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    (tail : Option (UInt16 × UInt16)) (allowed : tail = none ∨ ipv4Tail = true) :
    parseGroups ipv4Tail ([':'].intercalate (ps.map Prod.fst ++ ipv4TailFields tail)) =
      some (ps.map Prod.snd ++ ipv4TailGroups tail) := by
  have hwf := fields_wellFormed hps tail
  have hfields := parseFields_append_ipv4TailFields ipv4Tail hps tail allowed
  rcases hall : ps.map Prod.fst ++ ipv4TailFields tail with _ | ⟨f, rest⟩
  · obtain ⟨hnil, htail⟩ := List.append_eq_nil_iff.mp hall
    obtain rfl : ps = [] := List.map_eq_nil_iff.mp hnil
    rcases tail with _ | ⟨high, low⟩
    · rfl
    · simp [ipv4TailFields] at htail
  · rw [hall] at hwf hfields
    have hsplit : ([':'].intercalate (f :: rest)).splitOn ':' = f :: rest :=
      List.splitOn_intercalate ':' (fun l hl => (hwf l hl).2) (by simp)
    have hne : [':'].intercalate (f :: rest) ≠ [] := by
      obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (hwf f (by simp)).1
      cases rest <;> simp [List.intercalate_cons_cons, hct]
    simp only [parseGroups, hne, ite_false, hsplit]
    exact hfields

/-! ## Completeness of the reader -/

/-- Eight groups and the vector that the reader builds from them agree. -/
private theorem map_toList_of_length {groups : List UInt16} (h : groups.length = 8) :
    (if h : groups.length = 8 then some (⟨groups.toArray, by simpa using h⟩ : Vector UInt16 8)
      else none).map Vector.toList = some groups := by
  simp [h]

/-- The reader reads the first and third forms of RFC 4291, without `::`, as their groups.

Each field reads as a group by `parseHexGroup`, so it is one to four hexadecimal digits. -/
theorem parseIpv6_intercalate {ps : List (List Char × UInt16)}
    -- Each field of the text reads as its group.
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    -- An optional IPv4 tail in dotted decimal ends the text.
    (tail : Option (UInt16 × UInt16))
    -- The text writes eight groups in all.
    (eight : (ps.map Prod.snd ++ ipv4TailGroups tail).length = 8) :
    -- The reader reads the text as those eight groups.
    (parseIpv6 (String.ofList ([':'].intercalate (ps.map Prod.fst ++ ipv4TailFields tail)))).map
      Vector.toList = some (ps.map Prod.snd ++ ipv4TailGroups tail) := by
  unfold parseIpv6
  rw [String.toList_ofList, splitDoubleColon_intercalate (fields_wellFormed hps tail)]
  simp only [parseGroups_intercalate true hps tail (.inr rfl), Option.bind_eq_bind,
    Option.bind_some]
  exact map_toList_of_length eight

/-- The reader reads the second form of RFC 4291, with `::`, as its groups, with zeros for it.

The text before `::` has hexadecimal fields only, and the text after it may end in IPv4. -/
theorem parseIpv6_intercalate_doubleColon {ls rs : List (List Char × UInt16)}
    -- Each field before the `::` reads as its group.
    (hls : ∀ p ∈ ls, parseHexGroup p.1 = some p.2)
    -- Each field after the `::` reads as its group.
    (hrs : ∀ p ∈ rs, parseHexGroup p.1 = some p.2)
    -- An optional IPv4 tail in dotted decimal ends the text.
    (tail : Option (UInt16 × UInt16))
    -- The text writes at most seven groups, so the `::` stands for at least one.
    (seven : ls.length + rs.length + (ipv4TailGroups tail).length ≤ 7) :
    -- The reader reads the text as the groups before, zeros for the `::`, and the groups after.
    (parseIpv6 (String.ofList ([':'].intercalate (ls.map Prod.fst) ++ ':' :: ':' ::
        [':'].intercalate (rs.map Prod.fst ++ ipv4TailFields tail)))).map Vector.toList =
      some (ls.map Prod.snd ++
        List.replicate (8 - (ls.length + rs.length + (ipv4TailGroups tail).length)) 0 ++
        (rs.map Prod.snd ++ ipv4TailGroups tail)) := by
  have hleft := fields_wellFormed hls none
  simp only [ipv4TailFields, List.append_nil] at hleft
  have hparseLeft := parseGroups_intercalate false hls none (.inl rfl)
  simp only [ipv4TailFields, ipv4TailGroups, List.append_nil] at hparseLeft
  have hparseRight := parseGroups_intercalate true hrs tail (.inr rfl)
  unfold parseIpv6
  rw [String.toList_ofList, splitDoubleColon_intercalate_colon hleft]
  simp only [hparseLeft, hparseRight, Option.bind_eq_bind, Option.bind_some, List.length_map,
    List.length_append, show ls.length + (rs.length + (ipv4TailGroups tail).length) ≤ 7 by omega,
    ite_true]
  rw [dite_eq_left]
  · simp [Nat.add_assoc]
  · simp only [List.length_replicate]
    omega

end EthLib.Networking.Proofs.Encoding.IpAddress
