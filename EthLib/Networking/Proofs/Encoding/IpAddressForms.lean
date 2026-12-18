module

public import EthLib.Networking.Proofs.Encoding.IpAddress
import EthLib.Base.Proofs.Hex

/-!
# Proofs: the IPv6 reader accepts every text form of RFC 4291

[RFC 4291] section 2.2 gives three text forms of an IPv6 address.

The first writes eight fields of one to four hexadecimal digits, separated by colons.

The second writes one run of zero groups as `::`, and the third ends in an IPv4 address.

The reader accepts each form, and their combinations, with each field read as its group.

A field in uppercase or with leading zeros reads as the group of its lowercase form.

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
private theorem wellFormed_of_parseHexGroup {cs : List Char} {g : UInt16}
    (h : parseHexGroup cs = some g) :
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

/-- A field reads as the same group in uppercase, so in either case. -/
theorem parseHexGroup_map_toUpper (cs : List Char) :
    parseHexGroup (cs.map Char.toUpper) = parseHexGroup cs := by
  simp [parseHexGroup, List.foldlM_map, Base.hexValue?_toUpper]

/-- A leading zero keeps the group that a field of one to three digits reads as. -/
theorem parseHexGroup_zero_cons {cs : List Char} (nonempty : cs ≠ []) (short : cs.length ≤ 3) :
    parseHexGroup ('0' :: cs) = parseHexGroup cs := by
  have zero : Base.hexValue? '0' = some 0 := by decide
  simp [parseHexGroup, List.foldlM_cons, zero, nonempty, show ¬4 < cs.length by omega,
    show ¬4 < cs.length + 1 by omega]

/-- The dotted decimal of two groups is not empty, and holds a dot and no colon. -/
private theorem ipv4Text_ipv4OfGroups (high low : UInt16) :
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
private theorem fields_wellFormed {ps : List (List Char × UInt16)}
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    (tail : Option (UInt16 × UInt16)) :
    ∀ f ∈ ps.map Prod.fst ++ ipv4TailFields tail, f ≠ [] ∧ ':' ∉ f := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have field := wellFormed_of_parseHexGroup (hps p hp)
    exact ⟨field.1, field.2.1⟩
  · rcases tail with _ | ⟨high, low⟩
    · cases hf
    · rw [ipv4TailFields, List.mem_singleton] at hf
      subst hf
      exact ⟨(ipv4Text_ipv4OfGroups high low).1, (ipv4Text_ipv4OfGroups high low).2.1⟩

/-! ## Reading the fields -/

/-- Fields read one group each, and an IPv4 tail two, where the reader allows a tail. -/
private theorem parseFields_append_ipv4TailFields (ipv4Tail : Bool)
    {ps : List (List Char × UInt16)}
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
      · have hdot := (wellFormed_of_parseHexGroup hg).2.2
        simp [ipv4TailFields, ipv4TailGroups, parseFields, parseField, hdot, hg]
      · simp [ipv4TailFields] at htail
    · rw [hrest] at ih
      rw [List.map_cons, List.cons_append, hrest, parseFields, hg, ih]
      · rfl
      · simp

/-- Fields separated by colons read as their groups, with a tail where the reader allows one. -/
private theorem parseGroups_fields (ipv4Tail : Bool) {ps : List (List Char × UInt16)}
    (hps : ∀ p ∈ ps, parseHexGroup p.1 = some p.2)
    (tail : Option (UInt16 × UInt16)) (allowed : tail = none ∨ ipv4Tail = true) :
    parseGroups ipv4Tail ([':'].intercalate (ps.map Prod.fst ++ ipv4TailFields tail)) =
      some (ps.map Prod.snd ++ ipv4TailGroups tail) := by
  rw [parseGroups_intercalate ipv4Tail (fields_wellFormed hps tail)]
  exact parseFields_append_ipv4TailFields ipv4Tail hps tail allowed

/-! ## Completeness of the reader -/

/-- Eight groups and the vector that the reader builds from them agree. -/
private theorem map_toList_of_length {groups : List UInt16} (h : groups.length = 8) :
    (if h : groups.length = 8 then some (⟨groups.toArray, by simpa using h⟩ : Vector UInt16 8)
      else none).map Vector.toList = some groups := by
  simp [h]

/-- The reader reads the first and third forms of RFC 4291, without `::`, as their groups.

A field reads as a group exactly when it is one to four hexadecimal digits. -/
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
  simp only [parseGroups_fields true hps tail (.inr rfl), Option.bind_eq_bind,
    Option.bind_some]
  exact map_toList_of_length eight

/-- The reader reads the second form of RFC 4291 as the groups around `::`, with zeros in its place.

The text before `::` has hexadecimal fields only; the text after may end in an IPv4 address. -/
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
  have hparseLeft := parseGroups_fields false hls none (.inl rfl)
  simp only [ipv4TailFields, ipv4TailGroups, List.append_nil] at hparseLeft
  have hparseRight := parseGroups_fields true hrs tail (.inr rfl)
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
