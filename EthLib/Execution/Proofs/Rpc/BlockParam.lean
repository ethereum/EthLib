module

public import EthLib.Execution.Rpc.BlockParam
public import EthLib.Serialization.Proofs.JsonRpc
import EthLib.Base.Proofs.Nat

/-!
# Proofs: the block parameter

Each reader of a block parameter reads back what the writer writes.

A tag, and a hash in the object of EIP-1898, read back.

A number reads back when its text is no hash, which holds for every number below `2^252`.

A number with 64 hex digits reads as a hash, as the official fixtures read it.

A range rejects the tag `pending`.

A number or a tag reads exactly from the text of a number or the name of a tag.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc

/-- No tag name starts with `0x`. -/
private theorem name_ne_hex (t : BlockTag) (l : List Char) : t.name.toList ≠ '0' :: 'x' :: l := by
  cases t <;> simp [BlockTag.name]

/-- A tag name is not the text of a quantity. -/
private theorem uint_name (what : String) (t : BlockTag) (v : Nat) :
    uint what (.str t.name) ≠ .ok v := by
  intro h
  rw [uint_eq_ok_iff] at h
  unfold quantityJson at h
  have h := congrArg String.toList (Lean.Json.str.inj h)
  rw [String.toList_append] at h
  exact name_ne_hex t _ h

/-- A tag name is not the text of a hash. -/
private theorem hash32_name (what : String) (t : BlockTag) (h : Hash32) :
    hash32 what (.str t.name) ≠ .ok h := by
  intro he
  unfold hash32 at he
  rw [fixedBytes_false_eq_ok_iff] at he
  have he := congrArg String.toList (Lean.Json.str.inj he)
  rw [toList_hexString] at he
  exact name_ne_hex t _ he

/-- The reader of tags reads back the name of a tag. -/
private theorem blockTag_name (what : String) (t : BlockTag) :
    blockTag what (.str t.name) = .ok t := by
  cases t <;> rfl

/-- A name that is a tag is the name of that tag. -/
private theorem ofName_eq (s : String) (t : BlockTag) (h : BlockTag.ofName? s = some t) :
    s = t.name := by
  unfold BlockTag.ofName? at h
  split at h <;> first | (obtain rfl := Option.some.inj h; rfl) | cases h

/-- The reader of tags rejects the text of a quantity. -/
private theorem blockTag_quantity (what : String) (n : Nat) :
    (blockTag what (quantityJson n)).toOption = none := by
  unfold quantityJson blockTag
  simp only
  cases h : BlockTag.ofName? ("0x" ++ String.ofList (Nat.toDigits 16 n)) with
  | none => rfl
  | some t =>
    exfalso
    have := congrArg String.toList (ofName_eq _ _ h)
    rw [String.toList_append] at this
    exact name_ne_hex t _ this.symm

/-- The reader of numbers rejects a tag name. -/
private theorem uint_name_none (what : String) (t : BlockTag) :
    (uint what (.str t.name)).toOption = none := by
  cases h : uint what (.str t.name) with
  | error e => rfl
  | ok v => exact absurd h (uint_name what t v)

/-- The reader of hashes rejects a tag name. -/
private theorem hash32_name_none (what : String) (t : BlockTag) :
    (hash32 what (.str t.name)).toOption = none := by
  cases h : hash32 what (.str t.name) with
  | error e => rfl
  | ok v => exact absurd h (hash32_name what t v)

/-- A number or a tag reads back a number. -/
theorem blockNumberOrTag_number (what : String) (n : Nat) :
    blockNumberOrTag what (blockParamJson (.number n)) = .ok (.number n) := by
  unfold blockNumberOrTag
  rcases hb : blockTag what (blockParamJson (.number n)) with e | t
  · simp [blockParamJson, uint_quantityJson, bind, Except.bind, pure, Except.pure]
  · have h := blockTag_quantity what n
    simp only [blockParamJson] at hb
    rw [hb] at h
    cases h

/-- A number or a tag reads back a tag. -/
theorem blockNumberOrTag_tag (what : String) (t : BlockTag) :
    blockNumberOrTag what (blockParamJson (.tag t)) = .ok (.tag t) := by
  unfold blockNumberOrTag
  rw [blockParamJson, blockTag_name]
  rfl

/-- A number or a tag of a range reads back a number. -/
theorem blockNumberOrTagForRange_number (what : String) (n : Nat) :
    blockNumberOrTagForRange what (blockParamJson (.number n)) = .ok (.number n) := by
  unfold blockNumberOrTagForRange
  rw [blockNumberOrTag_number]
  rfl

/-- A number or a tag of a range reads back every tag but `pending`. -/
theorem blockNumberOrTagForRange_tag (what : String) {t : BlockTag} (ht : t ≠ .pending) :
    blockNumberOrTagForRange what (blockParamJson (.tag t)) = .ok (.tag t) := by
  unfold blockNumberOrTagForRange
  rw [blockNumberOrTag_tag]
  cases t <;> first | rfl | exact absurd rfl ht

/-- A number or a tag of a range rejects the tag `pending`. -/
theorem blockNumberOrTagForRange_pending (what : String) :
    (blockNumberOrTagForRange what (blockParamJson (.tag .pending))).toOption = none := by
  unfold blockNumberOrTagForRange
  rw [blockNumberOrTag_tag]
  rfl

/-- The reader of tags reads exactly the names of the tags. -/
private theorem blockTag_eq_ok_iff {what : String} {j : Lean.Json} {t : BlockTag} :
    blockTag what j = .ok t ↔ j = .str t.name := by
  constructor
  · intro h
    cases j with
    | str s =>
      unfold blockTag at h
      cases ho : BlockTag.ofName? s with
      | none => simp [ho, reject, throw, throwThe, MonadExceptOf.throw] at h
      | some t' =>
        simp only [ho, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [ofName_eq s _ ho]
    | _ => simp [blockTag, reject, throw, throwThe, MonadExceptOf.throw] at h
  · rintro rfl
    exact blockTag_name what t

/-- A number or a tag reads exactly from the text of a number or from the name of a tag. -/
theorem blockNumberOrTag_eq_ok_iff {what : String} {j : Lean.Json} {p : BlockParam} :
    blockNumberOrTag what j = .ok p ↔
      (∃ n, p = .number n ∧ j = quantityJson n) ∨ ∃ t, p = .tag t ∧ j = .str t.name := by
  unfold blockNumberOrTag
  rcases hb : blockTag what j with e | t
  · have notTag : ∀ t : BlockTag, j ≠ .str t.name := fun t ht => by
      have := hb.symm.trans (blockTag_eq_ok_iff.mpr ht)
      cases this
    simp only [bind, Except.bind, pure, Except.pure]
    rcases hu : uint what j with e' | n
    · simp only [reduceCtorEq, false_iff, not_or, not_exists, not_and]
      refine ⟨fun n _ hj => ?_, fun t _ ht => notTag t ht⟩
      rw [← uint_eq_ok_iff] at hj
      rw [hu] at hj
      cases hj
    · rw [uint_eq_ok_iff] at hu
      constructor
      · intro h
        cases h
        exact .inl ⟨n, rfl, hu⟩
      · rintro (⟨m, rfl, hm⟩ | ⟨t, rfl, ht⟩)
        · rw [hu] at hm
          rw [quantityJson_inj.mp hm]
        · exact absurd ht (notTag t)
  · rw [blockTag_eq_ok_iff] at hb
    subst hb
    simp only [pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl
      exact .inr ⟨t, rfl, rfl⟩
    · rintro (⟨n, rfl, hn⟩ | ⟨t', rfl, ht⟩)
      · exact absurd (uint_eq_ok_iff.mpr hn) (uint_name what t n)
      · cases t <;> cases t' <;> first | rfl | simp [BlockTag.name] at ht

/-- A number or a tag of a range reads exactly from the text of a number or a tag but `pending`. -/
theorem blockNumberOrTagForRange_eq_ok_iff {what : String} {j : Lean.Json} {p : BlockParam} :
    blockNumberOrTagForRange what j = .ok p ↔
      (∃ n, p = .number n ∧ j = quantityJson n) ∨
        ∃ t, t ≠ .pending ∧ p = .tag t ∧ j = .str t.name := by
  unfold blockNumberOrTagForRange
  rcases hb : blockNumberOrTag what j with e | q
  · simp only [bind, Except.bind, reduceCtorEq, false_iff]
    intro h
    have := (blockNumberOrTag_eq_ok_iff (what := what)).mpr
      (h.imp id fun ⟨t, _, hp, ht⟩ => ⟨t, hp, ht⟩)
    rw [hb] at this
    cases this
  · rw [blockNumberOrTag_eq_ok_iff] at hb
    rcases hb with ⟨n, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro rfl
        exact .inl ⟨n, rfl, rfl⟩
      · rintro (⟨m, rfl, hm⟩ | ⟨t, -, rfl, ht⟩)
        · rw [quantityJson_inj.mp hm]
        · exact absurd (uint_eq_ok_iff.mpr ht.symm) (uint_name what t n)
    · have notNumber : ∀ n, Lean.Json.str t.name ≠ quantityJson n := fun n hn =>
        uint_name what t n (uint_eq_ok_iff.mpr hn)
      have nameInj : ∀ t', Lean.Json.str t.name = .str t'.name ↔ t = t' := by
        intro t'
        cases t <;> cases t' <;> simp [BlockTag.name]
      simp only [notNumber, nameInj, and_false, exists_false, false_or]
      cases t <;> simp [bind, Except.bind, pure, Except.pure, reject, throw, throwThe,
        MonadExceptOf.throw, eq_comm]

/-- A number, a tag or a hash reads back a tag. -/
theorem blockNumberOrTagOrHash_tag (what : String) (t : BlockTag) :
    blockNumberOrTagOrHash what (blockParamJson (.tag t)) = .ok (.tag t) := by
  have h1 := hash32_name_none what t
  have h2 := uint_name_none what t
  unfold blockNumberOrTagOrHash
  rw [blockParamJson, blockTag_name]
  rcases e1 : hash32 what (.str t.name) with _ | _
  · rcases e2 : uint what (.str t.name) with _ | _
    · rfl
    · rw [e2] at h2
      cases h2
  · rw [e1] at h1
    cases h1

/-- A number, a tag or a hash reads back a hash with its flag. -/
theorem blockNumberOrTagOrHash_hash (what : String) (h : Hash32) (c : Bool) :
    blockNumberOrTagOrHash what (blockParamJson (.hash h c)) = .ok (.hash h c) := by
  obtain ⟨kvs, hobj, hlen, hmem, hd⟩ := toList_mkObj (pairs := [
    ("blockHash", dataJson h.toList), ("requireCanonical", .bool c)]) (by simp)
  have hnone : kvs.toList.lookup "blockNumber" = none := by
    have : ∀ p ∈ kvs.toList, p.1 ≠ "blockNumber" := by
      intro p hp
      have := (hmem p).mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp
    generalize kvs.toList = l at this
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.lookup]
      have hq := this q (by simp)
      have hb : ("blockNumber" == q.1) = false := by simpa using Ne.symm hq
      rw [hb]
      exact ih fun p hp => this p (by simp [hp])
  have hh := lookup_of_mem hd ((hmem ("blockHash", dataJson h.toList)).mpr (by simp))
  have hc := lookup_of_mem hd ((hmem ("requireCanonical", .bool c)).mpr (by simp))
  have hall : (kvs.toList.all fun (k, _) => k == "blockHash" || k == "requireCanonical") =
      true := by
    refine List.all_eq_true.mpr fun p hp => ?_
    have := (hmem p).mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp
  have hx : hash32 what (dataJson h.toList) = .ok h := fixedBytes_hexString what 32 h false
  unfold blockNumberOrTagOrHash
  rw [blockParamJson, hobj]
  simp only [hnone, hh, hc, hall, requireCanonical, hx]
  rfl

/-- The text of a number below `2^252` has fewer than 64 digits, so it is no hash. -/
theorem hash32_quantityJson_of_lt (what : String) {n : Nat} (hn : n < 2 ^ 252) :
    (hash32 what (quantityJson n)).toOption = none := by
  cases h : hash32 what (quantityJson n) with
  | error e => rfl
  | ok v =>
    exfalso
    unfold hash32 at h
    rw [fixedBytes_false_eq_ok_iff] at h
    have h := congrArg String.toList (Lean.Json.str.inj h)
    unfold quantityJson at h
    rw [String.toList_append, toList_hexString, String.toList_ofList] at h
    have h := congrArg List.length (List.append_cancel_left (as := ['0', 'x']) h)
    have hv := length_flatMap_byteHexDigits v.toList
    have hs : v.toList.length = 32 := by simp
    simp only [← List.flatMap_def] at h
    have hd := (Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 63) (by omega)
      (by omega)).mpr (by
        have : (16 : Nat) ^ 63 = 2 ^ 252 := by decide
        omega)
    simp only [String.toList_ofList] at h
    omega

/-- A number, a tag or a hash reads back a number whose text is no hash. -/
theorem blockNumberOrTagOrHash_number (what : String) {n : Nat}
    (hn : (hash32 what (quantityJson n)).toOption = none) :
    blockNumberOrTagOrHash what (blockParamJson (.number n)) = .ok (.number n) := by
  have hu := uint_quantityJson what n
  unfold blockNumberOrTagOrHash
  rw [blockParamJson]
  unfold quantityJson at *
  rcases e : hash32 what (.str ("0x" ++ String.ofList (Nat.toDigits 16 n))) with _ | _
  · rw [hu]
    rfl
  · rw [e] at hn
    cases hn

/-- A hash written as a bare string reads as that hash, without the flag. -/
theorem blockNumberOrTagOrHash_hashString (what : String) (h : Hash32) :
    blockNumberOrTagOrHash what (dataJson h.toList) = .ok (.hash h false) := by
  have hx : hash32 what (.str (hexString h.toList)) = .ok h := fixedBytes_hexString what 32 h false
  unfold blockNumberOrTagOrHash
  simp only [dataJson]
  rw [hx]
  split <;> simp_all [pure, Except.pure]


/-- A natural number writes in 64 hexadecimal digits exactly when it lies in `[2^252, 2^256)`. -/
private theorem digits_length_eq {n : Nat} :
    (Nat.toDigits 16 n).length = 64 ↔ 2 ^ 252 ≤ n ∧ n < 2 ^ 256 := by
  have h63 : (16 : Nat) ^ 63 = 2 ^ 252 := by decide
  have h64 : (16 : Nat) ^ 64 = 2 ^ 256 := by decide
  constructor
  · intro h
    constructor
    · by_cases hc : n < 2 ^ 252
      · have hle : (Nat.toDigits 16 n).length ≤ 63 :=
          (Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 63) (by omega) (by omega)).mpr
            (by omega)
        omega
      · omega
    · have hlt : n < 16 ^ 64 :=
        (Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 64) (by omega) (by omega)).mp
          (by omega)
      omega
  · rintro ⟨h1, h2⟩
    have hle : (Nat.toDigits 16 n).length ≤ 64 :=
      (Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 64) (by omega) (by omega)).mpr
        (by omega)
    have hgt : ¬ (Nat.toDigits 16 n).length ≤ 63 := by
      intro hle63
      have hlt : n < 16 ^ 63 :=
        (Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 63) (by omega) (by omega)).mp hle63
      omega
    omega

/-- Reading a lowercase hexadecimal digit character recovers its numeric value. -/
private theorem hexValue_digitChar (d : Nat) (hd : d < 16) :
    hexValue? (Nat.digitChar d) = some d.toUInt8 := by
  have h : Nat.digitChar d = hexDigitChar (Fin.mk d hd) := by
    simp only [EthLib.Base.digitChar_eq]
    revert d
    decide +revert
  rw [h, hexValue?_hexDigitChar]

/-- An even-length list of lowercase hexadecimal digits parses into half as many bytes. -/
private theorem hexBytesFrom_digits :
    ∀ (cs : List Char) (out : ByteArray),
      (∀ c ∈ cs, ∃ d, d < 16 ∧ c = Nat.digitChar d) →
      cs.length % 2 = 0 →
      ∃ b : ByteArray, hexBytesFrom? cs out = some (out ++ b) ∧ b.size = cs.length / 2
  | [], out, _, _ => ⟨.empty, by simp [hexBytesFrom?], rfl⟩
  | [_], _, _, hlen => by simp at hlen
  | c1 :: c2 :: rest, out, hall, hlen => by
      obtain ⟨d1, hd1, rfl⟩ := hall c1 (by simp)
      obtain ⟨d2, hd2, rfl⟩ := hall c2 (by simp)
      obtain ⟨b, hb, hsize⟩ := hexBytesFrom_digits rest
        (out.push (16 * d1.toUInt8 + d2.toUInt8))
        (fun c hc => hall c (by simp [hc])) (by
          simp only [List.length_cons] at hlen ⊢
          omega)
      refine ⟨ByteArray.mk ((16 * d1.toUInt8 + d2.toUInt8) :: b.data.toList).toArray, ?_, ?_⟩
      · simp only [hexBytesFrom?, hexValue_digitChar d1 hd1,
          hexValue_digitChar d2 hd2, bind, Option.bind]
        rw [hb]
        congr 1
        apply ByteArray.ext
        apply Array.ext'
        simp [ByteArray.data_append]
      · have hb1 : (ByteArray.mk ((16 * d1.toUInt8 + d2.toUInt8) :: b.data.toList).toArray).size =
            b.size + 1 := by simp
        rw [hb1, hsize]
        simp only [List.length_cons]
        omega

/-- A quantity parses as a 32-byte hash exactly when it lies in `[2^252, 2^256)`. -/
theorem hash32_quantityJson_eq_ok_iff
    -- The field name used in error messages and the numeric quantity.
    (what : String) (n : Nat) :
    -- The quantity parses as a 32-byte hash exactly when its hex text has 64 digits.
    (∃ h, hash32 what (quantityJson n) = .ok h) ↔ 2 ^ 252 ≤ n ∧ n < 2 ^ 256 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← digits_length_eq]
    unfold hash32 at hv
    rw [fixedBytes_false_eq_ok_iff] at hv
    have h := congrArg String.toList (Lean.Json.str.inj hv)
    unfold quantityJson at h
    rw [String.toList_append, toList_hexString, String.toList_ofList] at h
    have hlen := congrArg List.length (List.append_cancel_left (as := ['0', 'x']) h)
    have hvlen := length_flatMap_byteHexDigits v.toList
    have hs : v.toList.length = 32 := by simp
    simp only [← List.flatMap_def, String.toList_ofList] at hlen
    omega
  · intro hn
    have hlen : (Nat.toDigits 16 n).length = 64 := digits_length_eq.mpr hn
    obtain ⟨b, hb, hsize⟩ := hexBytesFrom_digits (Nat.toDigits 16 n) .empty
      (toDigits_hex n).1 (by omega)
    have hb' : hexBytes? (Nat.toDigits 16 n) = some b := by
      simpa [hexBytes?] using hb
    have hsize32 : b.size = 32 := by omega
    refine ⟨Vector.mk b.data hsize32, ?_⟩
    unfold hash32
    rw [fixedBytes_eq_ok_iff]
    show bytesOf what false (quantityJson n) = .ok b
    unfold bytesOf quantityJson
    rw [hexDigits_ascii what (Nat.toDigits 16 n) (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := (toDigits_hex n).1 c hc
      exact (asciiHexValue_digitChar d hd).2)]
    have hchars : ((Nat.toDigits 16 n).map fun c => c.val.toUInt8).toByteArray.data.toList.map
        Char.ofUInt8 = Nat.toDigits 16 n := by
      simp only [List.data_toByteArray, List.map_map]
      calc (Nat.toDigits 16 n).map (Char.ofUInt8 ∘ fun c => c.val.toUInt8)
          = (Nat.toDigits 16 n).map id := by
            apply List.map_congr_left
            intro c hc
            obtain ⟨d, hd, rfl⟩ := (toDigits_hex n).1 c hc
            have key : ∀ d : Fin 16,
                Char.ofUInt8 (Nat.digitChar d.val).val.toUInt8 = Nat.digitChar d.val := by
              simp only [EthLib.Base.digitChar_eq]
              decide
            simp only [Function.comp_apply, id_eq]
            exact key (Fin.mk d hd)
        _ = Nat.toDigits 16 n := List.map_id _
    have hupper : (((Nat.toDigits 16 n).map fun c => c.val.toUInt8).toByteArray.data.toList.map
        Char.ofUInt8).any Char.isUpper = false := by
      rw [hchars, List.any_eq_false]
      intro c hc
      obtain ⟨d, hd, rfl⟩ := (toDigits_hex n).1 c hc
      have key : ∀ d : Fin 16, (Nat.digitChar d.val).isUpper = false := by
        simp only [EthLib.Base.digitChar_eq]
        decide
      rw [key (Fin.mk d hd)]
      simp
    have hsz : ((Nat.toDigits 16 n).map fun c => c.val.toUInt8).toByteArray.size % 2 = 0 := by
      simp [hlen]
    rw [hchars] at hupper
    simp only [bind, Except.bind, hsz, hupper, hchars, hb', pure, Except.pure,
      Bool.not_false, Bool.true_and]
    simp

/-- A numeric block parameter in `[2^252, 2^256)` reads back as a non-canonical hash. -/
theorem blockNumberOrTagOrHash_number_eq_hash
    -- The field name and a 64-hex-digit block number.
    (what : String) {n : Nat}
    -- The number has 64 hexadecimal digits.
    (lo : 2 ^ 252 ≤ n) (hi : n < 2 ^ 256) :
    -- The parser reads its JSON encoding as a hash without the canonical flag.
    ∃ h, blockNumberOrTagOrHash what (blockParamJson (.number n)) = .ok (.hash h false) := by
  obtain ⟨h, hh⟩ := (hash32_quantityJson_eq_ok_iff what n).mpr ⟨lo, hi⟩
  refine ⟨h, ?_⟩
  unfold blockNumberOrTagOrHash
  rw [blockParamJson, hh]
  rfl

/-- A block parameter reads back unchanged exactly when a number avoids `[2^252, 2^256)`. -/
theorem blockNumberOrTagOrHash_blockParamJson_eq_ok_iff
    -- The field name and the encoded block parameter.
    (what : String) (p : BlockParam) :
    -- Tags, hashes, and numbers outside `[2^252, 2^256)` round-trip unchanged.
    blockNumberOrTagOrHash what (blockParamJson p) = .ok p ↔
      ∀ n, p = .number n → n < 2 ^ 252 ∨ 2 ^ 256 ≤ n := by
  constructor
  · intro hread n hp
    subst hp
    by_cases hn : n < 2 ^ 252 ∨ 2 ^ 256 ≤ n
    · exact hn
    · exfalso
      obtain ⟨h, hh⟩ := blockNumberOrTagOrHash_number_eq_hash what (n := n) (by omega) (by omega)
      rw [hh] at hread
      cases hread
  · intro hn
    cases p with
    | number n =>
      apply blockNumberOrTagOrHash_number
      cases h : hash32 what (quantityJson n) with
      | error e => rfl
      | ok v =>
        exfalso
        have := (hash32_quantityJson_eq_ok_iff what n).mp ⟨v, h⟩
        have := hn n rfl
        omega
    | tag t => exact blockNumberOrTagOrHash_tag what t
    | hash h c => exact blockNumberOrTagOrHash_hash what h c

end EthLib.Execution.Rpc
