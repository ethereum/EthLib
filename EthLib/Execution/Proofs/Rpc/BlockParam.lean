module

public import EthLib.Execution.Rpc.BlockParam
public import EthLib.Serialization.Proofs.JsonRpc
import EthLib.Base.Proofs.ByteOrder
import EthLib.Execution.Proofs.Rpc.Base

/-!
# Proofs: the block parameter

Each reader of a block parameter reads back what the writer writes, except some numbers below.

A tag, and a hash in the object of EIP-1898, read back.

A number reads back exactly when it lies outside `[2^252, 2^256)`.

In that range it has 64 hex digits and reads as a hash, as the official fixtures read it.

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

/-- A number has 64 hex digits exactly when it lies in `[2^252, 2^256)`. -/
private theorem length_toDigits_eq_64_iff {n : Nat} :
    (Nat.toDigits 16 n).length = 64 ↔ 2 ^ 252 ≤ n ∧ n < 2 ^ 256 := by
  have h63 : (16 : Nat) ^ 63 = 2 ^ 252 := by decide
  have h64 : (16 : Nat) ^ 64 = 2 ^ 256 := by decide
  have le63 := Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 63) (by omega) (by omega)
  have le64 := Nat.length_toDigits_le_iff (b := 16) (n := n) (k := 64) (by omega) (by omega)
  omega

/-- Two hex digits, the high one first, are the digits of the byte that they write. -/
private theorem byteHexDigits_digitChar {d e : Nat} (hd : d < 16) (he : e < 16) :
    byteHexDigits (16 * d + e).toUInt8 = [Nat.digitChar d, Nat.digitChar e] := by
  have hb : (16 * d + e).toUInt8.toNat = 16 * d + e := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  rw [digitChar_eq_hexDigitChar d hd, digitChar_eq_hexDigitChar e he]
  simp only [byteHexDigits, hb]
  congr <;> omega

/-- An even number of hex digits are the digits of some bytes, two per byte. -/
private theorem exists_flatMap_byteHexDigits :
    ∀ (cs : List Char), (∀ c ∈ cs, ∃ d, d < 16 ∧ c = Nat.digitChar d) → cs.length % 2 = 0 →
      ∃ bytes : List UInt8, cs = bytes.flatMap byteHexDigits
  | [], _, _ => ⟨[], rfl⟩
  | [_], _, hlen => by simp at hlen
  | c1 :: c2 :: rest, hall, hlen => by
    obtain ⟨d, hd, rfl⟩ := hall c1 (by simp)
    obtain ⟨e, he, rfl⟩ := hall c2 (by simp)
    obtain ⟨bytes, hbytes⟩ := exists_flatMap_byteHexDigits rest
      (fun c hc => hall c (by simp [hc])) (by simp only [List.length_cons] at hlen; omega)
    refine ⟨(16 * d + e).toUInt8 :: bytes, ?_⟩
    rw [List.flatMap_cons, byteHexDigits_digitChar hd he, hbytes]
    rfl

/-- Bytes whose hex digits are those of a number write that number, the high byte first. -/
private theorem ofBE_of_toDigits_eq {n : Nat} {bytes : List UInt8}
    (h : Nat.toDigits 16 n = bytes.flatMap byteHexDigits) : ByteOrder.ofBE bytes = n := by
  have hv := (toDigits_hex n).2.1
  simp only [digitValue] at hv
  rw [h, foldl_byteHexDigits] at hv
  rw [ByteOrder.ofBE_eq_foldl]
  exact hv

/-- The text of a number reads as a hash exactly when its digits are those of the hash. -/
private theorem hash32_quantityJson_eq_ok_iff_digits {what : String} {n : Nat} {h : Hash32} :
    hash32 what (quantityJson n) = .ok h ↔
      Nat.toDigits 16 n = h.toList.flatMap byteHexDigits := by
  unfold hash32
  rw [fixedBytes_false_eq_ok_iff]
  unfold quantityJson
  constructor
  · intro hv
    have hv := congrArg String.toList (Lean.Json.str.inj hv)
    rw [String.toList_append, toList_hexString] at hv
    simp only [String.toList_ofList] at hv
    exact List.append_cancel_left (as := ['0', 'x']) hv
  · intro hv
    congr 1
    apply String.toList_inj.mp
    rw [String.toList_append, toList_hexString]
    simp only [String.toList_ofList, hv]
    rfl

/-- The text of a number reads as a hash exactly when it lies in `[2^252, 2^256)`. -/
theorem hash32_quantityJson_eq_ok_iff
    -- The field name, the number and the hash are any.
    {what : String} {n : Nat} {h : Hash32} :
    -- The text of the number reads as the hash exactly when the next two lines hold.
    hash32 what (quantityJson n) = .ok h ↔
      -- The hash is the 32 big-endian bytes of the number.
      h = ByteOrder.toBE 32 n ∧
      -- The number has 64 hex digits.
      2 ^ 252 ≤ n ∧ n < 2 ^ 256 := by
  rw [hash32_quantityJson_eq_ok_iff_digits]
  constructor
  · intro hd
    have hlen : (Nat.toDigits 16 n).length = 64 := by
      rw [hd, length_flatMap_byteHexDigits]
      simp
    refine ⟨?_, length_toDigits_eq_64_iff.mp hlen⟩
    rw [← ofBE_of_toDigits_eq hd, ByteOrder.toBE_ofBE]
  · rintro ⟨rfl, range⟩
    have hlen := length_toDigits_eq_64_iff.mpr range
    obtain ⟨bytes, hb⟩ := exists_flatMap_byteHexDigits _ (toDigits_hex n).1 (by omega)
    have hsize : bytes.length = 32 := by
      have := congrArg List.length hb
      rw [length_flatMap_byteHexDigits] at this
      omega
    have hv : (ByteOrder.toBE 32 n).toList = bytes := by
      rw [← ofBE_of_toDigits_eq hb]
      exact ByteOrder.toList_toBE_ofBE_of_length hsize
    rw [hv]
    exact hb

/-- The text of a number below `2^252` has fewer than 64 digits, so it is no hash. -/
theorem hash32_quantityJson_of_lt (what : String) {n : Nat} (hn : n < 2 ^ 252) :
    (hash32 what (quantityJson n)).toOption = none := by
  cases h : hash32 what (quantityJson n) with
  | error e => rfl
  | ok v => exact absurd (hash32_quantityJson_eq_ok_iff.mp h).2.1 (by omega)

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

/-- A number in `[2^252, 2^256)` reads as the hash whose bytes are the number, without the flag. -/
theorem blockNumberOrTagOrHash_number_eq_hash
    -- The field name and the number are any.
    (what : String) {n : Nat}
    -- The number has 64 hex digits.
    (lo : 2 ^ 252 ≤ n) (hi : n < 2 ^ 256) :
    -- The number reads as the hash whose 32 bytes are the number, big-endian, without the flag.
    blockNumberOrTagOrHash what (blockParamJson (.number n)) =
      .ok (.hash (ByteOrder.toBE 32 n) false) := by
  unfold blockNumberOrTagOrHash
  rw [blockParamJson, hash32_quantityJson_eq_ok_iff.mpr ⟨rfl, lo, hi⟩]
  rfl

/-- A block parameter reads back exactly when it is not a number in `[2^252, 2^256)`. -/
theorem blockNumberOrTagOrHash_blockParamJson_eq_ok_iff
    -- The field name and the block parameter are any.
    (what : String) (p : BlockParam) :
    -- The parameter reads back exactly when, if it is a number, that number lies outside the range.
    blockNumberOrTagOrHash what (blockParamJson p) = .ok p ↔
      ∀ n, p = .number n → n < 2 ^ 252 ∨ 2 ^ 256 ≤ n := by
  constructor
  · rintro hread n rfl
    by_cases hn : n < 2 ^ 252 ∨ 2 ^ 256 ≤ n
    · exact hn
    · rw [blockNumberOrTagOrHash_number_eq_hash what (by omega) (by omega)] at hread
      cases hread
  · intro hn
    cases p with
    | number n =>
      apply blockNumberOrTagOrHash_number
      cases h : hash32 what (quantityJson n) with
      | error e => rfl
      | ok v =>
        have := (hash32_quantityJson_eq_ok_iff.mp h).2
        have := hn n rfl
        omega
    | tag t => exact blockNumberOrTagOrHash_tag what t
    | hash h c => exact blockNumberOrTagOrHash_hash what h c

end EthLib.Execution.Rpc
