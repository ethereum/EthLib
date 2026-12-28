module

public import EthLib.Base.Proofs.Base64
public import EthLib.Networking.Enr.Record
public import EthLib.Serialization.Proofs.Rlp.Codec
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.ListChain

/-!
# Proofs: the decoder of node records

Every record that the decoder accepts came from its own encoding.

So a record has one accepted encoding.

The same holds for its text form.
-/

@[expose] public section

namespace EthLib.Networking.Enr

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## Rejections -/

/-- The decoder rejects more than 300 bytes. -/
theorem decode_tooLarge (bytes : ByteArray) (h : MAX_RECORD_SIZE < bytes.size) :
    decode bytes = .error (.tooLarge bytes.size) := by
  simp only [decode, h, ↓reduceIte]
  rfl

/-- Every record that the decoder accepts came from at most 300 bytes. -/
theorem size_le_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    bytes.size ≤ MAX_RECORD_SIZE := by
  apply Nat.le_of_not_lt
  intro hlt
  rw [decode_tooLarge bytes hlt] at h
  cases h

/-- The check of the keys succeeds exactly when each key comes before the next. -/
theorem checkKeys_eq_ok_iff (pairs : List (ByteArray × Item)) :
    checkKeys pairs = .ok () ↔ isChain (fun p q => decide (keyLt p.1 q.1)) pairs = true := by
  rw [← findChainBreak?_eq_none_iff]
  unfold checkKeys
  split
  · split <;> simp_all [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]
  · simp_all [pure, Except.pure]

/-- The check of the keys fails exactly at the first pair out of order. -/
theorem checkKeys_eq_error_iff (pairs : List (ByteArray × Item)) (e : EnrError) :
    checkKeys pairs = .error e ↔ ∃ i p q,
      -- The search finds the first pair of keys out of order.
      findChainBreak? (fun p q => decide (keyLt p.1 q.1)) pairs = some (i, p, q) ∧
      -- A repeated key when the two keys are equal, and the two keys out of order otherwise.
      e = if p.1 = q.1 then .repeatedKey q.1 else .unsortedKeys p.1 q.1 := by
  unfold checkKeys
  constructor
  · intro h
    split at h
    · rename_i found
      refine ⟨_, _, _, found, ?_⟩
      split at h <;> rename_i same <;> cases h <;> simp [same]
    · cases h
  · rintro ⟨i, p, q, found, rfl⟩
    simp only [found]
    split <;> rfl

/-- Keys whose check succeeds strictly increase, each before every later one. -/
theorem pairwise_of_checkKeys (pairs : List (ByteArray × Item)) (h : checkKeys pairs = .ok ()) :
    pairs.Pairwise (fun p q => keyLt p.1 q.1) :=
  (isChain_decide_iff_pairwise (R := fun (p q : ByteArray × Item) => keyLt p.1 q.1)
    fun _ _ _ => List.lt_trans).mp ((checkKeys_eq_ok_iff pairs).mp h)

/-- Strictly increasing keys pass the check. -/
theorem checkKeys_of_pairwise (pairs : List (ByteArray × Item))
    (h : pairs.Pairwise (fun p q => keyLt p.1 q.1)) : checkKeys pairs = .ok () :=
  (checkKeys_eq_ok_iff pairs).mpr (isChain_decide_of_pairwise h)

/-- A decoded record passed both checks on its pairs: the order of the keys, and the key `id`. -/
theorem checks_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    checkKeys r.pairs = .ok () ∧ r.pairs.any (·.1 = KEY_ID) = true := by
  unfold decode at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i pairs _
    split at h
    · cases h
    rename_i hk
    split at h
    · -- The record has the key `id`, and its keys passed the check.
      rename_i hid
      cases h
      exact ⟨by cases hc : checkKeys pairs <;> simp_all, hid⟩
    · cases h
  all_goals cases h

/-- The keys of a decoded record strictly increase: they are sorted, and no key repeats. -/
theorem pairwise_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    r.pairs.Pairwise (fun p q => keyLt p.1 q.1) :=
  pairwise_of_checkKeys r.pairs (checks_of_decode h).1

/-- A decoded record has the key `id`. -/
theorem has_id_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    ∃ value, (KEY_ID, value) ∈ r.pairs := by
  obtain ⟨⟨key, value⟩, hmem, hkey⟩ := List.any_eq_true.mp (checks_of_decode h).2
  simp only [decide_eq_true_eq] at hkey
  exact ⟨value, hkey ▸ hmem⟩

/-- No key repeats in a decoded record. -/
theorem keys_nodup_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    (r.pairs.map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  -- A key never comes before itself.
  refine (pairwise_of_decode h).imp fun {a b} hlt heq => ?_
  rw [heq] at hlt
  exact List.lt_irrefl _ hlt

/-! ## Round trip -/

/-- The pairs read back from their items. -/
theorem readPairs_flatten :
    (pairs : List (ByteArray × Item)) → readPairs (flatten pairs) = .ok pairs
  | [] => rfl
  | (key, value) :: rest => by
    simp only [flatten, readPairs, readPairs_flatten rest, bind, Except.bind, pure, Except.pure]

/-- The pairs have the key `id` exactly when one of their keys is `id`. -/
theorem any_id_iff (pairs : List (ByteArray × Item)) :
    pairs.any (·.1 = KEY_ID) = true ↔ ∃ value, (KEY_ID, value) ∈ pairs := by
  simp only [List.any_eq_true, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨key, value, hmem, rfl⟩
    exact ⟨value, hmem⟩
  · rintro ⟨value, hmem⟩
    exact ⟨KEY_ID, value, hmem, rfl⟩

/-- On a record that fits and has increasing keys, only the key `id` decides the answer. -/
theorem decode_of_encode (r : Enr) (bytes : ByteArray) (he : r.encode = .ok bytes)
    (hs : bytes.size ≤ MAX_RECORD_SIZE) (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1)) :
    decode bytes = if r.pairs.any (·.1 = KEY_ID) then .ok r else .error .missingId := by
  unfold Enr.encode at he
  unfold decode
  simp only [Nat.not_lt.mpr hs, ↓reduceIte, Serialization.Rlp.decode_encode _ _ he,
    Except.mapError, LawfulCodec.ofItem_toItem, readPairs_flatten, checkKeys_of_pairwise _ hk, bind,
    Except.bind, pure, Except.pure]
  split <;> rfl

/-- The decoder undoes the encoder on a record that fits, has increasing keys and has `id`. -/
theorem decode_encode (r : Enr) (bytes : ByteArray) (he : r.encode = .ok bytes)
    (hs : bytes.size ≤ MAX_RECORD_SIZE) (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1))
    (hid : ∃ value, (KEY_ID, value) ∈ r.pairs) :
    decode bytes = .ok r := by
  rw [decode_of_encode r bytes he hs hk, ite_eq_left ((any_id_iff r.pairs).mpr hid)]

/-- The decoder rejects a record without the key `id`, even if it fits and its keys increase. -/
theorem decode_missingId (r : Enr) (bytes : ByteArray) (he : r.encode = .ok bytes)
    (hs : bytes.size ≤ MAX_RECORD_SIZE) (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1))
    (hid : ∀ value, (KEY_ID, value) ∉ r.pairs) :
    decode bytes = .error .missingId := by
  have hany : r.pairs.any (·.1 = KEY_ID) = false := by
    cases hc : r.pairs.any (·.1 = KEY_ID)
    · rfl
    · obtain ⟨value, hmem⟩ := (any_id_iff r.pairs).mp hc
      exact absurd hmem (hid value)
  rw [decode_of_encode r bytes he hs hk, hany]
  rfl

/-- The text form reads back as the record. -/
theorem fromText_toText (r : Enr) (text : String) (bytes : ByteArray) (he : r.encode = .ok bytes)
    (ht : r.toText = .ok text) (hs : bytes.size ≤ MAX_RECORD_SIZE)
    (hk : r.pairs.Pairwise (fun p q => keyLt p.1 q.1)) (hid : ∃ value, (KEY_ID, value) ∈ r.pairs) :
    fromText text = .ok r := by
  simp only [Enr.toText, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
  subst ht
  unfold fromText
  simp only [String.toList_append, String.toList_ofList, TEXT_PREFIX, List.cons_append,
    List.nil_append, Base64.encode, Base64.decodeList_encodeList, Except.mapError, bind,
    Except.bind]
  simpa using decode_encode r bytes he hs hk hid

/-! ## Canonical encodings -/

/-- Items that read as pairs are the items of those pairs. -/
theorem flatten_of_readPairs :
    (items : List Item) → {pairs : List (ByteArray × Item)} → readPairs items = .ok pairs →
      flatten pairs = items
  | [], _, h => by
    simp only [readPairs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | .bytes key :: value :: rest, pairs, h => by
    cases hr : readPairs rest with
    | error e => simp [readPairs, hr, bind, Except.bind] at h
    | ok ps =>
      simp only [readPairs, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp [flatten, flatten_of_readPairs rest hr]
  | .list _ :: _ :: _, _, h => by
    simp [readPairs, throw, throwThe, MonadExceptOf.throw] at h
  | [_], _, h => by
    simp [readPairs, throw, throwThe, MonadExceptOf.throw] at h

/-- Bytes that decode to a record are the encoding of that record. -/
theorem encode_of_decode {bytes : ByteArray} {r : Enr} (h : decode bytes = .ok r) :
    r.encode = .ok bytes := by
  unfold decode at h
  by_cases hsize : MAX_RECORD_SIZE < bytes.size
  · simp [hsize, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  cases hd : Serialization.Rlp.decode bytes with
  | error e => simp [hsize, hd, Except.mapError, bind, Except.bind] at h
  | ok item =>
    simp only [hsize, hd, ↓reduceIte, Except.mapError, bind, Except.bind] at h
    split at h
    · rename_i signature seqItem rest
      -- Each read succeeded, and each one is inverted by the encoder.
      cases hseq : (Codec.ofItem seqItem : Except RlpError UInt64) with
      | error e => simp [hseq] at h
      | ok seq =>
        cases hp : readPairs rest with
        | error e => simp [hseq, hp] at h
        | ok pairs =>
          cases hc : checkKeys pairs with
          | error e => simp [hseq, hp, hc] at h
          | ok u =>
            by_cases hid : pairs.any (·.1 = KEY_ID) = true
            · simp only [hseq, hp, hc, hid, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
              subst h
              rw [Enr.encode, LawfulCodec.toItem_of_ofItem hseq, flatten_of_readPairs rest hp]
              exact Serialization.Rlp.encode_decode bytes _ hd
            · simp [hseq, hp, hc, hid, throw, throwThe, MonadExceptOf.throw] at h
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Bytes decode to a record exactly when they are its encoding and the record passes the checks.

The checks are the size of at most 300 bytes, keys that strictly increase, and the key `id`. -/
theorem decode_eq_ok_iff (bytes : ByteArray) (r : Enr) :
    decode bytes = .ok r ↔ r.encode = .ok bytes ∧ bytes.size ≤ MAX_RECORD_SIZE ∧
      r.pairs.Pairwise (fun p q => keyLt p.1 q.1) ∧ ∃ value, (KEY_ID, value) ∈ r.pairs :=
  ⟨fun h => ⟨encode_of_decode h, size_le_of_decode h, pairwise_of_decode h, has_id_of_decode h⟩,
    fun ⟨he, hs, hk, hid⟩ => decode_encode r bytes he hs hk hid⟩

/-- A text that reads as a record is the text form of that record. -/
theorem toText_of_fromText {text : String} {r : Enr} (h : fromText text = .ok r) :
    r.toText = .ok text := by
  unfold fromText at h
  split at h
  · rename_i rest htext
    cases hb : Base64.decodeList TEXT_PREFIX.length rest with
    | error e => simp [hb, Except.mapError, bind, Except.bind] at h
    | ok bytes =>
      simp only [hb, Except.mapError, bind, Except.bind] at h
      -- The bytes are the encoding of the record, and the characters are the base64 of the bytes.
      have hl := Base64.encodeList_decodeList rest bytes hb
      simp only [Enr.toText, encode_of_decode h, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq]
      apply String.toList_injective
      simp [Base64.encode, TEXT_PREFIX, hl, htext]
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Text length bounds -/

/-- The text form of a record has the prefix length plus the unpadded Base64 length of its bytes. -/
theorem length_toText {r : Enr} {text : String} {bytes : ByteArray}
    -- The record encodes to these bytes.
    (he : r.encode = .ok bytes)
    -- The text form of the record is this string.
    (ht : r.toText = .ok text) :
    -- The text length is the prefix length plus the unpadded Base64 length of the encoding.
    text.length = TEXT_PREFIX.length + (4 * bytes.size + 2) / 3 := by
  simp only [Enr.toText, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
  rw [← ht]
  simp only [String.length_append, String.length_ofList, Base64.encode,
    Base64.length_encodeList, Array.length_toList]
  rfl

/-- Every accepted node record text has at most 404 characters.

EIP-778 caps the RLP encoding at 300 bytes, giving at most 404 characters with the prefix. -/
theorem length_le_of_fromText {text : String} {r : Enr}
    -- The text reads as a node record.
    (accepted : fromText text = .ok r) :
    -- The text has at most 404 characters.
    text.length ≤ 404 := by
  have ht := toText_of_fromText accepted
  unfold fromText at accepted
  split at accepted
  · rename_i rest _
    cases hb : Base64.decodeList TEXT_PREFIX.length rest with
    | error _ => simp [hb, Except.mapError, bind, Except.bind] at accepted
    | ok bytes =>
      simp only [hb, Except.mapError, bind, Except.bind] at accepted
      have he := encode_of_decode accepted
      have hs := size_le_of_decode accepted
      have hlen := length_toText he ht
      unfold MAX_RECORD_SIZE at hs
      unfold TEXT_PREFIX at hlen
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  · simp [throw, throwThe, MonadExceptOf.throw] at accepted

/-- An accepted node record text reaches 404 characters exactly when its encoding has 300 bytes. -/
theorem length_eq_404_iff_of_fromText {text : String} {r : Enr} {bytes : ByteArray}
    -- The text reads as a node record.
    (accepted : fromText text = .ok r)
    -- The record encodes to these bytes.
    (he : r.encode = .ok bytes) :
    -- The text has 404 characters exactly when the encoding has 300 bytes.
    text.length = 404 ↔ bytes.size = MAX_RECORD_SIZE := by
  have hlen := length_toText he (toText_of_fromText accepted)
  unfold TEXT_PREFIX at hlen
  unfold MAX_RECORD_SIZE
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- A witness record whose RLP encoding has exactly 300 bytes. -/
private def boundaryRecord : Enr :=
  { signature := ByteArray.mk (Array.replicate 287 0)
    seq := 0
    pairs := [(KEY_ID, .bytes (ByteArray.mk #[0x76, 0x34]))] }

/-- The RLP encoding of the 300-byte witness record. -/
private def boundaryBytes : ByteArray :=
  (boundaryRecord.encode.toOption).getD .empty

/-- The 300-byte witness record encodes to its precomputed bytes. -/
private theorem boundaryRecord_encode : boundaryRecord.encode = .ok boundaryBytes := by
  have some_ : boundaryRecord.encode.toOption.isSome = true := by decide +kernel
  unfold boundaryBytes
  cases he : boundaryRecord.encode with
  | error _ => rw [he] at some_; cases some_
  | ok _ => rfl

/-- The 300-byte witness encoding has size 300. -/
private theorem boundaryBytes_size : boundaryBytes.size = MAX_RECORD_SIZE := by decide +kernel

/-- There exists an accepted node record text of 404 characters. -/
theorem exists_fromText_length_404 :
    ∃ text r, fromText text = .ok r ∧ text.length = 404 := by
  have ht : boundaryRecord.toText =
      .ok (String.ofList TEXT_PREFIX ++ Base64.encode boundaryBytes) := by
    simp [Enr.toText, boundaryRecord_encode, bind, Except.bind, pure, Except.pure]
  have hk : boundaryRecord.pairs.Pairwise (fun p q => keyLt p.1 q.1) :=
    List.pairwise_singleton _ _
  have hid : ∃ value, (KEY_ID, value) ∈ boundaryRecord.pairs :=
    ⟨.bytes (ByteArray.mk #[0x76, 0x34]), List.mem_singleton.mpr rfl⟩
  have hfrom := fromText_toText boundaryRecord _ boundaryBytes boundaryRecord_encode ht
    (Nat.le_of_eq boundaryBytes_size) hk hid
  have hlen := (length_eq_404_iff_of_fromText hfrom boundaryRecord_encode).mpr boundaryBytes_size
  exact ⟨_, boundaryRecord, hfrom, hlen⟩

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem EnrError.code_injective (e₁ e₂ : EnrError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EnrError.code

end EthLib.Networking.Enr
