module

public import EthLib.Base.Proofs.Base64
public import EthLib.Networking.Enr.Record
public import EthLib.Serialization.Proofs.Rlp.Codec
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.ListChain
import EthLib.Serialization.Proofs.Rlp.Bound

/-!
# Proofs: the decoder of node records

Every record that the decoder accepts came from its own encoding.

So a record has one accepted encoding.

The same holds for its text form, which has at most 404 characters.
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

/-- A text that reads as a record is `enr:`, then the base64 of bytes that decode to the record. -/
private theorem decode_of_fromText {text : String} {r : Enr}
    -- The text reads as a record.
    (h : fromText text = .ok r) :
    -- Some bytes decode to the record, and the text is `enr:`, then their base64.
    ∃ bytes, decode bytes = .ok r ∧ text = String.ofList TEXT_PREFIX ++ Base64.encode bytes := by
  unfold fromText at h
  split at h
  · rename_i rest htext
    cases hb : Base64.decodeList TEXT_PREFIX.length rest with
    | error e => simp [hb, Except.mapError, bind, Except.bind] at h
    | ok bytes =>
      simp only [hb, Except.mapError, bind, Except.bind] at h
      -- The characters are the base64 of the bytes.
      have hl := Base64.encodeList_decodeList rest bytes hb
      refine ⟨_, h, String.toList_injective ?_⟩
      simp [Base64.encode, TEXT_PREFIX, hl, htext]
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- A text that reads as a record is the text form of that record. -/
theorem toText_of_fromText {text : String} {r : Enr} (h : fromText text = .ok r) :
    r.toText = .ok text := by
  obtain ⟨bytes, hd, rfl⟩ := decode_of_fromText h
  simp [Enr.toText, encode_of_decode hd, bind, Except.bind, pure, Except.pure]

/-! ## Text length -/

/-- The text of a record has the 4 characters of `enr:`, then 4 per 3 encoded bytes, rounded up.

Unpadded base64 writes 6 bits per character. -/
theorem length_toText {r : Enr} {text : String} {bytes : ByteArray}
    -- The record encodes to these bytes.
    (he : r.encode = .ok bytes)
    -- The text form of the record is this string.
    (ht : r.toText = .ok text) :
    -- The text length is the prefix length plus the unpadded base64 length of the encoding.
    text.length = TEXT_PREFIX.length + (4 * bytes.size + 2) / 3 := by
  simp only [Enr.toText, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
  rw [← ht]
  simp only [String.length_append, String.length_ofList, Base64.encode,
    Base64.length_encodeList, Array.length_toList]
  rfl

/-- Every text that reads as a record has at most 404 characters.

An encoding of at most 300 bytes ([EIP-778, §RLP Encoding][rlp]) gives `4 + (4 * 300 + 2) / 3`.

The 4 is `enr:`, and unpadded base64 ([EIP-778, §Text Encoding][text]) writes the rest.

[rlp]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md#rlp-encoding
[text]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-778.md#text-encoding -/
theorem length_le_of_fromText {text : String} {r : Enr}
    -- The text reads as a record.
    (accepted : fromText text = .ok r) :
    -- The text has at most 404 characters.
    text.length ≤ 404 := by
  -- The decoder reads base64 only without padding, the form that EIP-778 recommends.
  obtain ⟨bytes, hd, -⟩ := decode_of_fromText accepted
  have hlen := length_toText (encode_of_decode hd) (toText_of_fromText accepted)
  have hs := size_le_of_decode hd
  simp only [TEXT_PREFIX, MAX_RECORD_SIZE, List.length_cons, List.length_nil] at hlen hs
  omega

/-- A record of 300 bytes: a signature of 287 bytes, the sequence number 0 and the pair `id = v4`.

Its list payload has 297 bytes: 290 for the signature, 1 for `seq = 0`, 3 each for `id` and `v4`.

A prefix of 3 bytes brings the record to 300. -/
private def boundaryRecord : Enr :=
  { signature := ByteArray.mk (Array.replicate 287 0)
    seq := 0
    pairs := [(KEY_ID, .bytes (ByteArray.mk #[0x76, 0x34]))] }

/-- That record encodes to exactly 300 bytes, the largest size that the decoder accepts. -/
private theorem boundaryRecord_encode :
    -- The record encodes, and its encoding has 300 bytes.
    ∃ bytes, boundaryRecord.encode = .ok bytes ∧ bytes.size = MAX_RECORD_SIZE := by
  have hsig : boundaryRecord.signature.size = 287 := by simp [boundaryRecord, ByteArray.size]
  have hlow : isSingleLowByte boundaryRecord.signature = false := by
    unfold isSingleLowByte
    simp [hsig]
  unfold Enr.encode
  -- The record encodes: no payload comes near the `2^64` bytes at which the encoder fails.
  obtain ⟨e, he⟩ := encode_exists_ok_of_size_bound
    (.list (.bytes boundaryRecord.signature :: Codec.toItem boundaryRecord.seq ::
      flatten boundaryRecord.pairs)) (by
      simp only [Item.leafByteCount, Item.leafByteCountList, Item.nodeCount,
        Item.nodeCountList, hsig]
      simp only [boundaryRecord, flatten, Item.leafByteCount, Item.leafByteCountList,
        Item.nodeCount, Item.nodeCountList]
      decide)
  refine ⟨e, he, ?_⟩
  -- The encoding is a list prefix, then the encodings of the four items.
  obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := encode_list_ok _ e he
  obtain ⟨e1, t1, h1, hj1, rfl⟩ := joinEncodings_cons_ok _ _ _ hJoin
  obtain ⟨e2, t2, h2, hj2, rfl⟩ := joinEncodings_cons_ok _ _ _ hj1
  obtain ⟨e3, t3, h3, hj3, rfl⟩ := joinEncodings_cons_ok _ _ _ hj2
  obtain ⟨e4, t4, h4, hj4, rfl⟩ := joinEncodings_cons_ok _ _ _ hj3
  have s1 := encode_bytes_size _ _ h1
  rw [hlow, hsig] at s1
  have s2 := encode_bytes_size _ _ h2
  have s3 := encode_bytes_size _ _ h3
  have s4 := encode_bytes_size _ _ h4
  simp only [boundaryRecord, flatten, joinEncodings, Except.ok.injEq] at hj4 s2 s3 s4
  subst hj4
  have sp := lengthPrefix_size _ _ _ hPre
  simp only [ByteArray.size_append] at sp ⊢
  -- The signature takes 3 bytes of prefix, the sequence number 1, and `id` and `v4` 3 each.
  have v1 : e1.size = 290 := by rw [s1]; rfl
  have v2 : e2.size = 1 := by rw [s2]; rfl
  have v3 : e3.size = 3 := by rw [s3]; rfl
  have v4 : e4.size = 3 := by rw [s4]; rfl
  rw [v1, v2, v3, v4] at sp ⊢
  rw [sp]
  rfl

/-- Some text that reads as a record has exactly 404 characters, so the bound of 404 is reached.

The decoder checks no signature, so an all-zero one of 287 bytes is enough. -/
theorem exists_fromText_length_404 :
    ∃ text r, fromText text = .ok r ∧ text.length = 404 := by
  obtain ⟨bytes, he, hs⟩ := boundaryRecord_encode
  have ht : boundaryRecord.toText = .ok (String.ofList TEXT_PREFIX ++ Base64.encode bytes) := by
    simp [Enr.toText, he, bind, Except.bind, pure, Except.pure]
  -- The record has one pair, with the key `id`.
  have hk : boundaryRecord.pairs.Pairwise (fun p q => keyLt p.1 q.1) :=
    List.pairwise_singleton _ _
  have hid : ∃ value, (KEY_ID, value) ∈ boundaryRecord.pairs :=
    ⟨.bytes (ByteArray.mk #[0x76, 0x34]), List.mem_singleton.mpr rfl⟩
  refine ⟨_, boundaryRecord,
    fromText_toText boundaryRecord _ bytes he ht (Nat.le_of_eq hs) hk hid, ?_⟩
  rw [length_toText he ht, hs]
  rfl

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem EnrError.code_injective (e₁ e₂ : EnrError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EnrError.code

end EthLib.Networking.Enr
