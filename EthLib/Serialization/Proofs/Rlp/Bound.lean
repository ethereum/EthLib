module

public import EthLib.Serialization.Proofs.Rlp.Encode

/-!
# Proofs: when RLP encoding fails, and how long an encoding is

The Yellow Paper gives no encoding to a payload of `2^64` bytes or more.

The encoding fails exactly where the Yellow Paper gives no encoding, at some node of the tree.

This module also bounds the number of bytes of an encoding, from above and from below.
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

/-- Every length below `2^64` has a prefix. -/
theorem lengthPrefix_ok (kind : PayloadKind) (length : Nat) (h : length < 2 ^ 64) :
    ∃ pre, lengthPrefix kind length = .ok pre := by
  unfold lengthPrefix
  by_cases hShort : length < 56
  · exact ⟨_, by rw [ite_eq_left hShort]⟩
  · rw [ite_eq_right hShort, ite_eq_left h]
    exact ⟨_, rfl⟩

/-- A prefix that exists has at most 9 bytes, and 1 byte when the length is below 56. -/
theorem lengthPrefix_size_le (kind : PayloadKind) (length : Nat) (pre : ByteArray)
    (h : lengthPrefix kind length = .ok pre) :
    pre.size ≤ 9 ∧ (length < 56 → pre.size = 1) := by
  unfold lengthPrefix at h
  by_cases hShort : length < 56
  · rw [ite_eq_left hShort] at h
    cases h
    exact ⟨by simp [ByteArray.size], fun _ => by simp [ByteArray.size]⟩
  · rw [ite_eq_right hShort] at h
    by_cases hLong : length < 2 ^ 64
    · rw [ite_eq_left hLong] at h
      cases h
      have := bigEndian_size_le length 8 (by simpa using hLong)
      refine ⟨?_, fun hs => absurd hs hShort⟩
      simp only [ByteArray.size_append]
      have h1 : ∀ b : UInt8, (ByteArray.mk #[b]).size = 1 := fun _ => rfl
      rw [h1]
      omega
    · rw [ite_eq_right hLong] at h
      cases h

/-- A prefix that exists has 1 byte when the length is below 56, else 1 more than `BE(length)`. -/
theorem lengthPrefix_size (kind : PayloadKind) (length : Nat) (pre : ByteArray)
    (h : lengthPrefix kind length = .ok pre) :
    pre.size = if length < 56 then 1 else 1 + Base.ByteOrder.byteLength length := by
  unfold lengthPrefix at h
  by_cases hShort : length < 56
  · rw [ite_eq_left hShort] at h
    cases h
    rw [ite_eq_left hShort]
    rfl
  · rw [ite_eq_right hShort] at h
    by_cases hLong : length < 2 ^ 64
    · rw [ite_eq_left hLong] at h
      cases h
      rw [ite_eq_right hShort, ByteArray.size_append, ← size_bigEndian]
      rfl
    · rw [ite_eq_right hLong] at h
      cases h

/-- A byte string encodes to 1 byte when it is a single byte below `0x80`.

Otherwise it encodes to its prefix and itself: 1 more byte below 56, else 1 more than `BE(size)`. -/
theorem encode_bytes_size (data e : ByteArray) (h : encode (.bytes data) = .ok e) :
    e.size = if isSingleLowByte data then 1
      else (if data.size < 56 then 1 else 1 + Base.ByteOrder.byteLength data.size) + data.size := by
  rw [encode] at h
  rcases encodeBytes_ok data e h with ⟨hSingle, rfl⟩ | ⟨hSingle, pre, hPre, rfl⟩
  · rw [ite_eq_left hSingle]
    unfold isSingleLowByte at hSingle
    split at hSingle
    · omega
    · cases hSingle
  · rw [ite_eq_right (by simp [hSingle]), ByteArray.size_append, lengthPrefix_size _ _ _ hPre]

/-- A byte string encodes to at most 9 more bytes, and at most 1 more when it has under 56. -/
theorem encode_bytes_size_le (data e : ByteArray) (h : encode (.bytes data) = .ok e) :
    e.size ≤ data.size + 9 ∧ (data.size < 56 → e.size ≤ data.size + 1) := by
  rw [encode] at h
  rcases encodeBytes_ok data e h with ⟨-, rfl⟩ | ⟨-, pre, hPre, rfl⟩
  · exact ⟨by omega, fun _ => by omega⟩
  · obtain ⟨h9, h1⟩ := lengthPrefix_size_le _ _ _ hPre
    refine ⟨by simp only [ByteArray.size_append]; omega, fun hs => ?_⟩
    have := h1 hs
    simp only [ByteArray.size_append]; omega

/-- The encodings of items that are each at most `c` bytes join to at most `c` bytes per item. -/
theorem joinEncodings_size_le (c : Nat) :
    (items : List Item) → (payload : ByteArray) →
    (∀ i ∈ items, ∀ e, encode i = .ok e → e.size ≤ c) →
    joinEncodings items = .ok payload → payload.size ≤ c * items.length
  | [], payload, _, h => by
    simp [joinEncodings] at h
    subst h
    simp [ByteArray.size]
  | x :: xs, payload, hc, h => by
    obtain ⟨head, tail, hHead, hTail, rfl⟩ := joinEncodings_cons_ok x xs payload h
    have h1 := hc x (by simp) head hHead
    have h2 := joinEncodings_size_le c xs tail
      (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hTail
    simp only [ByteArray.size_append, List.length_cons]
    rw [Nat.mul_succ]; omega

/-- When every item encodes, joining their encodings succeeds. -/
theorem joinEncodings_ok :
    (items : List Item) → (∀ i ∈ items, ∃ e, encode i = .ok e) →
    ∃ payload, joinEncodings items = .ok payload
  | [], _ => ⟨.empty, rfl⟩
  | x :: xs, hc => by
    obtain ⟨head, hHead⟩ := hc x (by simp)
    obtain ⟨tail, hTail⟩ := joinEncodings_ok xs (fun i hi => hc i (List.mem_cons_of_mem _ hi))
    exact ⟨head ++ tail, by
      rw [joinEncodings_cons]; simp [hHead, hTail, bind, Except.bind, pure, Except.pure]⟩

/-- The encoding of a list is at most 9 bytes longer than the joined encodings of its items. -/
theorem encode_list_size_le (items : List Item) (payload e : ByteArray)
    (hJoin : joinEncodings items = .ok payload) (h : encode (.list items) = .ok e) :
    e.size ≤ payload.size + 9 := by
  obtain ⟨payload', pre, hJoin', hPre, rfl⟩ := encode_list_ok items e h
  rw [hJoin] at hJoin'
  cases hJoin'
  have := (lengthPrefix_size_le _ _ _ hPre).1
  simp only [ByteArray.size_append]; omega

/-- A list encodes to its prefix and its payload: 1 more byte below 56, else 1 more than `BE(size)`.

The payload is the encodings of its items, one after another. -/
theorem encode_list_size (items : List Item) (payload e : ByteArray)
    (hJoin : joinEncodings items = .ok payload) (h : encode (.list items) = .ok e) :
    e.size = (if payload.size < 56 then 1 else 1 + Base.ByteOrder.byteLength payload.size) +
      payload.size := by
  obtain ⟨payload', pre, hJoin', hPre, rfl⟩ := encode_list_ok items e h
  rw [hJoin] at hJoin'
  cases hJoin'
  rw [ByteArray.size_append, lengthPrefix_size _ _ _ hPre]

/-- A prefix that exists has at least 1 byte. -/
theorem one_le_lengthPrefix_size (kind : PayloadKind) (length : Nat) (pre : ByteArray)
    (h : lengthPrefix kind length = .ok pre) : 1 ≤ pre.size := by
  unfold lengthPrefix at h
  by_cases hShort : length < 56
  · rw [ite_eq_left hShort] at h
    cases h
    simp [ByteArray.size]
  · rw [ite_eq_right hShort] at h
    by_cases hLong : length < 2 ^ 64
    · rw [ite_eq_left hLong] at h
      cases h
      simp only [ByteArray.size_append]
      have h1 : ∀ b : UInt8, (ByteArray.mk #[b]).size = 1 := fun _ => rfl
      rw [h1]
      omega
    · rw [ite_eq_right hLong] at h
      cases h

/-- An encoding that exists has at least 1 byte. -/
theorem one_le_encode_size (x : Item) (e : ByteArray) (h : encode x = .ok e) : 1 ≤ e.size := by
  cases x with
  | bytes data =>
    rw [encode] at h
    rcases encodeBytes_ok data e h with ⟨hSingle, rfl⟩ | ⟨-, pre, hPre, rfl⟩
    -- A single low byte is its own encoding, of 1 byte.
    · unfold isSingleLowByte at hSingle
      split at hSingle
      · omega
      · cases hSingle
    -- Any other byte string takes a prefix of at least 1 byte.
    · have := one_le_lengthPrefix_size _ _ _ hPre
      simp only [ByteArray.size_append]; omega
  | list items =>
    obtain ⟨payload, pre, -, hPre, rfl⟩ := encode_list_ok items e h
    have := one_le_lengthPrefix_size _ _ _ hPre
    simp only [ByteArray.size_append]; omega

/-- The joined encodings of items have at least 1 byte per item.

Each item among them encodes, to at most as many bytes as the whole. -/
theorem joinEncodings_size_ge :
    (items : List Item) → (payload : ByteArray) → joinEncodings items = .ok payload →
    items.length ≤ payload.size ∧
      ∀ x ∈ items, ∃ e, encode x = .ok e ∧ e.size ≤ payload.size
  | [], payload, _ => ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩
  | x :: xs, payload, h => by
    obtain ⟨head, tail, hHead, hTail, rfl⟩ := joinEncodings_cons_ok x xs payload h
    have h1 := one_le_encode_size x head hHead
    obtain ⟨hLen, hMem⟩ := joinEncodings_size_ge xs tail hTail
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [ByteArray.size_append, List.length_cons]; omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨head, hHead, by simp only [ByteArray.size_append]; omega⟩
      · obtain ⟨e, he, hle⟩ := hMem y hy
        exact ⟨e, he, by simp only [ByteArray.size_append]; omega⟩

/-- The encoding of a list has more bytes than the list has items.

Each item of the list encodes, to fewer bytes than the list. -/
theorem encode_list_size_gt (items : List Item) (e : ByteArray)
    (h : encode (.list items) = .ok e) :
    items.length < e.size ∧ ∀ x ∈ items, ∃ ex, encode x = .ok ex ∧ ex.size < e.size := by
  obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := encode_list_ok items e h
  -- The prefix adds at least 1 byte before the joined encodings.
  have hpre := one_le_lengthPrefix_size _ _ _ hPre
  obtain ⟨hLen, hMem⟩ := joinEncodings_size_ge items payload hJoin
  refine ⟨by simp only [ByteArray.size_append]; omega, fun x hx => ?_⟩
  obtain ⟨ex, hex, hle⟩ := hMem x hx
  exact ⟨ex, hex, by simp only [ByteArray.size_append]; omega⟩

/-- The prefix of a length fails only on a length of `2^64` or more. -/
theorem lengthPrefix_error (kind : PayloadKind) (length : Nat) (err : RlpError)
    (h : lengthPrefix kind length = .error err) : err = .payloadTooLong length ∧ 2 ^ 64 ≤ length := by
  by_cases hLong : length < 2 ^ 64
  · obtain ⟨pre, hPre⟩ := lengthPrefix_ok kind length hLong
    rw [hPre] at h
    cases h
  · rw [lengthPrefix_too_long kind length (by omega)] at h
    cases h
    exact ⟨rfl, by omega⟩

/-- A byte string encodes exactly when it has fewer than `2^64` bytes. -/
theorem encode_bytes_succeeds_iff (data : ByteArray) :
    (∃ e, encode (.bytes data) = .ok e) ↔ data.size < 2 ^ 64 := by
  constructor
  · rintro ⟨e, h⟩
    apply Nat.lt_of_not_le
    intro hLong
    rw [encode_bytes_too_long data hLong] at h
    cases h
  · intro h
    rw [encode, encodeBytes]
    cases hSingle : isSingleLowByte data
    · -- A prefix exists below `2^64`, then the bytes follow it.
      obtain ⟨pre, hPre⟩ := lengthPrefix_ok .bytes data.size h
      exact ⟨pre ++ data, by simp [hPre, bind, Except.bind, pure, Except.pure]⟩
    · exact ⟨data, by simp⟩

/-- A byte string of fewer than `2^64` bytes encodes, with at most 9 more bytes, or 1 below 56. -/
theorem encode_bytes_exists_ok (data : ByteArray) (h : data.size < 2 ^ 64) :
    ∃ e, encode (.bytes data) = .ok e ∧ e.size ≤ data.size + 9 ∧
      (data.size < 56 → e.size ≤ data.size + 1) := by
  obtain ⟨e, he⟩ := (encode_bytes_succeeds_iff data).2 h
  exact ⟨e, he, encode_bytes_size_le data e he⟩

/-- A list whose items encode to `payload` encodes exactly when `payload` has under `2^64` bytes. -/
theorem encode_list_succeeds_iff (items : List Item) (payload : ByteArray)
    (hJoin : joinEncodings items = .ok payload) :
    (∃ e, encode (.list items) = .ok e) ↔ payload.size < 2 ^ 64 := by
  constructor
  · rintro ⟨e, h⟩
    apply Nat.lt_of_not_le
    intro hLong
    rw [encode_list_too_long items payload hJoin hLong] at h
    cases h
  · intro h
    obtain ⟨pre, hPre⟩ := lengthPrefix_ok .list payload.size h
    exact ⟨pre ++ payload, by simp [encode, hJoin, hPre, bind, Except.bind, pure, Except.pure]⟩

/-- A list of items of at most `c` encoded bytes each encodes, when `c` times their count is small.

That product stays below `2^64`.

Its encoding then has at most 9 more bytes than `c` bytes per item. -/
theorem encode_list_exists_ok_of_size_le (c : Nat) (items : List Item)
    (each : ∀ i ∈ items, ∃ e, encode i = .ok e ∧ e.size ≤ c) (small : c * items.length < 2 ^ 64) :
    ∃ e, encode (.list items) = .ok e ∧ e.size ≤ c * items.length + 9 := by
  obtain ⟨payload, hJoin⟩ := joinEncodings_ok items fun i hi => (each i hi).imp fun _ h => h.1
  have hle := joinEncodings_size_le c items payload (fun i hi e he => by
    obtain ⟨e', he', hle⟩ := each i hi
    rw [he] at he'
    cases he'
    exact hle) hJoin
  obtain ⟨e, he⟩ := (encode_list_succeeds_iff items payload hJoin).2 (by omega)
  exact ⟨e, he, by have := encode_list_size_le items payload e hJoin he; omega⟩

/-- A list fails, with the same error, when one of its items fails. -/
theorem encode_list_of_joinEncodings_error (items : List Item) (err : RlpError)
    (h : joinEncodings items = .error err) : encode (.list items) = .error err := by
  simp [encode, h, bind, Except.bind]

mutual

/-- The only failure of `encode` is a payload of `2^64` bytes or more. -/
theorem encode_error : (x : Item) → (err : RlpError) → encode x = .error err →
    ∃ length, err = .payloadTooLong length ∧ 2 ^ 64 ≤ length
  | .bytes data, err, h => by
    rw [encode, encodeBytes] at h
    cases hSingle : isSingleLowByte data
    · -- Only the prefix can fail.
      cases hPre : lengthPrefix .bytes data.size with
      | error e =>
        simp [hSingle, hPre, bind, Except.bind] at h
        subst h
        exact ⟨_, lengthPrefix_error _ _ _ hPre⟩
      | ok pre => simp [hSingle, hPre, bind, Except.bind, pure, Except.pure] at h
    · simp [hSingle] at h
  | .list items, err, h => by
    cases hJoin : joinEncodings items with
    | error e =>
      -- An item failed first.
      rw [encode_list_of_joinEncodings_error items e hJoin] at h
      injection h with hErr
      subst hErr
      exact joinEncodings_error items e hJoin
    | ok payload =>
      -- The items encoded, so only the prefix of the list can fail.
      cases hPre : lengthPrefix .list payload.size with
      | error e =>
        simp [encode, hJoin, hPre, bind, Except.bind] at h
        subst h
        exact ⟨_, lengthPrefix_error _ _ _ hPre⟩
      | ok pre => simp [encode, hJoin, hPre, bind, Except.bind, pure, Except.pure] at h
termination_by structural x => x

/-- Joining the encodings of items fails only on a payload of `2^64` bytes or more in one item. -/
theorem joinEncodings_error : (xs : List Item) → (err : RlpError) → joinEncodings xs = .error err →
    ∃ length, err = .payloadTooLong length ∧ 2 ^ 64 ≤ length
  | [], err, h => by simp [joinEncodings] at h
  | x :: xs, err, h => by
    rw [joinEncodings_cons] at h
    cases hHead : encode x with
    | error e =>
      simp [hHead, bind, Except.bind] at h
      subst h
      exact encode_error x e hHead
    | ok head =>
      cases hTail : joinEncodings xs with
      | error e =>
        simp [hHead, hTail, bind, Except.bind] at h
        subst h
        exact joinEncodings_error xs e hTail
      | ok tail => simp [hHead, hTail, bind, Except.bind, pure, Except.pure] at h
termination_by structural xs => xs

end

/-- A byte string encodes to at least as many bytes as it has. -/
theorem size_le_encode_bytes_size (data e : ByteArray) (h : encode (.bytes data) = .ok e) :
    data.size ≤ e.size := by
  rw [encode, encodeBytes] at h
  cases hSingle : isSingleLowByte data
  · cases hPre : lengthPrefix .bytes data.size with
    | error err => simp [hSingle, hPre, bind, Except.bind] at h
    | ok pre =>
      simp [hSingle, hPre, bind, Except.bind, pure, Except.pure] at h
      subst h
      simp only [ByteArray.size_append]
      omega
  · simp [hSingle] at h
    subst h
    exact Nat.le_refl _

/-- Two byte strings of one length have encodings of one length.

Both must be a single byte below `0x80`, which is its own encoding, or neither. -/
theorem encode_bytes_size_congr {a b : ByteArray} (hsize : a.size = b.size)
    (hsingle : isSingleLowByte a = isSingleLowByte b) :
    (encode (.bytes a)).map ByteArray.size = (encode (.bytes b)).map ByteArray.size := by
  rw [encode, encode, encodeBytes, encodeBytes, ← hsingle, ← hsize]
  cases isSingleLowByte a
  · cases lengthPrefix .bytes a.size <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, ByteArray.size_append, hsize]
  · simp [Except.map, hsize]

/-- Items whose encodings have the same lengths, in order, join to one length. -/
theorem joinEncodings_size_congr : (xs ys : List Item) →
    xs.map (fun x => (encode x).map ByteArray.size) =
      ys.map (fun y => (encode y).map ByteArray.size) →
    (joinEncodings xs).map ByteArray.size = (joinEncodings ys).map ByteArray.size
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hxy, hrest⟩ := h
    have ih := joinEncodings_size_congr xs ys hrest
    rw [joinEncodings_cons, joinEncodings_cons]
    cases hx : encode x <;> cases hy : encode y <;> rw [hx, hy] at hxy <;>
      simp only [Except.map, Except.error.injEq, Except.ok.injEq, reduceCtorEq] at hxy
    · simp [hxy, bind, Except.bind, Except.map]
    · rename_i hx' hy'
      cases hxs : joinEncodings xs <;> cases hys : joinEncodings ys <;> rw [hxs, hys] at ih <;>
        simp only [Except.map, Except.error.injEq, Except.ok.injEq, reduceCtorEq] at ih <;>
        simp [ih, hxy, bind, Except.bind, pure, Except.pure, Except.map, ByteArray.size_append]

/-- Joined item encodings are as long as the encodings together, or both fail with one error. -/
theorem joinEncodings_map_size : (items : List Item) →
    (joinEncodings items).map ByteArray.size =
      (items.mapM encode).map (fun es => (es.map ByteArray.size).sum)
  | [] => rfl
  | x :: xs => by
    have ih := joinEncodings_map_size xs
    rw [joinEncodings_cons, List.mapM_cons]
    cases hx : encode x with
    | error err => rfl
    | ok head =>
      cases hxs : joinEncodings xs with
      | error err =>
        rw [hxs] at ih
        cases hm : xs.mapM encode <;> rw [hm] at ih <;>
          simp only [Except.map, reduceCtorEq] at ih
        simp only [bind, Except.bind, Except.map]
        exact ih
      | ok tail =>
        rw [hxs] at ih
        cases hm : xs.mapM encode <;> rw [hm] at ih <;>
          simp only [Except.map, reduceCtorEq, Except.ok.injEq] at ih
        simp only [bind, Except.bind, pure, Except.pure, Except.map, ByteArray.size_append,
          List.map_cons, List.sum_cons, ih]

/-- Two lists of items whose encodings have the same lengths, in order, encode to one length. -/
theorem encode_list_size_congr {xs ys : List Item}
    (h : xs.map (fun x => (encode x).map ByteArray.size) =
      ys.map (fun y => (encode y).map ByteArray.size)) :
    (encode (.list xs)).map ByteArray.size = (encode (.list ys)).map ByteArray.size := by
  have hj := joinEncodings_size_congr xs ys h
  rw [encode, encode]
  cases hxs : joinEncodings xs <;> cases hys : joinEncodings ys <;> rw [hxs, hys] at hj <;>
    simp only [Except.map, Except.error.injEq, Except.ok.injEq, reduceCtorEq] at hj
  · simp [hj, bind, Except.bind, Except.map]
  · rename_i px py
    simp only [bind, Except.bind]
    rw [← hj]
    cases lengthPrefix .list px.size <;>
      simp [pure, Except.pure, Except.map, ByteArray.size_append, hj]


mutual

/-- The total number of payload bytes across all byte-string leaves of an item tree. -/
def Item.leafBytes : Item → Nat
  | .bytes data => data.size
  | .list items => leafBytesList items
termination_by structural x => x

/-- The total number of leaf bytes across a list of item trees. -/
def leafBytesList : List Item → Nat
  | [] => 0
  | x :: xs => x.leafBytes + leafBytesList xs
termination_by structural xs => xs

end

mutual

/-- The total number of nodes in an item tree, counting every byte string and every list. -/
def Item.nodeCount : Item → Nat
  | .bytes _ => 1
  | .list items => 1 + nodeCountList items
termination_by structural x => x

/-- The total number of nodes across a list of item trees. -/
def nodeCountList : List Item → Nat
  | [] => 0
  | x :: xs => x.nodeCount + nodeCountList xs
termination_by structural xs => xs

end

private theorem single_low_byte_iff (data : ByteArray) :
    isSingleLowByte data = true ↔ ∃ b : UInt8, b < 0x80 ∧ data = ByteArray.mk #[b] := by
  constructor
  · intro h
    unfold isSingleLowByte at h
    split at h
    · rename_i hsize
      have hlt : data[0] < 0x80 := of_decide_eq_true h
      refine ⟨data[0], hlt, ?_⟩
      cases data with
      | mk arr =>
        cases arr with
        | mk list =>
          cases list with
          | nil => simp [ByteArray.size] at hsize
          | cons b rest =>
            cases rest with
            | nil => rfl
            | cons _ _ => simp [ByteArray.size] at hsize
    · cases h
  · rintro ⟨b, hlt, rfl⟩
    unfold isSingleLowByte
    have hsize : (ByteArray.mk #[b]).size = 1 := rfl
    rw [dite_eq_left hsize]
    exact decide_eq_true hlt

mutual

private theorem encode_tree_bounds : (x : Item) → (e : ByteArray) → encode x = .ok e →
    x.leafBytes ≤ e.size ∧ e.size ≤ x.leafBytes + 9 * x.nodeCount ∧
      (e.size = x.leafBytes ↔ ∃ b : UInt8, b < 0x80 ∧ x = .bytes (ByteArray.mk #[b]))
  | .bytes data, e, h => by
    have hlo := size_le_encode_bytes_size data e h
    have hhi := (encode_bytes_size_le data e h).1
    refine ⟨hlo, by simpa [Item.leafBytes, Item.nodeCount] using hhi, ?_⟩
    by_cases hsingle : isSingleLowByte data = true
    · have hsz : e.size = data.size := by
        rw [encode] at h
        unfold encodeBytes at h
        rw [ite_eq_left hsingle] at h
        cases h
        rfl
      constructor
      · intro _
        obtain ⟨b, hlt, rfl⟩ := (single_low_byte_iff data).mp hsingle
        exact ⟨b, hlt, rfl⟩
      · intro _; exact hsz
    · have hgt : data.size < e.size := by
        rw [encode] at h
        unfold encodeBytes at h
        rw [ite_eq_right hsingle] at h
        cases hpre : lengthPrefix .bytes data.size with
        | error err => simp [hpre, bind, Except.bind] at h
        | ok pre =>
          simp only [hpre, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hpos := one_le_lengthPrefix_size .bytes data.size pre hpre
          simp only [ByteArray.size_append]
          omega
      constructor
      · intro heq; simp only [Item.leafBytes] at heq; omega
      · rintro ⟨b, hlt, heq⟩
        cases heq
        exact absurd ((single_low_byte_iff _).mpr ⟨b, hlt, rfl⟩) hsingle
  | .list items, e, h => by
    cases hj : joinEncodings items with
    | error err =>
      rw [encode_list_of_joinEncodings_error items err hj] at h
      cases h
    | ok payload =>
      have ⟨hplo, hphi⟩ := joinEncodings_tree_bounds items payload hj
      have hhi := encode_list_size_le items payload e hj h
      have hgt : payload.size < e.size := by
        rw [encode] at h
        rw [hj] at h
        cases hpre : lengthPrefix .list payload.size with
        | error err => simp [hpre, bind, Except.bind] at h
        | ok pre =>
          simp only [hpre, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hpos := one_le_lengthPrefix_size .list payload.size pre hpre
          simp only [ByteArray.size_append]
          omega
      simp only [Item.leafBytes, Item.nodeCount]
      refine ⟨by omega, by omega, ?_⟩
      constructor
      · intro heq; omega
      · rintro ⟨_, _, heq⟩; cases heq
termination_by structural x => x

private theorem joinEncodings_tree_bounds : (xs : List Item) → (payload : ByteArray) →
    joinEncodings xs = .ok payload →
    leafBytesList xs ≤ payload.size ∧ payload.size ≤ leafBytesList xs + 9 * nodeCountList xs
  | [], payload, h => by
    simp only [joinEncodings, Except.ok.injEq] at h
    subst h
    simp [leafBytesList, nodeCountList, ByteArray.size]
  | x :: xs, payload, h => by
    rw [joinEncodings_cons] at h
    cases hx : encode x with
    | error err => simp [hx, bind, Except.bind] at h
    | ok head =>
      cases hxs : joinEncodings xs with
      | error err => simp [hx, hxs, bind, Except.bind] at h
      | ok tail =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have ⟨hxlo, hxhi, _⟩ := encode_tree_bounds x head hx
        have ⟨htlo, hthi⟩ := joinEncodings_tree_bounds xs tail hxs
        simp only [leafBytesList, nodeCountList, ByteArray.size_append]
        omega
termination_by structural xs => xs

end

mutual

private theorem encode_exists_of_tree_bound : (x : Item) →
    x.leafBytes + 9 * x.nodeCount < 2 ^ 64 → ∃ e, encode x = .ok e
  | .bytes data, h => by
    simp only [Item.leafBytes, Item.nodeCount] at h
    obtain ⟨e, he, _⟩ := encode_bytes_exists_ok data (by omega)
    exact ⟨e, he⟩
  | .list items, h => by
    simp only [Item.leafBytes, Item.nodeCount] at h
    obtain ⟨payload, hj⟩ := joinEncodings_exists_of_tree_bound items (by omega)
    have ⟨_, hphi⟩ := joinEncodings_tree_bounds items payload hj
    exact (encode_list_succeeds_iff items payload hj).mpr (by omega)
termination_by structural x => x

private theorem joinEncodings_exists_of_tree_bound : (xs : List Item) →
    leafBytesList xs + 9 * nodeCountList xs < 2 ^ 64 → ∃ payload, joinEncodings xs = .ok payload
  | [], _ => ⟨ByteArray.empty, rfl⟩
  | x :: xs, h => by
    simp only [leafBytesList, nodeCountList] at h
    obtain ⟨head, hx⟩ := encode_exists_of_tree_bound x (by omega)
    obtain ⟨tail, hxs⟩ := joinEncodings_exists_of_tree_bound xs (by omega)
    refine ⟨head ++ tail, ?_⟩
    simp [joinEncodings_cons, hx, hxs, bind, Except.bind, pure, Except.pure]
termination_by structural xs => xs

end

/-- An RLP encoding is at least as long as the leaf bytes of its item tree. -/
theorem leafBytes_le_encode_size {x : Item} {e : ByteArray}
    -- The item encodes to `e`.
    (h : encode x = .ok e) :
    -- The encoding holds at least the leaf bytes of `x`.
    x.leafBytes ≤ e.size :=
  (encode_tree_bounds x e h).1

/-- An RLP encoding adds at most 9 bytes of prefix overhead per node of its item tree. -/
theorem encode_size_le_leafBytes_add {x : Item} {e : ByteArray}
    -- The item encodes to `e`.
    (h : encode x = .ok e) :
    -- The encoding is at most the leaf bytes plus 9 bytes per node.
    e.size ≤ x.leafBytes + 9 * x.nodeCount :=
  (encode_tree_bounds x e h).2.1

/-- An RLP encoding has zero prefix overhead exactly when the item is a single byte below `0x80`. -/
theorem encode_size_eq_leafBytes_iff {x : Item} {e : ByteArray}
    -- The item encodes to `e`.
    (h : encode x = .ok e) :
    -- The encoding has no overhead beyond the leaf bytes.
    e.size = x.leafBytes ↔
      -- The item is a single byte below `0x80`.
      ∃ b : UInt8, b < 0x80 ∧ x = .bytes (ByteArray.mk #[b]) :=
  (encode_tree_bounds x e h).2.2

/-- Every item tree whose leaf bytes plus 9 per node stay below `2^64` encodes without error. -/
theorem encode_exists_ok_of_tree_bound {x : Item}
    -- The tree size bound stays below the `2^64` Yellow Paper payload limit.
    (bound : x.leafBytes + 9 * x.nodeCount < 2 ^ 64) :
    -- Encoding succeeds.
    ∃ e, encode x = .ok e :=
  encode_exists_of_tree_bound x bound

end EthLib.Serialization.Rlp
