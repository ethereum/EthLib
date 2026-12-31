module

public import EthLib.Serialization.Proofs.Rlp.Encode

/-!
# Proofs: when RLP encoding fails, and how long an encoding is

The Yellow Paper gives no encoding to a payload of `2^64` bytes or more.

The encoding fails exactly where the Yellow Paper gives no encoding, at some node of the tree.

This module also bounds the number of bytes of an encoding, from above and from below.

For a whole tree, the encoding holds the leaf bytes plus at most 9 bytes per node.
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

/-- A head and a tail that encode to no more bytes than another pair join to no more bytes. -/
theorem joinEncodings_cons_size_le {x y : Item} {xs ys : List Item}
    -- Whenever `y` encodes, `x` encodes to no more bytes.
    (head : ∀ b, encode y = .ok b → ∃ a, encode x = .ok a ∧ a.size ≤ b.size)
    -- Whenever `ys` joins, `xs` joins to no more bytes.
    (tail : ∀ b, joinEncodings ys = .ok b → ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size)
    -- The other pair joins to `b`.
    (b : ByteArray) (ok : joinEncodings (y :: ys) = .ok b) :
    -- The pair joins to no more bytes.
    ∃ a, joinEncodings (x :: xs) = .ok a ∧ a.size ≤ b.size := by
  obtain ⟨c, d, hc, hd, rfl⟩ := joinEncodings_cons_ok _ _ _ ok
  obtain ⟨p, hp, lp⟩ := head c hc
  obtain ⟨q, hq, lq⟩ := tail d hd
  refine ⟨p ++ q, ?_, by simpa only [ByteArray.size_append] using Nat.add_le_add lp lq⟩
  rw [joinEncodings_cons, hp, hq]
  rfl

/-- Items that join to no more bytes encode as a list to no more bytes. -/
theorem encode_list_size_le_of_joinEncodings {xs ys : List Item}
    -- Whenever `ys` joins, `xs` joins to no more bytes.
    (sub : ∀ b, joinEncodings ys = .ok b → ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size)
    (b : ByteArray) (ok : encode (.list ys) = .ok b) :
    ∃ a, encode (.list xs) = .ok a ∧ a.size ≤ b.size := by
  obtain ⟨large, _, big, _, _⟩ := encode_list_ok _ _ ok
  obtain ⟨small, little, le⟩ := sub large big
  have fits := (encode_list_succeeds_iff _ _ big).mp ⟨b, ok⟩
  obtain ⟨a, ha⟩ := (encode_list_succeeds_iff _ _ little).mpr (Nat.lt_of_le_of_lt le fits)
  refine ⟨a, ha, ?_⟩
  rw [encode_list_size _ _ _ little ha, encode_list_size _ _ _ big ok]
  have width := Base.ByteOrder.byteLength_le_of_lt
    (Nat.lt_of_le_of_lt le (Base.ByteOrder.lt_byteLength large.size))
  split <;> split <;> omega

/-- A sublist of a list of items joins to no more bytes than the list. -/
theorem joinEncodings_sublist_size_le {xs ys : List Item} (sub : xs.Sublist ys)
    (b : ByteArray) (ok : joinEncodings ys = .ok b) :
    ∃ a, joinEncodings xs = .ok a ∧ a.size ≤ b.size := by
  induction sub generalizing b with
  | slnil => exact ⟨b, ok, Nat.le_refl _⟩
  | cons y _ ih =>
    obtain ⟨c, d, hc, hd, rfl⟩ := joinEncodings_cons_ok _ _ _ ok
    obtain ⟨a, ha, le⟩ := ih d hd
    exact ⟨a, ha, by simp only [ByteArray.size_append]; omega⟩
  | cons_cons y _ ih => exact joinEncodings_cons_size_le (fun c h => ⟨c, h, Nat.le_refl _⟩) ih b ok

/-! ## The size of the encoding of a whole tree -/

mutual

/-- The number of bytes in the byte strings at the leaves of an item tree. -/
def Item.leafByteCount : Item → Nat
  | .bytes data => data.size
  | .list items => Item.leafByteCountList items

/-- The number of bytes in the byte strings at the leaves of a list of item trees. -/
def Item.leafByteCountList : List Item → Nat
  | [] => 0
  | x :: xs => x.leafByteCount + Item.leafByteCountList xs

end

mutual

/-- The number of nodes of an item tree: its byte strings and its lists. -/
def Item.nodeCount : Item → Nat
  | .bytes _ => 1
  | .list items => 1 + Item.nodeCountList items

/-- The number of nodes of a list of item trees. -/
def Item.nodeCountList : List Item → Nat
  | [] => 0
  | x :: xs => x.nodeCount + Item.nodeCountList xs

end

/-- The test for a single low byte holds exactly on one byte below `0x80`. -/
theorem isSingleLowByte_iff (data : ByteArray) :
    isSingleLowByte data = true ↔ ∃ b : UInt8, b < 0x80 ∧ data = ⟨#[b]⟩ := by
  constructor
  · intro h
    unfold isSingleLowByte at h
    split at h
    · rename_i hSize
      obtain ⟨⟨_ | ⟨b, _ | _⟩⟩⟩ := data <;> simp [ByteArray.size] at hSize
      exact ⟨b, of_decide_eq_true h, rfl⟩
    · cases h
  · rintro ⟨b, hb, rfl⟩
    unfold isSingleLowByte
    have hSize : (ByteArray.mk #[b]).size = 1 := rfl
    rw [dite_eq_left hSize]
    exact decide_eq_true hb

mutual

/-- An encoding holds the leaf bytes of its tree, plus at most 9 bytes of prefix per node. -/
theorem encode_size_bounds : (x : Item) → (e : ByteArray) → encode x = .ok e →
    x.leafByteCount ≤ e.size ∧ e.size ≤ x.leafByteCount + 9 * x.nodeCount
  | .bytes data, e, h =>
    ⟨size_le_encode_bytes_size data e h, (encode_bytes_size_le data e h).1⟩
  | .list items, e, h => by
    obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := encode_list_ok items e h
    -- The prefix of the list has at most 9 bytes.
    have := (lengthPrefix_size_le _ _ _ hPre).1
    have := joinEncodings_size_bounds items payload hJoin
    simp only [Item.leafByteCount, Item.nodeCount, ByteArray.size_append]
    omega
termination_by structural x => x

/-- Joined encodings hold the leaf bytes of their trees, plus at most 9 bytes per node. -/
theorem joinEncodings_size_bounds : (xs : List Item) → (payload : ByteArray) →
    joinEncodings xs = .ok payload →
    Item.leafByteCountList xs ≤ payload.size ∧
      payload.size ≤ Item.leafByteCountList xs + 9 * Item.nodeCountList xs
  | [], payload, h => by
    simp only [joinEncodings, Except.ok.injEq] at h
    subst h
    simp [Item.leafByteCountList, Item.nodeCountList, ByteArray.size]
  | x :: xs, payload, h => by
    obtain ⟨head, tail, hHead, hTail, rfl⟩ := joinEncodings_cons_ok x xs payload h
    have := encode_size_bounds x head hHead
    have := joinEncodings_size_bounds xs tail hTail
    simp only [Item.leafByteCountList, Item.nodeCountList, ByteArray.size_append]
    omega
termination_by structural xs => xs

end

/-- An encoding is exactly as long as its leaf bytes only for a single byte below `0x80`. -/
theorem encode_size_eq_leafByteCount_iff {x : Item} {e : ByteArray}
    -- The item encodes to `e`.
    (h : encode x = .ok e) :
    -- The encoding adds no byte to the leaf bytes,
    e.size = x.leafByteCount ↔
      -- exactly when the item is a single byte below `0x80`.
      ∃ b : UInt8, b < 0x80 ∧ x = .bytes ⟨#[b]⟩ := by
  cases x with
  | bytes data =>
    rw [encode] at h
    rcases encodeBytes_ok data e h with ⟨hSingle, rfl⟩ | ⟨hSingle, pre, hPre, rfl⟩
    -- A single low byte is its own encoding.
    · simpa [Item.leafByteCount] using (isSingleLowByte_iff e).mp hSingle
    -- Any other byte string takes a prefix of at least 1 byte.
    · have := one_le_lengthPrefix_size _ _ _ hPre
      simp only [Item.leafByteCount, ByteArray.size_append, Item.bytes.injEq]
      constructor
      · intro hEq
        omega
      · rintro ⟨b, hb, rfl⟩
        exact absurd ((isSingleLowByte_iff _).mpr ⟨b, hb, rfl⟩) (by simp [hSingle])
  | list items =>
    -- A list takes a prefix of at least 1 byte before the encodings of its items.
    obtain ⟨payload, pre, hJoin, hPre, rfl⟩ := encode_list_ok items e h
    have := one_le_lengthPrefix_size _ _ _ hPre
    have := (joinEncodings_size_bounds items payload hJoin).1
    simp only [Item.leafByteCount, ByteArray.size_append, reduceCtorEq, and_false, exists_false,
      iff_false]
    omega

mutual

/-- A tree encodes when its leaf bytes plus 9 bytes per node stay below `2^64`. -/
theorem encode_exists_ok_of_size_bound : (x : Item) →
    x.leafByteCount + 9 * x.nodeCount < 2 ^ 64 → ∃ e, encode x = .ok e
  | .bytes data, h =>
    (encode_bytes_succeeds_iff data).2 (by simp only [Item.leafByteCount] at h; omega)
  | .list items, h => by
    simp only [Item.leafByteCount, Item.nodeCount] at h
    obtain ⟨payload, hJoin⟩ := joinEncodings_exists_ok_of_size_bound items (by omega)
    -- The payload is then shorter than the bound, so the prefix of the list exists.
    have := (joinEncodings_size_bounds items payload hJoin).2
    exact (encode_list_succeeds_iff items payload hJoin).2 (by omega)
termination_by structural x => x

/-- Trees join their encodings when their leaf bytes plus 9 bytes per node stay below `2^64`. -/
theorem joinEncodings_exists_ok_of_size_bound : (xs : List Item) →
    Item.leafByteCountList xs + 9 * Item.nodeCountList xs < 2 ^ 64 →
    ∃ payload, joinEncodings xs = .ok payload
  | [], _ => ⟨.empty, rfl⟩
  | x :: xs, h => by
    simp only [Item.leafByteCountList, Item.nodeCountList] at h
    obtain ⟨head, hHead⟩ := encode_exists_ok_of_size_bound x (by omega)
    obtain ⟨tail, hTail⟩ := joinEncodings_exists_ok_of_size_bound xs (by omega)
    exact ⟨head ++ tail, by
      rw [joinEncodings_cons]; simp [hHead, hTail, bind, Except.bind, pure, Except.pure]⟩
termination_by structural xs => xs

end

end EthLib.Serialization.Rlp
