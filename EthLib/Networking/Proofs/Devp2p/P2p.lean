module

public import EthLib.Base.Proofs.List
public import EthLib.Networking.Devp2p.P2p
public import EthLib.Networking.Proofs.Rlpx.Handshake
public import EthLib.Networking.Proofs.Snappy.Compress
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the messages of the "p2p" capability

Each message reads back from its frame data, compressed or not.

With Snappy, a message other than Hello that a reader accepts decompresses to at most 16 MiB.

A message ID that the reader accepts is below `2^64`.

Both peers negotiate the same capabilities and message IDs, whichever of them asks.
-/

@[expose] public section

namespace EthLib.Networking.Devp2p

open EthLib.Serialization.Rlp

/-! ## Messages -/

/-- A capability reads back from its RLP item. -/
theorem Capability.ofItem_toItem (c : Capability) : Codec.ofItem (Codec.toItem c) = .ok c := by
  simp [Codec.toItem, Codec.ofItem, Item.fields, Item.toItems, Item.toByteString, toScalar_scalar,
    bind, Except.bind, pure, Except.pure]

/-- A list of capabilities reads back from its RLP items. -/
theorem mapM_ofItem_capabilities (cs : List Capability) :
    (cs.map Codec.toItem).mapM (Codec.ofItem (α := Capability)) = .ok cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [List.mapM_cons, Capability.ofItem_toItem, ih, bind, Except.bind, pure, Except.pure]

/-- Hello reads back from its RLP item. -/
theorem Hello.ofItem_toItem (h : Hello) : Codec.ofItem (Codec.toItem h) = .ok h := by
  have hcaps : Codec.ofItem (Codec.toItem h.capabilities) = .ok h.capabilities := by
    show (do (← Item.toItems (.list (h.capabilities.map Codec.toItem))).mapM Codec.ofItem) = _
    simp only [Item.toItems, bind, Except.bind, mapM_ofItem_capabilities]
  show (do
    match ← Rlpx.leadingFields 5 (.list [Codec.toItem h.protocolVersion, .bytes h.clientId,
      Codec.toItem h.capabilities, Codec.toItem h.listenPort, Codec.toItem h.nodeId]) with
    | [v, c, caps, p, n] =>
      return (⟨← Codec.ofItem v, ← Codec.ofItem c, ← Codec.ofItem caps, ← Codec.ofItem p,
        ← Codec.ofItem n⟩ : Hello)
    | items => throw (RlpError.wrongFieldCount 5 items.length)) = _
  have hcid : Codec.ofItem (Item.bytes h.clientId) = .ok h.clientId := rfl
  simp only [Rlpx.leadingFields, Item.toItems, bind, Except.bind, List.length_cons,
    List.length_nil, List.take, Nat.zero_add, Nat.reduceAdd, Nat.le_refl, ↓reduceIte, hcaps, hcid,
    LawfulCodec.ofItem_toItem, pure, Except.pure]

/-- Hello reads the same from five or more items, whatever items follow them, as EIP-8 asks. -/
theorem Hello.ofItem_append {fields : List Item} (extra : List Item) (h : 5 ≤ fields.length) :
    (Codec.ofItem (.list (fields ++ extra)) : Except RlpError Hello) =
      Codec.ofItem (.list fields) := by
  simp only [Codec.ofItem, Rlpx.leadingFields_append extra h]

/-- Each message reads back from its ID and its RLP list. -/
theorem Message.ofItem_toItem (m : Message) : Message.ofItem m.id m.toItem = .ok m := by
  cases m with
  | hello h => simp [Message.ofItem, Message.id, Message.toItem, Hello.ofItem_toItem,
      Except.mapError, Functor.map, Except.map]
  | disconnect r =>
    cases r <;> simp [Message.ofItem, Message.id, Message.toItem, Codec.ofItem, Codec.toItem,
      toScalar_scalar, Except.mapError, Functor.map, Except.map]
  | ping => rfl
  | pong => rfl

/-! ## The items that the readers accept -/

/-- Only the item of a capability reads as that capability. -/
instance : LawfulCodec Capability where
  ofItem_toItem := Capability.ofItem_toItem
  toItem_of_ofItem {item c} h := by
    obtain ⟨items, rfl, hlen, h⟩ := Item.fields_bind_eq_ok.mp h
    match items, hlen, h with
    | [n, v], _, h =>
      simp only [EthLib.Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨n', hn, v', hv, rfl⟩ := h
      simp [Codec.toItem, (Codec.ofItem_eq_ok_iff.mp hn).symm,
        (Codec.ofItem_eq_ok_iff.mp hv).symm]

/--
Hello is read from a list exactly when the list starts with the items of its five fields.

Any items may follow them, as EIP-8 asks.
-/
theorem Hello.ofItem_eq_ok_iff {item : Item} {h : Hello} :
    Codec.ofItem item = .ok h ↔
      ∃ fields extra, Codec.toItem h = .list fields ∧ item = .list (fields ++ extra) := by
  constructor
  · intro hh
    obtain ⟨fields, extra, rfl, hlen, hh⟩ := Rlpx.leadingFields_bind_eq_ok.mp hh
    match fields, hlen, hh with
    | [v, c, caps, p, n], _, hh =>
      simp only [EthLib.Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hh
      obtain ⟨v', hv, c', hc, caps', hcaps, p', hp, n', hn, rfl⟩ := hh
      refine ⟨_, extra, rfl, ?_⟩
      rw [← Codec.ofItem_eq_ok_iff.mp hv, ← Codec.ofItem_eq_ok_iff.mp hc,
        ← Codec.ofItem_eq_ok_iff.mp hcaps, ← Codec.ofItem_eq_ok_iff.mp hp,
        ← Codec.ofItem_eq_ok_iff.mp hn]
      rfl
  · rintro ⟨fields, extra, hf, rfl⟩
    have hlen : 5 ≤ fields.length := by
      simp [Codec.toItem] at hf
      simp [← hf]
    rw [Hello.ofItem_append extra hlen, ← hf, Hello.ofItem_toItem]

/--
The reader takes a message exactly when the ID is its ID and the list starts with its items.

Only Hello takes any items after its fields, as EIP-8 asks.
-/
theorem Message.ofItem_eq_ok_iff {id : Nat} {item : Item} {m : Message} :
    Message.ofItem id item = .ok m ↔
      id = m.id ∧ ∃ fields extra, m.toItem = .list fields ∧ item = .list (fields ++ extra) ∧
        ((∀ h, m ≠ .hello h) → extra = []) := by
  constructor
  · intro h
    unfold Message.ofItem at h
    split at h
    · simp only [EthLib.Base.mapError_ok_iff, EthLib.Base.map_ok_iff] at h
      obtain ⟨hh, hh', rfl⟩ := h
      obtain ⟨fields, extra, hf, rfl⟩ := Hello.ofItem_eq_ok_iff.mp hh'
      exact ⟨rfl, fields, extra, hf, rfl, fun hne => absurd rfl (hne hh)⟩
    · split at h
      · cases h
        exact ⟨rfl, [], [], rfl, rfl, fun _ => rfl⟩
      · simp only [EthLib.Base.mapError_ok_iff, EthLib.Base.map_ok_iff] at h
        obtain ⟨n, hn, rfl⟩ := h
        exact ⟨rfl, _, [], rfl, by simp [Codec.ofItem_eq_ok_iff.mp hn], fun _ => rfl⟩
      · cases h
      · cases h
    · split_ifs at h with hi
      · cases h
        exact ⟨rfl, [], [], rfl, hi, fun _ => rfl⟩
    · split_ifs at h with hi
      · cases h
        exact ⟨rfl, [], [], rfl, hi, fun _ => rfl⟩
    · cases h
  · rintro ⟨rfl, fields, extra, hf, rfl, hx⟩
    cases m with
    | hello h =>
      have hh := Hello.ofItem_eq_ok_iff.mpr ⟨fields, extra, hf, rfl⟩
      simp [Message.ofItem, Message.id, hh, Except.mapError, Functor.map, Except.map]
    | _ =>
      rw [hx (fun _ hne => nomatch hne), List.append_nil, ← hf]
      exact Message.ofItem_toItem _

/-- Reading an RLP item as a message fails only on its RLP, or on an ID of `0x04` or more. -/
theorem Message.ofItem_eq_error {id : Nat} {item : Item} {e : P2pError}
    (h : Message.ofItem id item = .error e) :
    (∃ r, e = .rlp r) ∨ (e = .unknownId id ∧ 0x04 ≤ id) := by
  unfold Message.ofItem at h
  split at h
  · cases hc : (Codec.ofItem item : Except RlpError Hello) <;>
      simp [hc, Except.mapError, Functor.map, Except.map] at h
    exact .inl ⟨_, h.symm⟩
  · split at h
    · cases h
    · rename_i r
      cases hc : (Codec.ofItem r : Except RlpError Nat) <;>
        simp [hc, Except.mapError, Functor.map, Except.map] at h
      exact .inl ⟨_, h.symm⟩
    · cases h; exact .inl ⟨_, rfl⟩
    · cases h; exact .inl ⟨_, rfl⟩
  · split_ifs at h
    cases h; exact .inl ⟨_, rfl⟩
  · split_ifs at h
    cases h; exact .inl ⟨_, rfl⟩
  · rename_i h0 h1 h2 h3
    simp only [imp_false] at h0 h1 h2 h3
    cases h
    exact .inr ⟨rfl, by omega⟩

/-- The frame data starts with the message ID, and the reader stops right after it. -/
private theorem decodeItem_id_append {id : Nat} {idE : ByteArray}
    (hid : encode (Item.scalar id) = .ok idE) (rest : ByteArray) :
    ((decodeItem (idE ++ rest) 0 (idE ++ rest).size).map fun r => (r.1, r.2.1)) =
      .ok (Item.scalar id, idE.size) := by
  obtain ⟨_, hd⟩ := decodeItem_encode _ _ hid (input := idE ++ rest) (pos := 0)
    (rest := rest.data.toList) (Nat.le_refl _)
    (by rw [ByteArray.extract_zero_size, ByteArray.toList_data_append])
  rw [hd]
  simp [Except.map]

/-- The bytes after the message ID are the rest of the frame data. -/
private theorem extract_id_append (idE rest : ByteArray) :
    (idE ++ rest).extract idE.size (idE ++ rest).size = rest :=
  ByteArray.extract_append_eq_right rfl ByteArray.size_append

/-- Frame data that starts with an encoded message ID below `2^64` splits into it and the rest. -/
theorem splitFrame_append {id : Nat} {idE : ByteArray} (hid : encode (Item.scalar id) = .ok idE)
    (hlt : id < 2 ^ 64) (rest : ByteArray) : splitFrame (idE ++ rest) = .ok (id, rest) := by
  unfold splitFrame
  simp only [decodeItem_id_append hid, extract_id_append, Except.mapError, bind, Except.bind,
    Item.toScalarBelow_scalar hlt, pure, Except.pure]

/-- An ID that the reader accepts from frame data that starts with it is below `2^64`. -/
theorem lt_of_splitFrame_append {id : Nat} {idE rest : ByteArray} {p : Nat × ByteArray}
    (hid : encode (Item.scalar id) = .ok idE) (h : splitFrame (idE ++ rest) = .ok p) :
    id < 2 ^ 64 := by
  unfold splitFrame at h
  simp only [decodeItem_id_append hid, Except.mapError, bind, Except.bind] at h
  cases hs : (Item.scalar id).toScalarBelow 64 with
  | error e => simp [hs] at h
  | ok n =>
    obtain ⟨heq, hn⟩ := Item.eq_scalar_of_toScalarBelow hs
    have hid' := toScalar_scalar id
    rw [heq, toScalar_scalar] at hid'
    cases hid'
    exact hn

/-- Reading the message ID of frame data fails only on its RLP. -/
theorem splitFrame_eq_error {frame : ByteArray} {e : P2pError}
    (h : splitFrame frame = .error e) : ∃ r, e = .rlp r := by
  simp only [splitFrame, Base.bind_eq_error_iff, Base.mapError_eq_error_iff] at h
  rcases h with ⟨r, -, rfl⟩ | ⟨_, -, ⟨r, -, rfl⟩ | ⟨_, -, h⟩⟩
  · exact ⟨r, rfl⟩
  · exact ⟨r, rfl⟩
  · cases h

/-- Every message ID is below `2^64`. -/
private theorem Message.id_lt (m : Message) : m.id < 2 ^ 64 := by
  cases m <;> simp [Message.id]

/-- Uncompressed message data is the data itself. -/
theorem messageData_false (rest : ByteArray) : messageData false rest = .ok rest := rfl

/-- Compressed message data of at most 16 MiB reads back as the data before compression. -/
theorem messageData_compress {data : ByteArray} (hsize : data.size ≤ MAX_MESSAGE_SIZE) :
    messageData true (Snappy.compress data) = .ok data := by
  have hmax : data.size ≤ Snappy.maxUncompressedLength := by
    simp only [MAX_MESSAGE_SIZE, Snappy.maxUncompressedLength] at hsize ⊢; omega
  simp only [messageData, ↓reduceIte, Proofs.Snappy.Compress.readPreamble_compress hmax,
    Except.mapError, bind, Except.bind, Nat.not_lt.mpr hsize,
    Proofs.Snappy.Compress.decompress_compress hmax]

/-- Compressed message data whose preamble declares more than 16 MiB is rejected. -/
theorem messageData_tooLarge {size : Nat} {rest : ByteArray} {tail : List UInt8}
    (hpre : Snappy.readPreamble rest.data.toList = .ok (size, tail))
    (hsize : MAX_MESSAGE_SIZE < size) :
    messageData true rest = .error (.tooLarge size) := by
  simp only [messageData, ↓reduceIte, hpre, Except.mapError, bind, Except.bind, hsize]
  rfl

/--
Message data is rejected as too large exactly when it is compressed and declares over 16 MiB.

It declares its size in its Snappy preamble, and the error carries that size.
-/
theorem messageData_eq_error_tooLarge_iff {compressed : Bool} {size : Nat} {rest : ByteArray} :
    messageData compressed rest = .error (.tooLarge size) ↔
      compressed = true ∧ (∃ tail, Snappy.readPreamble rest.data.toList = .ok (size, tail)) ∧
        MAX_MESSAGE_SIZE < size := by
  constructor
  · intro h
    cases compressed with
    | false => cases h
    | true =>
      simp only [messageData, ↓reduceIte, Except.mapError, bind, Except.bind] at h
      cases hpre : Snappy.readPreamble rest.data.toList with
      | error e => simp [hpre] at h
      | ok p =>
        by_cases hsize : MAX_MESSAGE_SIZE < p.1
        · simp only [hpre, hsize, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            Except.error.injEq, P2pError.tooLarge.injEq] at h
          subst h
          exact ⟨rfl, ⟨p.2, rfl⟩, hsize⟩
        -- Past the size check, only a Snappy error can follow.
        · cases hd : Snappy.decompress rest <;> simp [hpre, hsize, hd] at h
  · rintro ⟨rfl, ⟨tail, hpre⟩, hsize⟩
    exact messageData_tooLarge hpre hsize

/-- Compressed message data that a reader accepts is the decompressed block, of at most 16 MiB. -/
theorem size_le_of_messageData {rest data : ByteArray} (h : messageData true rest = .ok data) :
    Snappy.decompress rest = .ok data ∧ data.size ≤ MAX_MESSAGE_SIZE := by
  simp only [messageData, ↓reduceIte, Except.mapError, bind, Except.bind] at h
  cases hpre : Snappy.readPreamble rest.data.toList with
  | error e => simp [hpre] at h
  | ok p =>
  by_cases hsize : MAX_MESSAGE_SIZE < p.1
  · simp [hpre, hsize] at h
  cases hd : Snappy.decompress rest with
  | error e => simp [hpre, hsize, hd] at h
  | ok out =>
  simp only [hpre, hsize, hd, ↓reduceIte, Except.ok.injEq] at h
  subst h
  -- The preamble that the reader checked is the length that the block decompresses to.
  obtain ⟨_, hdecl⟩ := Proofs.Snappy.Block.decompress_size_eq_declared hd
  rw [Base.toList_eq_data_toList, hpre] at hdecl
  have hp := congrArg Prod.fst (Except.ok.inj hdecl)
  simp only at hp
  exact ⟨rfl, by omega⟩

/--
The frame data of a message splits into its ID and a body that reads back as the message.

The RLP list of the message must be at most 16 MiB, the most a reader decompresses.
-/
theorem decodeBody_encodeMessage {snappy : Bool} {m : Message} {data frame : ByteArray}
    (hdata : encode m.toItem = .ok data) (hsize : data.size ≤ MAX_MESSAGE_SIZE)
    (h : encodeMessage snappy m = .ok frame) :
    ∃ rest, splitFrame frame = .ok (m.id, rest) ∧ decodeBody snappy m.id rest = .ok m := by
  unfold encodeMessage at h
  cases hid : encode (Item.scalar m.id) with
  | error e => simp [hid, Except.mapError, bind, Except.bind] at h
  | ok idE =>
  simp only [hid, hdata, Except.mapError, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨_, splitFrame_append hid m.id_lt _, ?_⟩
  have hmsg : messageData (snappy && m.id != 0x00)
      (if (snappy && m.id != 0x00) = true then Snappy.compress data else data) = .ok data := by
    by_cases hc : (snappy && m.id != 0x00) = true
    · simp only [hc, ↓reduceIte, messageData_compress hsize]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, messageData_false]
  simp only [decodeBody, hmsg, bind, Except.bind, Except.mapError, decode_encode _ _ hdata,
    Message.ofItem_toItem]

/--
Each message reads back from its uncompressed frame data, whatever the size of the message.
-/
theorem decodeBody_encodeMessage_false {m : Message} {data frame : ByteArray}
    (hdata : encode m.toItem = .ok data) (h : encodeMessage false m = .ok frame) :
    ∃ rest, splitFrame frame = .ok (m.id, rest) ∧ decodeBody false m.id rest = .ok m := by
  unfold encodeMessage at h
  cases hid : encode (Item.scalar m.id) with
  | error e => simp [hid, Except.mapError, bind, Except.bind] at h
  | ok idE =>
  simp only [hid, hdata, Except.mapError, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  refine ⟨_, splitFrame_append hid m.id_lt _, ?_⟩
  simp only [decodeBody, Bool.false_and, Bool.false_eq_true, ↓reduceIte, messageData_false, bind,
    Except.bind, Except.mapError, decode_encode _ _ hdata, Message.ofItem_toItem]

/--
Each message reads back from its frame data, compressed or not.

The RLP list of the message must be at most 16 MiB, the most a reader decompresses.
-/
theorem decodeMessage_encodeMessage {snappy : Bool} {m : Message} {data frame : ByteArray}
    (hdata : encode m.toItem = .ok data) (hsize : data.size ≤ MAX_MESSAGE_SIZE)
    (h : encodeMessage snappy m = .ok frame) : decodeMessage snappy frame = .ok m := by
  obtain ⟨rest, hs, hb⟩ := decodeBody_encodeMessage hdata hsize h
  simp only [decodeMessage, hs, bind, Except.bind, hb]

/--
A body is rejected as too large exactly when it is compressed and declares over 16 MiB.

It is compressed when the session uses Snappy and the message is not Hello.

It declares its size in its Snappy preamble, and the error carries that size.
-/
theorem decodeBody_eq_error_tooLarge_iff {snappy : Bool} {id size : Nat} {rest : ByteArray} :
    decodeBody snappy id rest = .error (.tooLarge size) ↔
      snappy = true ∧ id ≠ 0x00 ∧
        (∃ tail, Snappy.readPreamble rest.data.toList = .ok (size, tail)) ∧
        MAX_MESSAGE_SIZE < size := by
  simp only [decodeBody, Base.bind_eq_error_iff, Base.mapError_eq_error_iff,
    messageData_eq_error_tooLarge_iff, Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
  constructor
  · rintro (h | ⟨data, -, ⟨e, -, he⟩ | ⟨item, -, h⟩⟩)
    · exact h
    -- An RLP error is not a size error.
    · cases he
    · rcases Message.ofItem_eq_error h with ⟨_, he⟩ | ⟨he, -⟩ <;> cases he
  · exact Or.inl

/--
Frame data is rejected as too large exactly when its body is.

So the reader of the message ID never gives that error.
-/
theorem decodeMessage_eq_error_tooLarge_iff {snappy : Bool} {frame : ByteArray} {size : Nat} :
    decodeMessage snappy frame = .error (.tooLarge size) ↔
      ∃ id rest, splitFrame frame = .ok (id, rest) ∧ snappy = true ∧ id ≠ 0x00 ∧
        (∃ tail, Snappy.readPreamble rest.data.toList = .ok (size, tail)) ∧
        MAX_MESSAGE_SIZE < size := by
  simp only [decodeMessage, Base.bind_eq_error_iff, decodeBody_eq_error_tooLarge_iff]
  constructor
  · rintro (h | ⟨⟨id, rest⟩, hs, h⟩)
    · obtain ⟨_, he⟩ := splitFrame_eq_error h
      cases he
    · exact ⟨id, rest, hs, h⟩
  · rintro ⟨id, rest, hs, h⟩
    exact .inr ⟨(id, rest), hs, h⟩

/--
With Snappy, a message other than Hello whose preamble declares more than 16 MiB is rejected.

The ID is assumed below `2^64`, since the reader rejects a larger one.

The rejection does not depend on the bytes after the preamble.
-/
theorem decodeMessage_tooLarge {id size : Nat} {idE rest : ByteArray} {tail : List UInt8}
    (hid : encode (Item.scalar id) = .ok idE) (hlt : id < 2 ^ 64) (hne : id ≠ 0x00)
    (hpre : Snappy.readPreamble rest.data.toList = .ok (size, tail))
    (hsize : MAX_MESSAGE_SIZE < size) :
    decodeMessage true (idE ++ rest) = .error (.tooLarge size) := by
  have hc : (true && id != 0x00) = true := by simpa using hne
  simp only [decodeMessage, decodeBody, splitFrame_append hid hlt, hc,
    messageData_tooLarge hpre hsize,
    bind, Except.bind]

/--
With Snappy, a message other than Hello that a reader accepts decompresses to at most 16 MiB.
-/
theorem size_le_of_decodeMessage {id : Nat} {idE rest : ByteArray} {m : Message}
    (hid : encode (Item.scalar id) = .ok idE) (hne : id ≠ 0x00)
    (h : decodeMessage true (idE ++ rest) = .ok m) :
    ∃ data, Snappy.decompress rest = .ok data ∧ data.size ≤ MAX_MESSAGE_SIZE := by
  -- The reader accepted the frame, so it accepted the ID, which is then below `2^64`.
  have hlt : id < 2 ^ 64 := by
    cases hs : splitFrame (idE ++ rest) with
    | error e => simp [decodeMessage, hs, bind, Except.bind] at h
    | ok p => exact lt_of_splitFrame_append hid hs
  have hc : (true && id != 0x00) = true := by simpa using hne
  simp only [decodeMessage, decodeBody, splitFrame_append hid hlt, hc, bind, Except.bind] at h
  cases hd : messageData true rest with
  | error e => simp [hd] at h
  | ok data => exact ⟨data, size_le_of_messageData hd⟩

/-! ## Snappy -/

/-- Two peers use Snappy exactly when both announce version 5 or more. -/
theorem snappyEnabled_iff {ours theirs : Nat} :
    snappyEnabled ours theirs = true ↔ 5 ≤ ours ∧ 5 ≤ theirs := by
  unfold snappyEnabled SNAPPY_VERSION
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Both peers reach the same answer on Snappy, whichever of them asks. -/
theorem snappyEnabled_comm (ours theirs : Nat) :
    snappyEnabled ours theirs = snappyEnabled theirs ours := by
  simp only [snappyEnabled, Bool.and_comm]

/-! ## Message IDs of the shared capabilities

The shared capabilities, in alphabetic order, take adjacent blocks of message IDs from `0x10` on.
-/

/-- Every offset is at least the first one. -/
theorem le_of_mem_messageOffsets (length : Capability → Nat) :
    ∀ (cs : List Capability) (start : Nat) (p : Capability × Nat),
      p ∈ messageOffsets length cs start → start ≤ p.2
  | [], _, _, h => by simp [messageOffsets] at h
  | c :: cs, start, p, h => by
    simp only [messageOffsets, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have := le_of_mem_messageOffsets length cs _ p h
      omega

/--
The ID blocks of the capabilities do not overlap.

Each capability's block `[offset, offset + length)` ends at or before the next one starts.
-/
theorem pairwise_messageOffsets (length : Capability → Nat) :
    ∀ (cs : List Capability) (start : Nat),
      (messageOffsets length cs start).Pairwise fun p q => p.2 + length p.1 ≤ q.2
  | [], _ => by simp [messageOffsets]
  | c :: cs, start => by
    simp only [messageOffsets, List.pairwise_cons]
    exact ⟨fun q hq => le_of_mem_messageOffsets length cs _ q hq,
      pairwise_messageOffsets length cs _⟩

/-- No shared capability takes a message ID of the "p2p" capability, below `0x10`. -/
theorem base_le_of_mem_sharedMessageOffsets {length : Capability → Nat}
    {ours theirs : List Capability}
    {p : Capability × Nat} (h : p ∈ sharedMessageOffsets length ours theirs) :
    BASE_PROTOCOL_LENGTH ≤ p.2 :=
  le_of_mem_messageOffsets length _ _ p h

/-- The ID blocks of the negotiated capabilities do not overlap. -/
theorem pairwise_sharedMessageOffsets (length : Capability → Nat) (ours theirs : List Capability) :
    (sharedMessageOffsets length ours theirs).Pairwise fun p q => p.2 + length p.1 ≤ q.2 :=
  pairwise_messageOffsets length _ _

/--
Each capability's first message ID is the start plus the number of IDs the ones before it need.

So the blocks follow each other with no gap, in the order of the list.
-/
theorem messageOffsets_eq (length : Capability → Nat) :
    ∀ (cs : List Capability) (start : Nat),
      messageOffsets length cs start =
        cs.mapIdx fun i c => (c, start + ((cs.take i).map length).sum)
  | [], _ => rfl
  | c :: cs, start => by
    simp only [messageOffsets, List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil,
      Nat.add_zero, List.take_succ_cons, List.map_cons, List.sum_cons, messageOffsets_eq length cs,
      Nat.add_assoc]

/-- The blocks take exactly the message IDs from the start on, below the start plus their total. -/
theorem exists_mem_messageOffsets_iff (length : Capability → Nat) (n : Nat) :
    ∀ (cs : List Capability) (start : Nat),
      (∃ p ∈ messageOffsets length cs start, p.2 ≤ n ∧ n < p.2 + length p.1) ↔
        start ≤ n ∧ n < start + (cs.map length).sum
  | [], _ => by simp [messageOffsets]
  | c :: cs, start => by
    simp only [messageOffsets, List.mem_cons, exists_eq_or_imp,
      exists_mem_messageOffsets_iff length n cs, List.map_cons, List.sum_cons]
    omega

/--
The shared capabilities take the message IDs from `0x10` on, in the order of their list.

Each one's first ID is `0x10` plus the number of IDs of the shared capabilities before it.
-/
theorem sharedMessageOffsets_eq (length : Capability → Nat) (ours theirs : List Capability) :
    sharedMessageOffsets length ours theirs =
      (sharedCapabilities ours theirs).mapIdx fun i c =>
        (c, 0x10 + (((sharedCapabilities ours theirs).take i).map length).sum) :=
  messageOffsets_eq length _ _

/-- The negotiated capabilities are the shared ones, in the order of their list. -/
theorem map_fst_sharedMessageOffsets (length : Capability → Nat) (ours theirs : List Capability) :
    (sharedMessageOffsets length ours theirs).map Prod.fst = sharedCapabilities ours theirs := by
  rw [sharedMessageOffsets_eq]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp

/--
The shared capabilities use exactly the message IDs from `0x10` on, below `0x10` plus their total.

Their total is the number of IDs that they need in all.

So no ID in that range is left unused.
-/
theorem exists_mem_sharedMessageOffsets_iff (length : Capability → Nat)
    (ours theirs : List Capability)
    (n : Nat) :
    (∃ p ∈ sharedMessageOffsets length ours theirs, p.2 ≤ n ∧ n < p.2 + length p.1) ↔
      0x10 ≤ n ∧ n < 0x10 + ((sharedCapabilities ours theirs).map length).sum :=
  exists_mem_messageOffsets_iff length n _ _

/--
A capability is negotiated exactly when both peers list it and share no higher version of its name.
-/
theorem mem_sharedCapabilities_iff {ours theirs : List Capability} {c : Capability} :
    c ∈ sharedCapabilities ours theirs ↔
      c ∈ ours ∧ c ∈ theirs ∧
        ∀ d ∈ ours, d ∈ theirs → d.name = c.name → d.version ≤ c.version := by
  simp only [sharedCapabilities, List.mem_mergeSort, List.mem_filter, List.mem_eraseDups,
    List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨fun ⟨⟨ho, ht⟩, h⟩ => ⟨ho, ht, fun d hd hd' hn => (h d ⟨hd, hd'⟩).resolve_left (· hn)⟩,
    fun ⟨ho, ht, h⟩ => ⟨⟨ho, ht⟩, fun d ⟨hd, hd'⟩ =>
      (em (d.name = c.name)).elim (fun hn => .inr (h d hd hd' hn)) .inl⟩⟩

/-- Every negotiated capability is in both lists, with the same name and version. -/
theorem mem_sharedCapabilities {ours theirs : List Capability} {c : Capability}
    (h : c ∈ sharedCapabilities ours theirs) : c ∈ ours ∧ c ∈ theirs :=
  ⟨(mem_sharedCapabilities_iff.mp h).1, (mem_sharedCapabilities_iff.mp h).2.1⟩

/-- The names of the negotiated capabilities strictly increase, byte by byte. -/
theorem pairwise_sharedCapabilities (ours theirs : List Capability) :
    (sharedCapabilities ours theirs).Pairwise
      fun a b => a.name.data.toList < b.name.data.toList := by
  have sorted : (sharedCapabilities ours theirs).Pairwise (Capability.nameLe · ·) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [Capability.nameLe, decide_eq_true_eq] at *
        exact List.le_trans hab hbc)
      (fun a b => by
        simpa [Capability.nameLe] using List.le_total a.name.data.toList b.name.data.toList) _
  have nodup : (sharedCapabilities ours theirs).Nodup :=
    ((Base.nodup_eraseDups _).filter _).perm (List.mergeSort_perm _ _).symm
  refine (sorted.and nodup).imp_of_mem fun {a b} ha hb ⟨hle, hne⟩ => ?_
  simp only [Capability.nameLe, decide_eq_true_eq] at hle
  refine (List.le_iff_lt_or_eq.mp hle).resolve_right fun heq => hne ?_
  -- Two negotiated capabilities of one name both have the highest version, so they are one.
  have hname : a.name = b.name := ByteArray.ext (Array.ext' heq)
  have ha := mem_sharedCapabilities_iff.mp ha
  have hb := mem_sharedCapabilities_iff.mp hb
  have hversion := Nat.le_antisymm (hb.2.2 a ha.1 ha.2.1 hname) (ha.2.2 b hb.1 hb.2.1 hname.symm)
  cases a
  cases b
  simp only at hname hversion
  rw [hname, hversion]

/-- Both peers negotiate the same capabilities in the same order, whichever of them asks. -/
theorem sharedCapabilities_comm (ours theirs : List Capability) :
    sharedCapabilities ours theirs = sharedCapabilities theirs ours := by
  have lt := pairwise_sharedCapabilities ours theirs
  have lt' := pairwise_sharedCapabilities theirs ours
  have ne : ∀ {a b : Capability}, a.name.data.toList < b.name.data.toList → a ≠ b :=
    fun hab e => List.lt_irrefl _ (e ▸ hab)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd hba (List.lt_asymm hab)) lt lt' ?_
  refine (List.perm_ext_iff_of_nodup (lt.imp ne) (lt'.imp ne)).mpr fun c => ?_
  simp only [mem_sharedCapabilities_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, fun d hd hd' => h₃ d hd' hd⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, fun d hd hd' => h₃ d hd' hd⟩⟩

/-- Both peers give each shared capability the same message IDs, whichever of them asks. -/
theorem sharedMessageOffsets_comm (length : Capability → Nat) (ours theirs : List Capability) :
    sharedMessageOffsets length ours theirs = sharedMessageOffsets length theirs ours := by
  rw [sharedMessageOffsets, sharedMessageOffsets, sharedCapabilities_comm]

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem P2pError.code_injective (e₁ e₂ : P2pError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective P2pError.code

end EthLib.Networking.Devp2p
