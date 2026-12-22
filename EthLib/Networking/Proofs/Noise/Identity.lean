module

public import EthLib.Networking.Noise.Identity
public import EthLib.Networking.Proofs.Noise
public import EthLib.Networking.Proofs.Libp2p.PeerId
public import EthLib.Networking.Proofs.Encoding.Protobuf

/-!
# Proofs: libp2p Noise authentication

Reading message 2 or 3 accepts only a payload signed over the static key the message carries.

The state then keeps that remote, so completion only returns it with the transport ciphers.
-/

public section

namespace EthLib.Networking.Noise

open EthLib.Cryptography.Secp256k1 (Fn)

/-- Successful authentication keeps the static key, and the fields of the decoded payload.

The signature verifies on that static key, and the public key decodes to the stored point. -/
theorem authenticatePayload_ok {staticKey : Key} {bytes : ByteArray} {remote : Remote}
    -- The payload `bytes` authenticates the static key, with the identity `remote`.
    (h : authenticatePayload staticKey bytes = .ok remote) :
    -- The remote keeps the static key that the payload authenticates.
    remote.staticKey = staticKey ∧
      -- The payload decodes to the encoded identity key, signature and extensions of the remote.
      decodePayload bytes =
        .ok { publicKey := remote.publicKey
              signature := remote.signature
              extensions := remote.extensions } ∧
      -- The identity key verifies the signature over the prefixed static key.
      Libp2p.verify remote.publicKey (signedStatic staticKey) remote.signature = true ∧
      -- The encoded identity key decodes back to the identity key of the remote.
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey := by
  unfold authenticatePayload at h
  cases hd : decodePayload bytes with
  | error error => simp [hd, bind, Except.bind] at h
  | ok p =>
    simp only [hd] at h
    dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at h
    split at h
    · rename_i hv
      split at h
      · rename_i key hk
        cases h
        have hpk : Remote.publicKey ⟨staticKey, key, p.signature, p.extensions⟩ = p.publicKey :=
          Proofs.Libp2p.PeerId.encodePublicKey_of_decodePublicKey hk
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [hpk]
        · rw [hpk]; exact hv
        · rw [hpk]; exact hk
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Completion returns the stored remote and the transport ciphers of the same state.

The remote has the remote static key of that state's handshake. -/
theorem complete_ok {s : Libp2pState} {remote : Remote} {send receive : CipherState}
    (h : complete s = .ok (remote, send, receive)) :
    s.remote = some remote ∧ s.handshake.remoteStatic = some remote.staticKey ∧
      transport s.handshake = .ok (send, receive) := by
  unfold complete at h
  cases ht : transport s.handshake with
  | error e => simp [ht, bind, Except.bind] at h
  | ok p =>
    obtain ⟨a, b⟩ := p
    cases hr : s.remote with
    | none => simp [ht, hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some r =>
      by_cases hk : s.handshake.remoteStatic = some r.staticKey
      · simp [ht, hr, hk, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hk, rfl⟩
      · simp [ht, hr, hk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Reading message 2 or 3 accepts only a payload signed over the static key the message carries. -/
theorem readLibp2p_authenticates {s next : Libp2pState} {message : ByteArray}
    -- Reading `message` from the state `s` succeeds with the state `next`.
    (h : readLibp2p s message = .ok next)
    -- The new state is not at message index 1, so the message read is message 2 or 3.
    (hindex : next.handshake.messageIndex ≠ 1) :
    -- The read returns a payload, and the new state holds a remote.
    ∃ payload remote,
      -- The XX read of `message` succeeds with the new handshake state and `payload`.
      readMessage s.handshake message = .ok (next.handshake, payload) ∧
      -- The new state keeps the remote of that payload.
      next.remote = some remote ∧
      -- The static key of the remote is the remote static key that the handshake stores.
      next.handshake.remoteStatic = some remote.staticKey ∧
      -- The payload decodes to the encoded identity key, signature and extensions of the remote.
      decodePayload payload =
        .ok { publicKey := remote.publicKey
              signature := remote.signature
              extensions := remote.extensions } ∧
      -- The identity key verifies the signature over the prefixed static key of the remote.
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      -- The encoded identity key decodes back to the identity key of the remote.
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey := by
  unfold readLibp2p at h
  cases hr : readMessage s.handshake message with
  | error error => simp [hr, bind, Except.bind] at h
  | ok result =>
    obtain ⟨handshake, payload⟩ := result
    simp only [hr] at h
    dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at h
    split at h
    · rename_i hone
      cases hd : decodePayload payload with
      | error error => simp [hd] at h
      | ok first =>
        simp only [hd] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases h
          exact absurd hone hindex
    · cases hs : handshake.remoteStatic with
      | none => simp [hs, requireKey] at h
      | some staticKey =>
        simp only [hs, requireKey] at h
        cases ha : authenticatePayload staticKey payload with
        | error error => simp [ha] at h
        | ok remote =>
          simp only [ha] at h
          cases h
          obtain ⟨hkey, hdecode, hverify, hpoint⟩ := authenticatePayload_ok ha
          subst hkey
          exact ⟨payload, remote, rfl, rfl, hs, hdecode, hverify, hpoint⟩

/-- Writing a libp2p message writes an XX message and keeps the remote. -/
theorem writeLibp2p_ok {s next : Libp2pState} {identitySecret : Fn}
    {extensions : Option ByteArray} {message : ByteArray}
    (h : writeLibp2p s identitySecret extensions = .ok (next, message)) :
    ∃ payload handshake, writeMessage s.handshake payload = .ok (handshake, message) ∧
      next = { s with handshake := handshake } := by
  unfold writeLibp2p at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (rename_i hw; cases h; exact ⟨_, _, hw, rfl⟩)
    | cases h

/-- Reading a libp2p message reads an XX message, and message 1 leaves no remote. -/
theorem readLibp2p_ok {s next : Libp2pState} {message : ByteArray}
    (h : readLibp2p s message = .ok next) :
    (∃ payload, readMessage s.handshake message = .ok (next.handshake, payload)) ∧
      (next.handshake.messageIndex = 1 → next.remote = none) := by
  unfold readLibp2p at h
  cases hr : readMessage s.handshake message with
  | error error => simp [hr, bind, Except.bind] at h
  | ok result =>
    obtain ⟨handshake, payload⟩ := result
    simp only [hr] at h
    dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at h
    split at h
    · cases hd : decodePayload payload with
      | error error => simp [hd] at h
      | ok first =>
        simp only [hd] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases h
          exact ⟨⟨payload, rfl⟩, fun _ => rfl⟩
    · rename_i hone
      cases hs : handshake.remoteStatic with
      | none => simp [hs, requireKey] at h
      | some staticKey =>
        simp only [hs, requireKey] at h
        cases ha : authenticatePayload staticKey payload with
        | error error => simp [ha] at h
        | ok remote =>
          simp only [ha] at h
          cases h
          exact ⟨⟨payload, rfl⟩, fun hindex => absurd hindex hone⟩

/-- A state that the libp2p functions produce from an initial state. -/
inductive Produced : Libp2pState → Prop where
  /-- An initial state. -/
  | init (initiator : Bool) (staticKey ephemeralKey : Key) :
    Produced (initializeLibp2p initiator staticKey ephemeralKey)
  /-- The state after a successful write. -/
  | write {s next : Libp2pState} {identitySecret : Fn} {extensions : Option ByteArray}
    {message : ByteArray} (hs : Produced s)
    (h : writeLibp2p s identitySecret extensions = .ok (next, message)) : Produced next
  /-- The state after a successful read. -/
  | read {s next : Libp2pState} {message : ByteArray} (hs : Produced s)
    (h : readLibp2p s message = .ok next) : Produced next

/-- In a produced state, the remote has the static key of the handshake.

Its signature verifies on that key, and its public key decodes to its point. -/
theorem Produced.remote_ok {s : Libp2pState} {remote : Remote} (hs : Produced s)
    (h : s.remote = some remote) :
    s.handshake.remoteStatic = some remote.staticKey ∧
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey := by
  induction hs generalizing remote with
  | init => simp [initializeLibp2p] at h
  | write _ hw ih =>
    obtain ⟨payload, handshake, hwm, rfl⟩ := writeLibp2p_ok hw
    obtain ⟨-, -, hstatic, -⟩ := writeMessage_ok hwm
    obtain ⟨h1, h2, h3⟩ := ih h
    exact ⟨hstatic.trans h1, h2, h3⟩
  | @read _ next _ _ hr _ =>
    by_cases hone : next.handshake.messageIndex = 1
    · simp [(readLibp2p_ok hr).2 hone] at h
    · obtain ⟨_, r, -, hrem, hstatic, -, hverify, hpoint⟩ := readLibp2p_authenticates hr hone
      rw [hrem] at h
      cases h
      exact ⟨hstatic, hverify, hpoint⟩

/-- A produced state holds a remote once the handshake has read the remote's static key.

The initiator reads it in message 2, and the responder in message 3. -/
theorem Produced.remote_isSome {s : Libp2pState} (hs : Produced s)
    (hindex : s.handshake.initiator = true ∧ 2 ≤ s.handshake.messageIndex ∨
      s.handshake.initiator = false ∧ s.handshake.messageIndex = 3) :
    s.remote.isSome := by
  induction hs with
  | init => simp [initializeLibp2p, initializeHandshake] at hindex
  | write _ hw ih =>
    obtain ⟨payload, handshake, hwm, rfl⟩ := writeLibp2p_ok hw
    obtain ⟨hi, hst, -, hphase⟩ := writeMessage_ok hwm
    simp only [hi, hst] at hindex
    apply ih
    rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hindex ⊢
  | @read _ next _ _ hr _ =>
    have hone : next.handshake.messageIndex ≠ 1 := by omega
    obtain ⟨_, r, -, hrem, -⟩ := readLibp2p_authenticates hr hone
    simp [hrem]

/-- Completion of a produced state after message 3 succeeds. -/
theorem Produced.complete_isOk {s : Libp2pState} (hs : Produced s)
    (hindex : s.handshake.messageIndex = 3) :
    (complete s).isOk := by
  have hsome := hs.remote_isSome (by cases s.handshake.initiator <;> simp [hindex])
  obtain ⟨remote, hr⟩ := Option.isSome_iff_exists.mp hsome
  simp [complete, transport, hindex, hr, (hs.remote_ok hr).1, bind, Except.bind, pure, Except.pure,
    Except.isOk, Except.toBool]

/-- Completion of a produced state returns the transport ciphers of its handshake.

The returned remote has the remote static key of that handshake.

Its signature verifies on that static key, and its public key decodes to its point. -/
theorem Produced.complete_authenticates {s : Libp2pState} {remote : Remote}
    {send receive : CipherState} (hs : Produced s)
    (h : complete s = .ok (remote, send, receive)) :
    transport s.handshake = .ok (send, receive) ∧
      s.handshake.remoteStatic = some remote.staticKey ∧
      Libp2p.verify remote.publicKey (signedStatic remote.staticKey) remote.signature = true ∧
      Libp2p.decodePublicKey remote.publicKey = .ok remote.identityKey := by
  obtain ⟨hrem, -, ht⟩ := complete_ok h
  obtain ⟨h1, h2, h3⟩ := hs.remote_ok hrem
  exact ⟨ht, h1, h2, h3⟩

/-! ## The handshake payload

The payload of [noise-libp2p, "The libp2p Handshake Payload"][payload] is a protobuf message.

Field 1 holds the identity key, field 2 its signature of the static key, and field 4 the extensions.

A reader keeps the last value of a singular field, and merges an embedded message by concatenation.

A value of fields 1, 2 or 4 with another wire type is skipped, like an unknown field.

So the reader is not strict: many byte strings decode to one payload.

[payload]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/noise/README.md#the-libp2p-handshake-payload
-/

open EthLib.Networking.Encoding.Protobuf (Record Value valuesOf records)
open EthLib.Networking.Proofs.Encoding.Protobuf (lenValues lenValues_append
  lenValues_singleton_self lenValues_singleton_of_ne records_serialize)

/-- The fold of the decoder keeps the last identity key and signature, and joins the extensions. -/
private theorem foldl_payload (rs : List Record) :
    -- The fold of the records `rs` into a payload, from the empty one, gives the payload below.
    rs.foldl (init := ({} : Payload)) (fun payload record =>
      match record with
      -- A length-delimited value of field 1 replaces the identity key.
      | ⟨1, .len value⟩ => { payload with publicKey := value }
      -- A length-delimited value of field 2 replaces the signature.
      | ⟨2, .len value⟩ => { payload with signature := value }
      -- A length-delimited value of field 4 is appended to the extensions.
      | ⟨4, .len value⟩ =>
        { payload with extensions := some (payload.extensions.getD .empty ++ value) }
      -- Any other record leaves the payload as it is.
      | _ => payload) =
    -- The identity key is the last length-delimited value of field 1, or empty without one.
    { publicKey := (lenValues rs 1).getLast?.getD .empty
      -- The signature is the last length-delimited value of field 2, or empty without one.
      signature := (lenValues rs 2).getLast?.getD .empty
      -- No length-delimited value in field 4 gives no extensions, else those joined in order.
      extensions :=
        if lenValues rs 4 = [] then none
        else some ((lenValues rs 4).foldl (· ++ ·) .empty) } := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, lenValues_append]
    have hgetD : (if lenValues rs 4 = [] then none
        else some ((lenValues rs 4).foldl (· ++ ·) ByteArray.empty)).getD ByteArray.empty =
        (lenValues rs 4).foldl (· ++ ·) ByteArray.empty := by
      by_cases h : lenValues rs 4 = [] <;> simp [h]
    rcases r with ⟨f, v⟩
    split
    · rename_i heq; simp only [Record.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      simp [lenValues_singleton_self, lenValues_singleton_of_ne]
    · rename_i heq; simp only [Record.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      simp [lenValues_singleton_self, lenValues_singleton_of_ne]
    · rename_i heq; simp only [Record.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      simp [lenValues_singleton_self, lenValues_singleton_of_ne, hgetD]
    · rename_i h1 h2 h4
      have hn : ∀ n, (∀ b, (⟨f, v⟩ : Record) ≠ ⟨n, .len b⟩) → lenValues [⟨f, v⟩] n = [] := by
        intro n hn
        cases v with
        | len b => exact lenValues_singleton_of_ne _ (fun h => hn b (by rw [h]))
        | _ => simp [lenValues, valuesOf]
      rw [hn 1 h1, hn 2 h2, hn 4 h4]
      simp

/-- The decoder accepts exactly the protobuf messages of at most 65535 bytes. -/
theorem decodePayload_eq_ok_iff {bytes : ByteArray} {p : Payload} :
    -- The decoder returns `p` exactly when the facts below hold.
    decodePayload bytes = .ok p ↔
      -- The input has at most 65535 bytes.
      bytes.size ≤ 65535 ∧
      -- The bytes parse as the protobuf records `rs`.
      ∃ rs, records bytes.data.toList = .ok rs ∧
      -- The identity key is the last length-delimited value of field 1, or empty without one.
      p = { publicKey := (lenValues rs 1).getLast?.getD .empty
            -- The signature is the last length-delimited value of field 2, or empty without one.
            signature := (lenValues rs 2).getLast?.getD .empty
            -- No length-delimited value in field 4 gives no extensions, else those joined in order.
            extensions :=
              if lenValues rs 4 = [] then none
              else some ((lenValues rs 4).foldl (· ++ ·) .empty) } := by
  by_cases hs : 65535 < bytes.size
  · simp [decodePayload, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · cases hr : records bytes.data.toList with
    | error e => simp [decodePayload, hs, hr, bind, Except.bind, Except.mapError]
    | ok rs =>
      have key : decodePayload bytes = .ok ⟨(lenValues rs 1).getLast?.getD .empty,
          (lenValues rs 2).getLast?.getD .empty, if lenValues rs 4 = [] then none
            else some ((lenValues rs 4).foldl (· ++ ·) .empty)⟩ := by
        simp only [decodePayload, hs, hr, ite_false, bind, Except.bind, Except.mapError, pure,
          Except.pure]
        exact congrArg Except.ok (foldl_payload rs)
      rw [key]
      constructor
      · intro h; cases h; exact ⟨by omega, rs, rfl, rfl⟩
      · rintro ⟨-, rs', h, rfl⟩; cases h; rfl

/-- The encoder writes the fields of the payload as protobuf, within 65535 bytes. -/
theorem encodePayload_eq_ok_iff {p : Payload} {bytes : ByteArray} :
    -- The encoder returns `bytes` exactly when the facts below hold.
    encodePayload p = .ok bytes ↔
      -- Each field is written as its protobuf tag byte, its length as a varint, then its bytes.
      bytes.data.toList =
        -- Field 1, the identity key, is always written first.
        0x0a :: Encoding.Varint.encode (UInt64.ofNat p.publicKey.size) ++ p.publicKey.data.toList ++
          -- Field 2, the signature, is always written second.
          0x12 :: Encoding.Varint.encode (UInt64.ofNat p.signature.size) ++
          p.signature.data.toList ++
          -- Field 4 is written only when there are extensions.
          p.extensions.toList.flatMap (fun e =>
            0x22 :: Encoding.Varint.encode (UInt64.ofNat e.size) ++ e.data.toList) ∧
        -- The encoding has at most 65535 bytes, so a longer one is refused.
        bytes.size ≤ 65535 := by
  have k1 : Encoding.Protobuf.encodeKey 1 2 = [0x0a] := by decide
  have k2 : Encoding.Protobuf.encodeKey 2 2 = [0x12] := by decide
  have k4 : Encoding.Protobuf.encodeKey 4 2 = [0x22] := by decide
  have hb : ∀ l : List UInt8, (Except.ok (⟨l.toArray⟩ : ByteArray) = (.ok bytes :
      Except NoiseError ByteArray)) ↔ bytes.data.toList = l := by
    intro l
    constructor
    · intro h; injection h with h; subst h; rfl
    · intro h; rcases bytes with ⟨d⟩; simp only at h; subst h; rfl
  have hs : bytes.size = bytes.data.toList.length := by rw [Array.length_toList]; rfl
  rcases p with ⟨pk, sig, _ | e⟩
  all_goals
    simp only [encodePayload, Encoding.Protobuf.serialize, Encoding.Protobuf.encodeRecords,
      Encoding.Protobuf.encodeRecord, Encoding.Protobuf.encodeValue,
      Encoding.Protobuf.Value.wireType, List.flatMap_cons, List.flatMap_nil, k1, k2, k4,
      Option.toList, Option.map, Option.getD,
      List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    split
    · rename_i h1
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq,
        false_iff, not_and]
      intro h; rw [hs, h]
      simp only [List.length_cons, List.length_append, ByteArray.size, Array.length_toList] at h1 ⊢
      omega
    split
    · rename_i h2
      simp only [pure, Except.pure, hb]
      constructor
      · intro h; refine ⟨h, ?_⟩; rw [hs, h]
        simp only [ByteArray.size, List.size_toArray] at h2; exact h2
      · exact fun h => h.1
    · rename_i h2
      simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_and]
      intro h; rw [hs, h]
      simp only [ByteArray.size, List.size_toArray] at h2; exact h2

/-- Decoding an encoded payload returns that payload. -/
theorem decodePayload_encodePayload {p : Payload} {bytes : ByteArray}
    (h : encodePayload p = .ok bytes) : decodePayload bytes = .ok p := by
  rcases p with ⟨pk, sig, _ | e⟩
  all_goals
    simp only [encodePayload] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    split at h
    · rename_i hs
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine decodePayload_eq_ok_iff.mpr ⟨hs, _, records_serialize ?_ (by omega), ?_⟩
      · simp [Encoding.Protobuf.maxField]
      · simp [lenValues, valuesOf]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The canonical protobuf records written for a handshake payload. -/
private def canonicalPayloadRecords (p : Payload) : List Encoding.Protobuf.Record :=
  { field := 1, value := .len p.publicKey } :: { field := 2, value := .len p.signature } ::
    p.extensions.toList.map fun ext => { field := 4, value := .len ext }

/-- Encoding the canonical records produces the payload wire bytes. -/
private theorem encodeRecords_canonicalPayloadRecords (p : Payload) :
    Encoding.Protobuf.encodeRecords (canonicalPayloadRecords p) =
      0x0a :: Encoding.Varint.encode (UInt64.ofNat p.publicKey.size) ++ p.publicKey.data.toList ++
        0x12 :: Encoding.Varint.encode (UInt64.ofNat p.signature.size) ++
        p.signature.data.toList ++
        p.extensions.toList.flatMap fun ext =>
          0x22 :: Encoding.Varint.encode (UInt64.ofNat ext.size) ++ ext.data.toList := by
  have k1 : Encoding.Protobuf.encodeKey 1 2 = [0x0a] := by decide
  have k2 : Encoding.Protobuf.encodeKey 2 2 = [0x12] := by decide
  have k4 : Encoding.Protobuf.encodeKey 4 2 = [0x22] := by decide
  rcases p with ⟨pk, sig, _ | ext⟩ <;>
    simp [canonicalPayloadRecords, Encoding.Protobuf.encodeRecords, Encoding.Protobuf.encodeRecord,
      Encoding.Protobuf.encodeValue, Encoding.Protobuf.Value.wireType, k1, k2, k4,
      Option.toList, List.append_assoc]

/-- Encoding a payload succeeds exactly when its serialized canonical records fit in 65535 bytes. -/
private theorem encodePayload_eq_ok_iff_serialize {p : Payload} {bytes : ByteArray} :
    encodePayload p = .ok bytes ↔
      bytes = Encoding.Protobuf.serialize (canonicalPayloadRecords p) ∧ bytes.size ≤ 65535 := by
  rw [encodePayload_eq_ok_iff, ← encodeRecords_canonicalPayloadRecords]
  constructor
  · rintro ⟨eqBytes, leSize⟩
    refine ⟨?_, leSize⟩
    rcases bytes with ⟨data⟩
    simp only [Encoding.Protobuf.serialize] at eqBytes ⊢
    exact congrArg ByteArray.mk (Array.ext' (by simpa using eqBytes))
  · rintro ⟨rfl, leSize⟩
    exact ⟨EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize _, leSize⟩

/-- A length-delimited record with valid field number and byte length is well formed. -/
private theorem lenRecord_wellFormed {n : Nat} {b : ByteArray}
    (pos : 0 < n) (leMax : n ≤ Encoding.Protobuf.maxField) (lt : b.size < 2 ^ 64) :
    ({ field := n, value := .len b } : Encoding.Protobuf.Record).WellFormed :=
  ⟨pos, leMax, lt⟩

/-- The canonical records of a payload that fits in 65535 bytes are well formed. -/
private theorem canonicalPayloadRecords_wellFormed {p : Payload}
    (leSize : (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size ≤ 65535) :
    ∀ r ∈ canonicalPayloadRecords p, r.WellFormed := by
  have ltSize : (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt leSize (by decide)
  intro r mem
  rcases p with ⟨pk, sig, _ | ext⟩
  · simp only [canonicalPayloadRecords, Option.toList, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 1) (b := pk)
          (by simp [canonicalPayloadRecords, Encoding.Protobuf.lenRecord]) ltSize)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 2) (b := sig)
          (by simp [canonicalPayloadRecords, Encoding.Protobuf.lenRecord]) ltSize)
  · simp only [canonicalPayloadRecords, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 1) (b := pk)
          (by simp [canonicalPayloadRecords, Encoding.Protobuf.lenRecord]) ltSize)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 2) (b := sig)
          (by simp [canonicalPayloadRecords, Encoding.Protobuf.lenRecord]) ltSize)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 4) (b := ext)
          (by simp [canonicalPayloadRecords, Encoding.Protobuf.lenRecord]) ltSize)

/-- Encoding a handshake payload is injective. -/
theorem encodePayload_injective {p1 p2 : Payload} {bytes : ByteArray}
    -- The first payload encodes to `bytes`.
    (h1 : encodePayload p1 = .ok bytes)
    -- The second payload encodes to the same `bytes`.
    (h2 : encodePayload p2 = .ok bytes) :
    -- The two payloads are equal.
    p1 = p2 := by
  have d1 := decodePayload_encodePayload h1
  have d2 := decodePayload_encodePayload h2
  rw [d1] at d2
  injection d2

/-- A 65535-byte accepted payload can fail re-encoding with message-too-long 65539. -/
theorem exists_decodePayload_encodePayload_too_long :
    -- There exist bytes and a payload that decodes from them but fails re-encoding at 65539 bytes.
    ∃ (bytes : ByteArray) (p : Payload),
      decodePayload bytes = .ok p ∧ encodePayload p = .error (.messageTooLong 65539) := by
  let ext : ByteArray := ⟨Array.replicate 65531 (0 : UInt8)⟩
  have extSize : ext.size = 65531 := by simp [ext, ByteArray.size]
  have varExt : Encoding.Varint.encode (UInt64.ofNat 65531) = [0xfb, 0xff, 0x03] := by decide
  have varZero : Encoding.Varint.encode (UInt64.ofNat 0) = [0x00] := by decide
  have k1 : Encoding.Protobuf.encodeKey 1 2 = [0x0a] := by decide
  have k2 : Encoding.Protobuf.encodeKey 2 2 = [0x12] := by decide
  have k4 : Encoding.Protobuf.encodeKey 4 2 = [0x22] := by decide
  let bytes := Encoding.Protobuf.serialize [{ field := 4, value := .len ext }]
  let payload : Payload := { publicKey := .empty, signature := .empty, extensions := some ext }
  have bytesSize : bytes.size = 65535 := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize]
    simp only [Encoding.Protobuf.encodeRecords, Encoding.Protobuf.encodeRecord,
      Encoding.Protobuf.encodeValue, Encoding.Protobuf.Value.wireType, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, k4, extSize, varExt, List.length_append,
      List.length_cons, List.length_nil]
    have extLen : ext.data.toList.length = 65531 := by
      rw [Array.length_toList]
      exact extSize
    omega
  have parsed : Encoding.Protobuf.records bytes.data.toList =
      .ok [{ field := 4, value := .len ext }] := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    apply EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords
    intro r mem
    simp only [List.mem_singleton] at mem
    subst mem
    exact lenRecord_wellFormed (by decide) (by decide) (by omega)
  have decoded : decodePayload bytes = .ok payload := by
    rw [decodePayload_eq_ok_iff]
    refine ⟨by omega, [{ field := 4, value := .len ext }], parsed, ?_⟩
    simp [payload, lenValues, Encoding.Protobuf.valuesOf, ByteArray.empty_append]
  have encSize :
      (Encoding.Protobuf.serialize
        [{ field := 1, value := .len .empty }, { field := 2, value := .len .empty },
          { field := 4, value := .len ext }]).size = 65539 := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize]
    have emptyLen : ByteArray.empty.data.toList.length = 0 := by decide
    have extLen : ext.data.toList.length = 65531 := by
      rw [Array.length_toList]
      exact extSize
    simp only [Encoding.Protobuf.encodeRecords, Encoding.Protobuf.encodeRecord,
      Encoding.Protobuf.encodeValue, Encoding.Protobuf.Value.wireType, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, k1, k2, k4, ByteArray.size_empty, extSize, varExt,
      varZero, List.length_append, List.length_cons, List.length_nil, emptyLen]
    omega
  have tooLong : encodePayload payload = .error (.messageTooLong 65539) := by
    have fieldsOk : ¬ (0 + 0 + 65531 > 65535) := by omega
    have overLimit : ¬ (65539 ≤ 65535) := by omega
    simp only [encodePayload, payload, Option.map, Option.getD, extSize, ByteArray.size_empty,
      fieldsOk, ite_false, encSize, overLimit, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  exact ⟨bytes, payload, decoded, tooLong⟩

/-- Reading a scalar of wire type 0 decodes a varint. -/
private theorem readScalar_zero (bytes : List UInt8) :
    Encoding.Protobuf.readScalar 0 bytes =
      (Encoding.Protobuf.readVarint bytes).map fun (v, rest) => (.varint v, rest) := rfl

/-- Reading a scalar of wire type 2 decodes a length-delimited byte array. -/
private theorem readScalar_two (bytes : List UInt8) :
    Encoding.Protobuf.readScalar 2 bytes =
      (Encoding.Protobuf.readLen bytes).map fun (b, rest) => (.len b, rest) := rfl

/-- Extra fuel does not change a successful protobuf record read. -/
private theorem readRecord_succ_of_ok {fuel : Nat} {bytes : List UInt8}
    {r : Encoding.Protobuf.Record} {rest : List UInt8}
    (h : Encoding.Protobuf.readRecord fuel bytes = .ok (r, rest)) :
    Encoding.Protobuf.readRecord (fuel + 1) bytes = .ok (r, rest) := by
  unfold Encoding.Protobuf.readRecord at h ⊢
  cases hk : Encoding.Protobuf.readKey bytes with
  | error e => simp [hk, bind, Except.bind] at h
  | ok res =>
    rcases res with ⟨field, wire, rest'⟩
    simp only [hk, bind, Except.bind] at h ⊢
    by_cases hw : wire = 3
    · simp only [hw, ite_true] at h ⊢
      cases hg : Encoding.Protobuf.skipGroup fuel [field] rest' with
      | error e => simp [hg] at h
      | ok after =>
        simp only [hg] at h
        rw [EthLib.Networking.Proofs.Encoding.Protobuf.skipGroup_succ_of_ok hg]
        exact h
    · simp only [hw, ite_false] at h ⊢
      exact h

/-- Extra fuel does not change a successful protobuf record loop. -/
private theorem records_go_succ_of_ok {fuel : Nat} {bytes : List UInt8}
    {acc rs : List Encoding.Protobuf.Record}
    (h : Encoding.Protobuf.records.go fuel bytes acc = .ok rs) :
    Encoding.Protobuf.records.go (fuel + 1) bytes acc = .ok rs := by
  induction fuel generalizing bytes acc with
  | zero =>
    cases bytes with
    | nil => simpa [Encoding.Protobuf.records.go] using h
    | cons _ _ => simp [Encoding.Protobuf.records.go] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [Encoding.Protobuf.records.go] using h
    | cons b bs =>
      unfold Encoding.Protobuf.records.go at h ⊢
      cases hr : Encoding.Protobuf.readRecord n (b :: bs) with
      | error e => simp [hr, bind, Except.bind] at h
      | ok res =>
        rcases res with ⟨r, rest⟩
        simp only [hr, bind, Except.bind] at h
        rw [readRecord_succ_of_ok hr]
        simp only [bind, Except.bind]
        exact ih h

/-- Shifting the accumulator of a successful protobuf record loop prepends its reverse. -/
private theorem records_go_acc {fuel : Nat} {bytes : List UInt8}
    {acc rs : List Encoding.Protobuf.Record}
    (h : Encoding.Protobuf.records.go fuel bytes [] = .ok rs) :
    Encoding.Protobuf.records.go fuel bytes acc = .ok (acc.reverse ++ rs) := by
  induction fuel generalizing bytes acc rs with
  | zero =>
    cases bytes with
    | nil =>
      simp only [Encoding.Protobuf.records.go, List.reverse_nil, Except.ok.injEq] at h
      subst h
      simp [Encoding.Protobuf.records.go]
    | cons _ _ => simp [Encoding.Protobuf.records.go] at h
  | succ n ih =>
    cases bytes with
    | nil =>
      simp only [Encoding.Protobuf.records.go, List.reverse_nil, Except.ok.injEq] at h
      subst h
      simp [Encoding.Protobuf.records.go]
    | cons b bs =>
      unfold Encoding.Protobuf.records.go at h ⊢
      cases hr : Encoding.Protobuf.readRecord n (b :: bs) with
      | error e => simp [hr, bind, Except.bind] at h
      | ok res =>
        rcases res with ⟨r, rest⟩
        simp only [hr, bind, Except.bind] at h ⊢
        cases h0 : Encoding.Protobuf.records.go n rest [] with
        | error e =>
          exfalso
          have accIndep : ∀ (k : Nat) (bs' : List UInt8)
              (a1 a2 out : List Encoding.Protobuf.Record),
              Encoding.Protobuf.records.go k bs' a1 = .ok out →
              ∃ out0, Encoding.Protobuf.records.go k bs' a2 = .ok out0 := by
            intro k
            induction k with
            | zero =>
              intro bs' a1 a2 out hout
              cases bs' with
              | nil => exact ⟨a2.reverse, rfl⟩
              | cons _ _ => simp [Encoding.Protobuf.records.go] at hout
            | succ m ihm =>
              intro bs' a1 a2 out hout
              cases bs' with
              | nil => exact ⟨a2.reverse, rfl⟩
              | cons x xs =>
                unfold Encoding.Protobuf.records.go at hout ⊢
                cases hr' : Encoding.Protobuf.readRecord m (x :: xs) with
                | error e' => simp [hr', bind, Except.bind] at hout
                | ok res' =>
                  rcases res' with ⟨r', rest'⟩
                  simp only [hr', bind, Except.bind] at hout ⊢
                  exact ihm rest' (r' :: a1) (r' :: a2) out hout
          obtain ⟨out0, hout0⟩ := accIndep n rest [r] [] rs h
          rw [h0] at hout0
          cases hout0
        | ok rs0 =>
          have h1 := ih (acc := [r]) h0
          rw [h1] at h
          injection h with h
          have h2 := ih (acc := r :: acc) h0
          rw [h2, ← h]
          simp [List.reverse_cons, List.append_assoc]

/-- The two-byte overlong varint `0x8a 0x00` decodes as field 1, wire type 2. -/
private theorem readKey_overlong_field1 (tail : List UInt8) :
    Encoding.Protobuf.readKey (0x8a :: 0x00 :: tail) = .ok (1, 2, tail) := by
  have hsplit : Encoding.Varint.split (0x8a :: 0x00 :: tail) = ([0x8a, 0x00], tail) := by
    unfold Encoding.Varint.split
    have hmax : Encoding.Varint.maxLength = 10 := rfl
    have hcont : Encoding.Varint.continuation = 128 := rfl
    rw [hmax, hcont]
    simp [List.take, List.findIdx_cons]
  have hgroups : Encoding.Varint.groups Encoding.Varint.maxLength [0x8a, 0x00] =
      .ok [0x8a, 0x00] := by
    rfl
  have hval : Encoding.Varint.valueOf [0x8a, 0x00] = 10 := by decide
  simp [Encoding.Protobuf.readKey, Encoding.Protobuf.readVarint, hsplit, hgroups, hval,
    Encoding.Protobuf.maxField, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The tag byte `0x18` decodes as unknown field 3, wire type 0. -/
private theorem readKey_unknown_field3 (tail : List UInt8) :
    Encoding.Protobuf.readKey (0x18 :: tail) = .ok (3, 0, tail) := by
  have hsplit : Encoding.Varint.split (0x18 :: tail) = ([0x18], tail) := by
    unfold Encoding.Varint.split
    have hmax : Encoding.Varint.maxLength = 10 := rfl
    have hcont : Encoding.Varint.continuation = 128 := rfl
    rw [hmax, hcont]
    simp [List.take, List.findIdx_cons]
  have hgroups : Encoding.Varint.groups Encoding.Varint.maxLength [0x18] = .ok [0x18] := by
    rfl
  have hval : Encoding.Varint.valueOf [0x18] = 24 := by decide
  simp [Encoding.Protobuf.readKey, Encoding.Protobuf.readVarint, hsplit, hgroups, hval,
    Encoding.Protobuf.maxField, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The byte `0x00` decodes as varint 0. -/
private theorem readVarint_zero (tail : List UInt8) :
    Encoding.Protobuf.readVarint (0x00 :: tail) = .ok (0, tail) := by
  have hsplit : Encoding.Varint.split (0x00 :: tail) = ([0x00], tail) := by
    unfold Encoding.Varint.split
    have hmax : Encoding.Varint.maxLength = 10 := rfl
    have hcont : Encoding.Varint.continuation = 128 := rfl
    rw [hmax, hcont]
    simp [List.take, List.findIdx_cons]
  have hgroups : Encoding.Varint.groups Encoding.Varint.maxLength [0x00] = .ok [0x00] := by
    rfl
  have hval : Encoding.Varint.valueOf [0x00] = 0 := by decide
  simp [Encoding.Protobuf.readVarint, hsplit, hgroups, hval, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- Prepending field 3 varint 0 adds that record in front of a decoded record stream. -/
private theorem records_prepend_unknown {bs : List UInt8} {rs : List Encoding.Protobuf.Record}
    (h : Encoding.Protobuf.records bs = .ok rs) :
    Encoding.Protobuf.records (0x18 :: 0x00 :: bs) =
      .ok ({ field := 3, value := .varint 0 } :: rs) := by
  unfold Encoding.Protobuf.records at h ⊢
  simp only [List.length_cons]
  unfold Encoding.Protobuf.records.go
  have hrr : Encoding.Protobuf.readRecord (bs.length + 1) (0x18 :: 0x00 :: bs) =
      .ok ({ field := 3, value := .varint 0 }, bs) := by
    simp [Encoding.Protobuf.readRecord, readKey_unknown_field3, readScalar_zero, readVarint_zero,
      bind, Except.bind, pure, Except.pure, Except.map]
  rw [hrr]
  simp only [bind, Except.bind]
  have hmono : Encoding.Protobuf.records.go (bs.length + 1) bs [] = .ok rs :=
    records_go_succ_of_ok h
  simpa using records_go_acc (acc := [{ field := 3, value := .varint 0 }]) hmono

/-- An overlong varint tag for field 1 yields a distinct encoding with the same record stream. -/
theorem decodePayload_malleable_overlong_varint {p : Payload} {b1 : ByteArray}
    -- The payload encodes to `b1`.
    (encoded : encodePayload p = .ok b1)
    -- One byte of headroom remains below the 65535-byte limit.
    (headroom : b1.size + 1 ≤ 65535) :
    -- A distinct non-canonical byte string has the same record stream and decodes to `p`.
    ∃ b2 : ByteArray,
      b2 ≠ b1 ∧
      Encoding.Protobuf.records b2.data.toList = Encoding.Protobuf.records b1.data.toList ∧
      decodePayload b2 = .ok p ∧
      ∀ other : Payload, encodePayload other ≠ .ok b2 := by
  obtain ⟨rfl, leSize⟩ := encodePayload_eq_ok_iff_serialize.mp encoded
  let tailRecs : List Encoding.Protobuf.Record :=
    { field := 2, value := .len p.signature } ::
      p.extensions.toList.map fun ext => { field := 4, value := .len ext }
  let tailBytes : List UInt8 :=
    Encoding.Protobuf.encodeValue 1 (.len p.publicKey) ++
      Encoding.Protobuf.encodeRecords tailRecs
  have k1 : Encoding.Protobuf.encodeKey 1 2 = [0x0a] := by decide
  have b1List : (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).data.toList =
      0x0a :: tailBytes := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    simp [canonicalPayloadRecords, tailRecs, tailBytes, Encoding.Protobuf.encodeRecords,
      Encoding.Protobuf.encodeRecord, Encoding.Protobuf.Value.wireType, k1]
  let b2 : ByteArray := ⟨(0x8a :: 0x00 :: tailBytes).toArray⟩
  have b2List : b2.data.toList = 0x8a :: 0x00 :: tailBytes := by simp [b2]
  have b1Size : (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size =
      tailBytes.length + 1 := by
    have eqLen := congrArg List.length b1List
    rw [Array.length_toList] at eqLen
    exact eqLen
  have b2Size : b2.size = (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size + 1 := by
    have h2 : b2.size = tailBytes.length + 2 := by
      change (0x8a :: 0x00 :: tailBytes).toArray.size = tailBytes.length + 2
      simp
    omega
  have neBytes : b2 ≠ Encoding.Protobuf.serialize (canonicalPayloadRecords p) := by
    intro eq
    have := congrArg ByteArray.size eq
    omega
  have hwf := canonicalPayloadRecords_wellFormed leSize
  have hwf1 : ({ field := 1, value := .len p.publicKey } : Encoding.Protobuf.Record).WellFormed :=
    hwf _ (List.mem_cons_self ..)
  have hwfTail : ∀ r ∈ tailRecs, r.WellFormed := fun r hr => hwf r (List.mem_cons_of_mem _ hr)
  have rec1 : Encoding.Protobuf.records
      (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).data.toList =
      .ok (canonicalPayloadRecords p) := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords hwf
  have rec2 : Encoding.Protobuf.records b2.data.toList = .ok (canonicalPayloadRecords p) := by
    rw [b2List]
    unfold Encoding.Protobuf.records
    simp only [List.length_cons]
    unfold Encoding.Protobuf.records.go
    have pkLt : p.publicKey.size < 2 ^ 64 := hwf1.2.2
    have readLenOk : Encoding.Protobuf.readLen tailBytes =
        .ok (p.publicKey, Encoding.Protobuf.encodeRecords tailRecs) :=
      EthLib.Networking.Proofs.Encoding.Protobuf.readLen_encodeValue pkLt
        (Encoding.Protobuf.encodeRecords tailRecs)
    have readOk : Encoding.Protobuf.readRecord (tailBytes.length + 1)
        (0x8a :: 0x00 :: tailBytes) =
        .ok ({ field := 1, value := .len p.publicKey },
          Encoding.Protobuf.encodeRecords tailRecs) := by
      simp [Encoding.Protobuf.readRecord, readKey_overlong_field1, readScalar_two, readLenOk,
        bind, Except.bind, pure, Except.pure, Except.map]
    rw [readOk]
    simp only [bind, Except.bind]
    have fuelOk : (Encoding.Protobuf.encodeRecords tailRecs).length ≤ tailBytes.length + 1 := by
      simp [tailBytes]
      omega
    have goOk := EthLib.Networking.Proofs.Encoding.Protobuf.records_go_encodeRecords hwfTail
      (tailBytes.length + 1) fuelOk [{ field := 1, value := .len p.publicKey }]
    simpa [canonicalPayloadRecords, tailRecs] using goOk
  have dec1 : decodePayload (Encoding.Protobuf.serialize (canonicalPayloadRecords p)) = .ok p :=
    decodePayload_encodePayload encoded
  have dec2 : decodePayload b2 = .ok p := by
    obtain ⟨_, rs, hrs, hp⟩ := decodePayload_eq_ok_iff.mp dec1
    rw [rec1] at hrs
    injection hrs with hrs
    subst hrs
    exact decodePayload_eq_ok_iff.mpr ⟨by omega, canonicalPayloadRecords p, rec2, hp⟩
  have notCanonical : ∀ other : Payload, encodePayload other ≠ .ok b2 := by
    intro other henc
    obtain ⟨b2Eq, _⟩ := encodePayload_eq_ok_iff.mp henc
    rw [b2List] at b2Eq
    simp only [List.cons_append, List.cons.injEq] at b2Eq
    exact absurd b2Eq.1 (by decide)
  exact ⟨b2, neBytes, by rw [rec2, rec1], dec2, notCanonical⟩

/-- Prepending an unknown field yields a distinct encoding that decodes to the same payload. -/
theorem decodePayload_malleable_unknown_field {b1 : ByteArray} {p : Payload}
    -- The bytes decode to `p`.
    (decoded : decodePayload b1 = .ok p)
    -- Two bytes of headroom remain below the 65535-byte limit.
    (headroom : b1.size + 2 ≤ 65535) :
    -- A distinct non-canonical byte string decodes to `p`.
    ∃ b2 : ByteArray,
      b2 ≠ b1 ∧ decodePayload b2 = .ok p ∧ ∀ other : Payload, encodePayload other ≠ .ok b2 := by
  obtain ⟨_, rs, hrs, hp⟩ := decodePayload_eq_ok_iff.mp decoded
  let b2 : ByteArray := ⟨(0x18 :: 0x00 :: b1.data.toList).toArray⟩
  have b2List : b2.data.toList = 0x18 :: 0x00 :: b1.data.toList := by simp [b2]
  have b2Size : b2.size = b1.size + 2 := by
    change (0x18 :: 0x00 :: b1.data.toList).toArray.size = b1.size + 2
    simp only [List.size_toArray, List.length_cons, Array.length_toList]
    rfl
  have neBytes : b2 ≠ b1 := by
    intro eq
    have := congrArg ByteArray.size eq
    omega
  have rec2 : Encoding.Protobuf.records b2.data.toList =
      .ok ({ field := 3, value := .varint 0 } :: rs) := by
    rw [b2List]
    exact records_prepend_unknown hrs
  have keepLen : ∀ n, n ≠ 3 →
      lenValues ({ field := 3, value := .varint 0 } :: rs) n = lenValues rs n := by
    intro n hn
    simp [lenValues, Encoding.Protobuf.valuesOf, Ne.symm hn]
  have dec2 : decodePayload b2 = .ok p := by
    rw [decodePayload_eq_ok_iff]
    refine ⟨by omega, { field := 3, value := .varint 0 } :: rs, rec2, ?_⟩
    rw [keepLen 1 (by decide), keepLen 2 (by decide), keepLen 4 (by decide)]
    exact hp
  have notCanonical : ∀ other : Payload, encodePayload other ≠ .ok b2 := by
    intro other henc
    obtain ⟨b2Eq, _⟩ := encodePayload_eq_ok_iff.mp henc
    rw [b2List] at b2Eq
    simp only [List.cons_append, List.cons.injEq] at b2Eq
    exact absurd b2Eq.1 (by decide)
  exact ⟨b2, neBytes, dec2, notCanonical⟩

/-- Shadowing field 1 yields a distinct encoding that decodes to the same payload. -/
theorem decodePayload_malleable_duplicate_field {p : Payload} {b1 : ByteArray}
    -- The payload encodes to `b1`.
    (encoded : encodePayload p = .ok b1)
    -- Two bytes of headroom remain below the 65535-byte limit.
    (headroom : b1.size + 2 ≤ 65535) :
    -- A distinct non-canonical byte string decodes to `p`.
    ∃ b2 : ByteArray,
      b2 ≠ b1 ∧ decodePayload b2 = .ok p ∧ ∀ other : Payload, encodePayload other ≠ .ok b2 := by
  obtain ⟨rfl, leSize⟩ := encodePayload_eq_ok_iff_serialize.mp encoded
  let rs2 : List Encoding.Protobuf.Record :=
    { field := 1, value := .len .empty } :: canonicalPayloadRecords p
  let b2 : ByteArray := Encoding.Protobuf.serialize rs2
  have k1 : Encoding.Protobuf.encodeKey 1 2 = [0x0a] := by decide
  have varZero : Encoding.Varint.encode (UInt64.ofNat 0) = [0x00] := by decide
  have emptyLen : ByteArray.empty.data.toList.length = 0 := by decide
  have b2Size : b2.size = (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size + 2 := by
    change (Encoding.Protobuf.serialize
        ({ field := 1, value := .len .empty } :: canonicalPayloadRecords p)).size =
      (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size + 2
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize,
      EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize]
    simp only [Encoding.Protobuf.encodeRecords, List.flatMap_cons, List.length_append,
      Encoding.Protobuf.encodeRecord, Encoding.Protobuf.encodeValue,
      Encoding.Protobuf.Value.wireType, k1, ByteArray.size_empty, varZero, List.length_cons,
      List.length_nil, emptyLen]
    omega
  have neBytes : b2 ≠ Encoding.Protobuf.serialize (canonicalPayloadRecords p) := by
    intro eq
    have := congrArg ByteArray.size eq
    omega
  have hwf : ∀ r ∈ rs2, r.WellFormed := by
    intro r mem
    simp only [rs2, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact lenRecord_wellFormed (by decide) (by decide) (by simp [ByteArray.size_empty])
    · exact canonicalPayloadRecords_wellFormed leSize r mem
  have rec2 : Encoding.Protobuf.records b2.data.toList = .ok rs2 := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords hwf
  have dec2 : decodePayload b2 = .ok p := by
    rw [decodePayload_eq_ok_iff]
    refine ⟨by omega, rs2, rec2, ?_⟩
    rcases p with ⟨pk, sig, _ | ext⟩ <;>
      simp [rs2, canonicalPayloadRecords, lenValues, Encoding.Protobuf.valuesOf]
  have notCanonical : ∀ other : Payload, encodePayload other ≠ .ok b2 := by
    intro other henc
    have decOther := decodePayload_encodePayload henc
    rw [dec2] at decOther
    injection decOther with eqP
    subst eqP
    rw [encoded] at henc
    injection henc with eqB
    exact neBytes eqB.symm
  exact ⟨b2, neBytes, dec2, notCanonical⟩

/-- Swapping fields 1 and 2 yields a distinct same-length encoding of the payload. -/
theorem decodePayload_malleable_swap {p : Payload} {b1 : ByteArray}
    -- The payload encodes to `b1`.
    (encoded : encodePayload p = .ok b1) :
    -- A distinct non-canonical byte string of the same length decodes to `p`.
    ∃ b2 : ByteArray,
      b2 ≠ b1 ∧
      b2.size = b1.size ∧
      decodePayload b2 = .ok p ∧
      ∀ other : Payload, encodePayload other ≠ .ok b2 := by
  obtain ⟨rfl, leSize⟩ := encodePayload_eq_ok_iff_serialize.mp encoded
  let rs2 : List Encoding.Protobuf.Record :=
    { field := 2, value := .len p.signature } :: { field := 1, value := .len p.publicKey } ::
      p.extensions.toList.map fun ext => { field := 4, value := .len ext }
  let b2 : ByteArray := Encoding.Protobuf.serialize rs2
  have b2Size : b2.size = (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size := by
    change (Encoding.Protobuf.serialize rs2).size =
      (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).size
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize,
      EthLib.Networking.Proofs.Encoding.Protobuf.size_serialize]
    simp only [rs2, canonicalPayloadRecords, Encoding.Protobuf.encodeRecords, List.flatMap_cons,
      List.length_append]
    omega
  have hwf : ∀ r ∈ rs2, r.WellFormed := by
    intro r mem
    apply canonicalPayloadRecords_wellFormed leSize
    simp only [rs2, canonicalPayloadRecords, List.mem_cons] at mem ⊢
    rcases mem with rfl | rfl | mem
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr mem)
  have rec2 : Encoding.Protobuf.records b2.data.toList = .ok rs2 := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords hwf
  have rec1 : Encoding.Protobuf.records
      (Encoding.Protobuf.serialize (canonicalPayloadRecords p)).data.toList =
      .ok (canonicalPayloadRecords p) := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords
      (canonicalPayloadRecords_wellFormed leSize)
  have neBytes : b2 ≠ Encoding.Protobuf.serialize (canonicalPayloadRecords p) := by
    intro eq
    have eqRec := congrArg (fun b => Encoding.Protobuf.records b.data.toList) eq
    rw [rec2, rec1] at eqRec
    injection eqRec with eqRec
    simp only [rs2, canonicalPayloadRecords, List.cons.injEq,
      Encoding.Protobuf.Record.mk.injEq] at eqRec
    exact absurd eqRec.1.1 (by decide)
  have dec2 : decodePayload b2 = .ok p := by
    rw [decodePayload_eq_ok_iff]
    refine ⟨by omega, rs2, rec2, ?_⟩
    rcases p with ⟨pk, sig, _ | ext⟩ <;>
      simp [rs2, lenValues, Encoding.Protobuf.valuesOf]
  have notCanonical : ∀ other : Payload, encodePayload other ≠ .ok b2 := by
    intro other henc
    have decOther := decodePayload_encodePayload henc
    rw [dec2] at decOther
    injection decOther with eqP
    subst eqP
    rw [encoded] at henc
    injection henc with eqB
    exact neBytes eqB.symm
  exact ⟨b2, neBytes, b2Size, dec2, notCanonical⟩

/-- Splitting field 4 into two records yields a distinct encoding of the payload. -/
theorem decodePayload_malleable_split_extensions {pk sig e1 e2 b1 : ByteArray}
    -- The payload with concatenated extensions encodes to `b1`.
    (encoded : encodePayload { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) } =
      .ok b1)
    -- The split-extension serialization fits in 65535 bytes.
    (fits : (Encoding.Protobuf.serialize
      [{ field := 1, value := .len pk }, { field := 2, value := .len sig },
        { field := 4, value := .len e1 }, { field := 4, value := .len e2 }]).size ≤ 65535) :
    -- The split-extension bytes differ from `b1` and decode to the same payload.
    Encoding.Protobuf.serialize
        [{ field := 1, value := .len pk }, { field := 2, value := .len sig },
          { field := 4, value := .len e1 }, { field := 4, value := .len e2 }] ≠ b1 ∧
      decodePayload (Encoding.Protobuf.serialize
        [{ field := 1, value := .len pk }, { field := 2, value := .len sig },
          { field := 4, value := .len e1 }, { field := 4, value := .len e2 }]) =
        .ok { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) } := by
  obtain ⟨rfl, leSize1⟩ := encodePayload_eq_ok_iff_serialize.mp encoded
  let rs2 : List Encoding.Protobuf.Record :=
    [{ field := 1, value := .len pk }, { field := 2, value := .len sig },
      { field := 4, value := .len e1 }, { field := 4, value := .len e2 }]
  have lt2 : (Encoding.Protobuf.serialize rs2).size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt fits (by decide)
  have hwf2 : ∀ r ∈ rs2, r.WellFormed := by
    intro r mem
    simp only [rs2, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 1) (b := pk)
          (by simp [rs2, Encoding.Protobuf.lenRecord]) lt2)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 2) (b := sig)
          (by simp [rs2, Encoding.Protobuf.lenRecord]) lt2)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 4) (b := e1)
          (by simp [rs2, Encoding.Protobuf.lenRecord]) lt2)
    · exact lenRecord_wellFormed (by decide) (by decide)
        (EthLib.Networking.Proofs.Encoding.Protobuf.size_lt_of_mem (n := 4) (b := e2)
          (by simp [rs2, Encoding.Protobuf.lenRecord]) lt2)
  have rec2 : Encoding.Protobuf.records (Encoding.Protobuf.serialize rs2).data.toList =
      .ok rs2 := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords hwf2
  have rec1 : Encoding.Protobuf.records
      (Encoding.Protobuf.serialize
        (canonicalPayloadRecords
          { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) })).data.toList =
      .ok (canonicalPayloadRecords
        { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) }) := by
    rw [EthLib.Networking.Proofs.Encoding.Protobuf.toList_serialize]
    exact EthLib.Networking.Proofs.Encoding.Protobuf.records_encodeRecords
      (canonicalPayloadRecords_wellFormed leSize1)
  have neBytes : Encoding.Protobuf.serialize rs2 ≠
      Encoding.Protobuf.serialize
        (canonicalPayloadRecords
          { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) }) := by
    intro eq
    have eqRec := congrArg (fun b => Encoding.Protobuf.records b.data.toList) eq
    rw [rec2, rec1] at eqRec
    injection eqRec with eqRec
    have eqLen := congrArg List.length eqRec
    simp [rs2, canonicalPayloadRecords] at eqLen
  have dec2 : decodePayload (Encoding.Protobuf.serialize rs2) =
      .ok { publicKey := pk, signature := sig, extensions := some (e1 ++ e2) } := by
    rw [decodePayload_eq_ok_iff]
    refine ⟨fits, rs2, rec2, ?_⟩
    simp [rs2, lenValues, Encoding.Protobuf.valuesOf, ByteArray.empty_append]
  exact ⟨neBytes, dec2⟩

end EthLib.Networking.Noise
