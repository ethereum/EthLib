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
  lenValues_singleton_self lenValues_singleton_of_ne records_encodeRecord_append
  records_serialize)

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

/-- The decoder skips a record with no value for fields 1, 2 and 4 before an accepted payload. -/
theorem decodePayload_encodeRecord_append {bytes : ByteArray} {p : Payload} {r : Record}
    -- The bytes decode to `p`.
    (decoded : decodePayload bytes = .ok p)
    -- The record is well formed.
    (wf : r.WellFormed)
    -- It holds no length-delimited value of fields 1, 2 and 4: another field or wire type.
    (skipped : ∀ n ∈ [1, 2, 4], lenValues [r] n = [])
    -- The record and the bytes have at most 65535 bytes, the limit of the decoder.
    (fits : (Encoding.Protobuf.encodeRecord r).length + bytes.size ≤ 65535) :
    -- The record followed by the bytes decodes to `p` too.
    decodePayload ⟨(Encoding.Protobuf.encodeRecord r ++ bytes.data.toList).toArray⟩ = .ok p := by
  obtain ⟨-, rs, hrs, rfl⟩ := decodePayload_eq_ok_iff.mp decoded
  have skip : ∀ n ∈ [1, 2, 4], lenValues (r :: rs) n = lenValues rs n := fun n hn => by
    rw [← List.singleton_append, lenValues_append, skipped n hn, List.nil_append]
  refine decodePayload_eq_ok_iff.mpr ⟨?_, r :: rs, ?_, ?_⟩
  · have size : bytes.data.size = bytes.size := rfl
    change (Encoding.Protobuf.encodeRecord r ++ bytes.data.toList).toArray.size ≤ 65535
    simp only [List.size_toArray, List.length_append, Array.length_toList]
    omega
  · simpa using records_encodeRecord_append wf hrs
  · rw [skip 1 (by simp), skip 2 (by simp), skip 4 (by simp)]

end EthLib.Networking.Noise
