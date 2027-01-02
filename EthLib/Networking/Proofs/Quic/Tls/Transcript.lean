module

public import EthLib.Cryptography.Hash.Collision
public import EthLib.Networking.Quic.Tls.Transcript
public import EthLib.Networking.Proofs.Quic.Tls.Messages

/-!
# Proofs: handshake transcript bytes

Ordinary messages keep all received bytes.

A retry makes the replacement of [RFC 9846 §4.1][transcript].

Equal transcript hashes bind the message lists, or name a SHA-256 collision.

These results make no claim about message ordering beyond the retry or about authentication.

[transcript]: https://www.rfc-editor.org/rfc/rfc9846#section-4.1
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls

open Wire
open EthLib.Base EthLib.Cryptography.Hash

/-- The synthetic message has a four-byte header and a 32-byte hash. -/
theorem size_messageHash (clientHello : ByteArray) : (messageHash clientHello).size = 36 := by
  simp [messageHash]

/-- An ordinary message appends its received encoding without reconstructing its fields. -/
theorem append_eq_ok_of_not_retry (saved : Transcript) (encoded : ByteArray) (message : Message)
    (decoded : Wire.exact (decodeList 32) encoded.data.toList = .ok message)
    (ordinary : message.isRetry = false) :
    saved.append encoded = .ok { bytes := saved.bytes ++ encoded, retried := saved.retried } := by
  simp [Transcript.append, decoded, ordinary, bind, Except.bind, pure, Except.pure]

/-- The first retry replaces exactly ClientHello1 and then includes the received retry bytes. -/
theorem append_eq_ok_of_retry (saved : Transcript) (encoded : ByteArray) (message : Message)
    (decoded : Wire.exact (decodeList 32) encoded.data.toList = .ok message)
    (retry : message.isRetry = true) (first : saved.retried = false)
    (hello : singleClientHello saved.bytes = true) :
    saved.append encoded =
        .ok { bytes := messageHash saved.bytes ++ encoded, retried := true } := by
  simp [Transcript.append, decoded, retry, first, hello, Base.ensure,
    bind, Except.bind, pure, Except.pure]

/-- A second retry is rejected, regardless of its contents, RFC 9846 §4.2.4. -/
theorem append_error_of_retried (saved : Transcript) (encoded : ByteArray) (message : Message)
    (decoded : Wire.exact (decodeList 32) encoded.data.toList = .ok message)
    (retry : message.isRetry = true) (already : saved.retried = true) :
    saved.append encoded = .error .retry := by
  simp [Transcript.append, decoded, retry, already, Base.ensure, bind, Except.bind]

/-- A retry cannot replace a transcript other than one complete ClientHello. -/
theorem append_error_of_not_clientHello (saved : Transcript) (encoded : ByteArray)
    (message : Message) (decoded : Wire.exact (decodeList 32) encoded.data.toList = .ok message)
    (retry : message.isRetry = true) (notHello : singleClientHello saved.bytes = false) :
    saved.append encoded = .error .retry := by
  simp [Transcript.append, decoded, retry, notHello, Base.ensure, bind, Except.bind]

/-- Malformed or coalesced input cannot contribute bytes to a transcript. -/
theorem append_error_of_decode_error (saved : Transcript) (encoded : ByteArray) (error : Error)
    (rejected : Wire.exact (decodeList 32) encoded.data.toList = .error error) :
    saved.append encoded = .error error := by
  simp [Transcript.append, rejected, bind, Except.bind]

/-! ## Transcript hashes bind the messages -/

/-- Bytes that the transcript accepts as exactly one handshake message. -/
private def IsOneMessage (bytes : ByteArray) : Prop :=
  ∃ message : Message, exact (decodeList 32) bytes.data.toList = .ok message

/-- Bytes that read as exactly one message are the encoding of that message. -/
private theorem encodeList_of_exact {bytes : List UInt8} {message : Message}
    (read : exact (decodeList 32) bytes = .ok message) : encodeList 32 message = .ok bytes := by
  obtain ⟨encoded, written, same⟩ := decodeList_eq_ok_iff.mp ((exact_eq_ok_iff _ _ _).mp read)
  rw [List.append_nil] at same
  rw [same]
  exact written

/-- Two whole messages at the start of one byte string are the same bytes. -/
private theorem prefix_eq_of_exact {first second rest rest' : List UInt8}
    {message message' : Message} (read : exact (decodeList 32) first = .ok message)
    (read' : exact (decodeList 32) second = .ok message')
    (same : first ++ rest = second ++ rest') : first = second ∧ rest = rest' := by
  have decoded := decodeList_encodeList (encodeList_of_exact read) rest
  have decoded' := decodeList_encodeList (encodeList_of_exact read') rest'
  rw [same, decoded'] at decoded
  obtain ⟨sameMessage, sameRest⟩ := Prod.mk.inj (Except.ok.inj decoded)
  subst sameMessage
  exact ⟨(Except.ok.inj ((encodeList_of_exact read').symm.trans
    (encodeList_of_exact read))).symm, sameRest.symm⟩

/-- No handshake message has type 254, that of the synthetic message, RFC 9846 §4. -/
private theorem type_ne_messageHash (message : Message) : message.type ≠ 254 := by
  cases message <;> simp [Message.type]

/-- A whole message starts with its type byte. -/
private theorem eq_type_cons_of_exact {bytes : List UInt8} {message : Message}
    (read : exact (decodeList 32) bytes = .ok message) : ∃ tail, bytes = message.type :: tail := by
  have written := encodeList_of_exact read
  simp only [encodeList, bind_ok_iff] at written
  obtain ⟨body, _, framed⟩ := written
  rw [frameList_eq_ok _ _ (bound_of_frameList framed)] at framed
  exact ⟨_, (Except.ok.inj framed).symm⟩

/-- A whole message is not empty. -/
private theorem toList_ne_nil_of_isOneMessage {bytes : ByteArray} (one : IsOneMessage bytes) :
    bytes.data.toList ≠ [] := by
  obtain ⟨message, read⟩ := one
  obtain ⟨tail, same⟩ := eq_type_cons_of_exact read
  rw [same]
  exact List.cons_ne_nil _ _

/-- The bytes of a start followed by each piece in order. -/
private def appendAll (start : ByteArray) (pieces : List ByteArray) : ByteArray :=
  pieces.foldl (· ++ ·) start

/-- The bytes of the start, then of each piece, in order. -/
private theorem toList_appendAll (pieces : List ByteArray) (start : ByteArray) :
    (appendAll start pieces).data.toList =
      start.data.toList ++ (pieces.map (·.data.toList)).flatten := by
  induction pieces generalizing start with
  | nil => simp [appendAll]
  | cons piece rest ih =>
    have step : appendAll start (piece :: rest) = appendAll (start ++ piece) rest := rfl
    rw [step, ih, ByteArray.data_append, Array.toList_append]
    simp [List.append_assoc]

/-- Two lists of whole messages with the same concatenation are the same list. -/
private theorem eq_of_flatten_eq : ∀ (first second : List ByteArray),
    (∀ bytes ∈ first, IsOneMessage bytes) → (∀ bytes ∈ second, IsOneMessage bytes) →
    (first.map (·.data.toList)).flatten = (second.map (·.data.toList)).flatten →
      first = second := by
  intro first
  induction first with
  | nil =>
    intro second _ ones' same
    cases second with
    | nil => rfl
    | cons bytes' rest' =>
      exfalso
      have nonempty := toList_ne_nil_of_isOneMessage (ones' bytes' List.mem_cons_self)
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at same
      exact nonempty (List.append_eq_nil_iff.mp same.symm).1
  | cons bytes rest ih =>
    intro second ones ones' same
    cases second with
    | nil =>
      exfalso
      have nonempty := toList_ne_nil_of_isOneMessage (ones bytes List.mem_cons_self)
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at same
      exact nonempty (List.append_eq_nil_iff.mp same).1
    | cons bytes' rest' =>
      simp only [List.map_cons, List.flatten_cons] at same
      obtain ⟨message, read⟩ := ones bytes List.mem_cons_self
      obtain ⟨message', read'⟩ := ones' bytes' List.mem_cons_self
      obtain ⟨sameHead, sameRest⟩ := prefix_eq_of_exact read read' same
      have sameBytes : bytes = bytes' := ByteArray.ext (Array.toList_inj.mp sameHead)
      subst sameBytes
      rw [ih rest' (fun m hm => ones m (List.mem_cons_of_mem _ hm))
        (fun m hm => ones' m (List.mem_cons_of_mem _ hm)) sameRest]

/-- The two ways a message enters the transcript: appended, or after the retry replacement. -/
private theorem append_cases {saved after : Transcript} {encoded : ByteArray}
    (appended : saved.append encoded = .ok after) :
    IsOneMessage encoded ∧
      (after = { bytes := saved.bytes ++ encoded, retried := saved.retried } ∨
       (saved.retried = false ∧ singleClientHello saved.bytes = true ∧
        after = { bytes := messageHash saved.bytes ++ encoded, retried := true })) := by
  cases decoded : exact (decodeList 32) encoded.data.toList with
  | error error =>
    rw [append_error_of_decode_error saved encoded error decoded] at appended
    cases appended
  | ok message =>
    refine ⟨⟨message, decoded⟩, ?_⟩
    cases retry : message.isRetry with
    | false =>
      rw [append_eq_ok_of_not_retry saved encoded message decoded retry] at appended
      exact .inl (Except.ok.inj appended).symm
    | true =>
      cases already : saved.retried with
      | true =>
        rw [append_error_of_retried saved encoded message decoded retry already] at appended
        cases appended
      | false =>
        cases hello : singleClientHello saved.bytes with
        | false =>
          rw [append_error_of_not_clientHello saved encoded message decoded retry hello] at appended
          cases appended
        | true =>
          rw [append_eq_ok_of_retry saved encoded message decoded retry already hello] at appended
          exact .inr ⟨rfl, rfl, (Except.ok.inj appended).symm⟩

/-- Bytes that are one ClientHello are one whole message. -/
private theorem isOneMessage_of_singleClientHello {bytes : ByteArray}
    (hello : singleClientHello bytes = true) : IsOneMessage bytes := by
  cases decoded : exact (decodeList 32) bytes.data.toList with
  | error error => simp [singleClientHello, decoded] at hello
  | ok message => exact ⟨message, decoded⟩

/-- Appending messages from any transcript: plain concatenation, or one retry replacement. -/
private theorem foldlM_append_cases : ∀ (messages : List ByteArray) (start after : Transcript),
    -- Appending the messages to `start` gives `after`.
    messages.foldlM Transcript.append start = .ok after →
    -- Each message is one whole message,
    (∀ bytes ∈ messages, IsOneMessage bytes) ∧
    -- and either the bytes are concatenated,
    ((after.retried = start.retried ∧ after.bytes = appendAll start.bytes messages) ∨
     -- or a retry replaced the single ClientHello before it by its hash.
     (start.retried = false ∧ after.retried = true ∧ ∃ before retry rest,
        messages = before ++ retry :: rest ∧
        singleClientHello (appendAll start.bytes before) = true ∧
        after.bytes = appendAll (messageHash (appendAll start.bytes before) ++ retry) rest)) := by
  intro messages
  induction messages with
  | nil =>
    intro start after built
    cases Except.ok.inj built
    exact ⟨fun _ absent => absurd absent List.not_mem_nil, .inl ⟨rfl, rfl⟩⟩
  | cons bytes rest ih =>
    intro start after built
    rw [List.foldlM_cons] at built
    obtain ⟨middle, first, more⟩ := bind_ok_iff.mp built
    obtain ⟨one, cases⟩ := append_cases first
    obtain ⟨ones, restCases⟩ := ih middle after more
    refine ⟨fun x mem => ?_, ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact one
      · exact ones x mem
    · rcases cases with rfl | ⟨fresh, hello, rfl⟩
      · rcases restCases with ⟨sameRetried, sameBytes⟩ |
          ⟨fresh, retried, before, retry, tail, split, hello, bytesEq⟩
        · exact .inl ⟨sameRetried, sameBytes⟩
        · exact .inr ⟨fresh, retried, bytes :: before, retry, tail, by rw [split]; rfl, hello,
            bytesEq⟩
      · rcases restCases with ⟨sameRetried, sameBytes⟩ | ⟨already, _⟩
        · exact .inr ⟨fresh, sameRetried, [], bytes, rest, rfl, hello, sameBytes⟩
        · exact Bool.noConfusion already

/-- A transcript concatenates its messages, or hashes the first ClientHello in place on retry. -/
private theorem transcript_cases {messages : List ByteArray} {built : Transcript}
    (builtMessages : transcript messages = .ok built) :
    (∀ bytes ∈ messages, IsOneMessage bytes) ∧
    ((built.retried = false ∧ built.bytes = appendAll ByteArray.empty messages) ∨
     (built.retried = true ∧ ∃ hello retry rest, messages = hello :: retry :: rest ∧
        built.bytes = appendAll (messageHash hello ++ retry) rest)) := by
  obtain ⟨ones, cases⟩ := foldlM_append_cases messages {} built builtMessages
  refine ⟨ones, ?_⟩
  rcases cases with ⟨sameRetried, sameBytes⟩ |
    ⟨_, retried, before, retry, rest, split, hello, bytesEq⟩
  · exact .inl ⟨sameRetried, sameBytes⟩
  · right
    refine ⟨retried, ?_⟩
    have onesBefore : ∀ bytes ∈ before, IsOneMessage bytes :=
      fun bytes mem => ones bytes (by rw [split]; exact List.mem_append_left _ mem)
    have one := isOneMessage_of_singleClientHello hello
    cases before with
    | nil => exact absurd rfl (toList_ne_nil_of_isOneMessage one)
    | cons first others =>
      obtain ⟨message, read⟩ := one
      obtain ⟨message', read'⟩ := onesBefore first List.mem_cons_self
      have joined : (appendAll ByteArray.empty (first :: others)).data.toList ++ [] =
          first.data.toList ++ (others.map (·.data.toList)).flatten := by
        rw [toList_appendAll]
        simp
      obtain ⟨sameFirst, noOthers⟩ := prefix_eq_of_exact read read' joined
      have empty : others = [] := by
        cases others with
        | nil => rfl
        | cons other more =>
          exfalso
          have nonempty := toList_ne_nil_of_isOneMessage
            (onesBefore other (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.map_cons, List.flatten_cons] at noOthers
          exact nonempty (List.append_eq_nil_iff.mp noOthers.symm).1
      subst empty
      have single : appendAll ByteArray.empty [first] = first :=
        ByteArray.ext (Array.toList_inj.mp sameFirst)
      refine ⟨first, retry, rest, split, ?_⟩
      rw [bytesEq, single]

/-- The synthetic message: its four header bytes, then the hash of the first ClientHello. -/
private theorem toList_messageHash (hello : ByteArray) :
    (messageHash hello).data.toList = [254, 0, 0, 32] ++ (Sha256.hash32 hello).toList := by
  show (([254, 0, 0, 32] : List UInt8).toByteArray ++
    Base.bytesOfVector (Sha256.hash32 hello)).data.toList = _
  rw [ByteArray.data_append, Array.toList_append]
  rfl

/-- Equal hashes of RFC 9846 §4.1 transcripts bind the messages, or name a SHA-256 collision.

From 2^61 bytes on, the hash function is not SHA-256, FIPS 180-4 §1. -/
theorem transcript_hash_binding {first second : List ByteArray} {built built' : Transcript}
    -- The first message list builds the transcript `built`.
    (builtFirst : transcript first = .ok built)
    -- The second message list builds the transcript `built'`.
    (builtSecond : transcript second = .ok built')
    -- Both transcripts have the same SHA-256 hash.
    (sameHash : built.hash = built'.hash) :
    -- Either the two message lists are equal,
    first = second ∨
      -- or the two transcripts collide under SHA-256,
      IsCollision Sha256.hash32 (built.bytes, built'.bytes) ∨
      -- or both retried, and the lists differ only in their first messages, which collide.
      (built.retried = true ∧ built'.retried = true ∧ ∃ hello hello' rest,
        first = hello :: rest ∧ second = hello' :: rest ∧
        IsCollision Sha256.hash32 (hello, hello')) := by
  by_cases sameBytes : built.bytes = built'.bytes
  case neg => exact .inr (.inl ⟨sameBytes, sameHash⟩)
  obtain ⟨ones, cases⟩ := transcript_cases builtFirst
  obtain ⟨ones', cases'⟩ := transcript_cases builtSecond
  have sameList : built.bytes.data.toList = built'.bytes.data.toList := by rw [sameBytes]
  rcases cases with ⟨_, bytesEq⟩ | ⟨retried, hello, retry, rest, split, bytesEq⟩ <;>
    rcases cases' with ⟨_, bytesEq'⟩ | ⟨retried', hello', retry', rest', split', bytesEq'⟩
  · rw [bytesEq, bytesEq', toList_appendAll, toList_appendAll] at sameList
    exact .inl (eq_of_flatten_eq first second ones ones' (List.append_cancel_left sameList))
  · -- A plain transcript starts with a message type, a retried one with the type 254.
    exfalso
    rw [bytesEq, bytesEq', toList_appendAll, toList_appendAll, ByteArray.data_append,
      Array.toList_append, toList_messageHash] at sameList
    cases first with
    | nil => simp at sameList
    | cons bytes rest =>
      obtain ⟨message, read⟩ := ones bytes List.mem_cons_self
      obtain ⟨tail, same⟩ := eq_type_cons_of_exact read
      have heads := congrArg List.head? sameList
      simp [same] at heads
      exact type_ne_messageHash message heads
  · exfalso
    rw [bytesEq, bytesEq', toList_appendAll, toList_appendAll, ByteArray.data_append,
      Array.toList_append, toList_messageHash] at sameList
    cases second with
    | nil => simp at sameList
    | cons bytes rest =>
      obtain ⟨message, read⟩ := ones' bytes List.mem_cons_self
      obtain ⟨tail, same⟩ := eq_type_cons_of_exact read
      have heads := congrArg List.head? sameList
      simp [same] at heads
      exact type_ne_messageHash message heads.symm
  · -- Both retried: the hashes of the first ClientHellos match, and the rest is equal.
    rw [bytesEq, bytesEq', toList_appendAll, toList_appendAll, ByteArray.data_append,
      ByteArray.data_append, Array.toList_append, Array.toList_append, toList_messageHash,
      toList_messageHash] at sameList
    simp only [List.append_assoc] at sameList
    obtain ⟨sameDigest, sameTail⟩ :=
      List.append_inj (List.append_cancel_left sameList) (by simp)
    have sameTails : retry :: rest = retry' :: rest' :=
      eq_of_flatten_eq (retry :: rest) (retry' :: rest')
        (fun bytes mem => ones bytes (by rw [split]; exact List.mem_cons_of_mem _ mem))
        (fun bytes mem => ones' bytes (by rw [split']; exact List.mem_cons_of_mem _ mem))
        (by simpa using sameTail)
    by_cases sameHello : hello = hello'
    · exact .inl (by rw [split, split', sameHello, sameTails])
    · exact .inr (.inr ⟨retried, retried', hello, hello', retry :: rest, split,
        by rw [split', sameTails], sameHello, Vector.toList_inj.mp sameDigest⟩)

end EthLib.Networking.Quic.Tls
