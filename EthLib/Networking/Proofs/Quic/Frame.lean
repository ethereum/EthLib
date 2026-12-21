module

public import EthLib.Networking.Quic.Frame
public import EthLib.Networking.Proofs.Quic.Packet

/-!
# Proofs: QUIC frames

The wire readers recover frame fields without consuming the following frame.

An ACK frame is well formed exactly when no packet number it acknowledges is negative.

Equivalently, its total descent is at most Largest Acknowledged.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Frame

open Wire
open EthLib.Networking.Encoding.ByteReader (bytes_append uint_encode require_true)

/-- Reading optional fields undoes writing them. -/
theorem optional_encode (value : Option Varint) (rest : List UInt8) :
    optional value.isSome (encodeOptional value ++ rest) = .ok (value, rest) := by
  cases value <;>
    simp only [optional, encodeOptional, Option.isSome, Bool.false_eq_true, ↓reduceIte,
      bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
      List.nil_append, varint_encode]

/-- The additional ACK ranges decode in the same order in which they were written. -/
theorem ranges_encode (values : List AckRange) (rest : List UInt8) :
    ranges values.length (encodeRanges values ++ rest) = .ok (values, rest) := by
  unfold encodeRanges
  induction values with
  | nil => rfl
  | cons value tail ih =>
    rcases value with ⟨gap, count⟩
    simp only [ranges, List.flatMap_cons, List.length_cons,
      List.append_assoc, bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
      varint_encode, ih]

/-- A decoded frame passes validation and is allowed in the packet type. -/
private theorem checks_of_decodeList {packet : Packet.PacketType} {input rest : List UInt8}
    {frame : Frame} (h : decodeList packet input = .ok (frame, rest)) :
    validate frame = .ok () ∧ frame.allowed packet = true := by
  simp only [decodeList, bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure] at h
  cases hb : byte input with
  | error e => simp [hb] at h
  | ok first =>
    rcases first with ⟨kind, tail⟩
    simp only [hb] at h
    cases hd : decodeBody kind.toNat tail with
    | error e => simp [hd, Except.mapError] at h
    | ok decoded =>
      rcases decoded with ⟨f, tail'⟩
      simp only [hd, Except.mapError] at h
      cases hv : validate f with
      | error e =>
        simp only [StateT.lift, bind, hv, Except.bind] at h
        contradiction
      | ok u =>
        cases u
        simp only [StateT.lift, bind, pure, hv, Except.bind, Except.pure] at h
        by_cases allowed : f.allowed packet = true
        · simp only [require, Encoding.ByteReader.require, allowed, ↓reduceIte, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hv, allowed⟩
        · simp only [require, Encoding.ByteReader.require, allowed] at h
          contradiction

/-- A forbidden frame cannot be accepted, regardless of its field bytes. -/
theorem allowed_of_decodeList {packet : Packet.PacketType} {input rest : List UInt8}
    {frame : Frame} (h : decodeList packet input = .ok (frame, rest)) :
    frame.allowed packet = true :=
  (checks_of_decodeList h).2

/-- A type that Table 3 forbids cannot be decoded as that frame. -/
theorem decodeList_ne_ok_of_not_allowed (packet : Packet.PacketType) (frame : Frame)
    (input rest : List UInt8) (h : frame.allowed packet = false) :
    decodeList packet input ≠ .ok (frame, rest) := by
  intro accepted
  have := allowed_of_decodeList accepted
  simp [h] at this

/-- A frame without an explicit data length ends its packet. -/
def permitsFollowingList (frame : Frame) (rest : List UInt8) : Prop :=
  match frame with
  | .stream _ _ false _ _ => rest = []
  | _ => True

attribute [local simp] bind pure StateT.bind StateT.pure Except.bind Except.pure
attribute [local simp] List.append_assoc Frame.type encodeBodyList decodeBody checkedVarint
attribute [local simp] optional_encode vector_encode ranges_encode blob_byteArray_encode
attribute [local simp] Base.toByteArray_data_toList

/-- Frame fields round trip, with trailing bytes except after a STREAM without LEN. -/
theorem decodeBody_encodeBodyList (frame : Frame) (rest : List UInt8) (valid : frame.Valid)
    (follows : permitsFollowingList frame rest) :
    (encodeBodyList frame >>= fun data => decodeBody frame.type (data ++ rest)) =
      .ok (frame, rest) := by
  cases frame with
  | padding => rfl
  | ping => rfl
  | handshakeDone => rfl
  | ack a =>
    rcases a with ⟨largest, delay, firstRange, rs, ecn⟩
    have countBound : rs.length < 2 ^ 62 := valid.1
    cases ecn <;> simp [ackFields, countBound]
  | resetStream id code size => simp
  | stopSending id code => simp
  | crypto offset data =>
    have bound : data.size < 2 ^ 62 := by
      have := valid
      dsimp only [Frame.Valid] at this
      omega
    simp [encodeBlob, bound]
  | newToken token => simp [encodeBlob, valid.2]
  | stream id offset lengthPresent fin data =>
    have bound : data.size < 2 ^ 62 := by
      have := valid
      dsimp only [Frame.Valid] at this
      omega
    cases offset <;> cases lengthPresent <;> cases fin <;>
      simp_all [permitsFollowingList, encodeOptional, optional, encodeBlob, blob, remainder]
  | maxData n => simp
  | maxStreamData id n => simp
  | maxStreams u n => cases u <;> simp
  | dataBlocked n => simp
  | streamDataBlocked id n => simp
  | streamsBlocked u n => cases u <;> simp
  | newConnectionId seq retire cid token =>
    simp only [encodeBodyList, Frame.type, decodeBody]
    have hcid : cid.size ≤ 255 := by have := valid.2.1; omega
    simp [Packet.connectionId_encode cid _ 255 hcid (by decide)]
  | retireConnectionId n => simp
  | pathChallenge data => simp
  | pathResponse data => simp
  | connectionClose code frameType reason =>
    have bound : reason.size < 2 ^ 62 := valid
    cases frameType <;> simp [encodeOptional, optional, encodeBlob, bound]

/-- Every version 1 frame type fits its required single-byte representation. -/
theorem type_lt (frame : Frame) : frame.type < 64 := by
  cases frame <;> simp only [Frame.type] <;> (try split_ifs) <;> omega

/-- Successful validation implies the frame's format constraints. -/
theorem valid_of_validate {frame : Frame} (accepted : validate frame = .ok ()) : frame.Valid := by
  by_cases valid : frame.Valid
  · exact valid
  · simp [validate, valid] at accepted

/-- A decoded frame meets every format constraint, RFC 9000 §19. -/
theorem valid_of_decodeList {packet : Packet.PacketType} {input rest : List UInt8}
    {frame : Frame} (h : decodeList packet input = .ok (frame, rest)) : frame.Valid :=
  valid_of_validate (checks_of_decodeList h).1

/-- The ACK ranges after the first one, each as its largest and smallest packet number.

They start from the smallest packet number of the range before them.

The numbers are integers, so a range of an invalid frame can reach below 0.
-/
def ackedRangesFrom : Int → List AckRange → List (Int × Int)
  | _, [] => []
  | smallest, (gap, length) :: rest =>
    -- The largest packet number of a range is its gap plus two below `smallest`.
    --
    -- Its smallest packet number is its range length below its largest, RFC 9000 §19.3.1.
    (smallest - gap.val - 2, smallest - gap.val - 2 - length.val) ::
      ackedRangesFrom (smallest - gap.val - 2 - length.val) rest

/-- The ranges an ACK frame acknowledges, each as its largest and smallest packet number.

The first range runs from Largest Acknowledged down by First ACK Range, RFC 9000 §19.3.1.
-/
def ackedRanges (a : Ack) : List (Int × Int) :=
  (a.largest.val, a.largest.val - a.firstRange.val) ::
    ackedRangesFrom (a.largest.val - a.firstRange.val) a.ranges

private theorem ackRangesValid_iff (previous : Nat) (ranges : List AckRange) :
    ackRangesValid previous ranges ↔
      ∀ range ∈ ackedRangesFrom previous ranges, 0 ≤ range.2 := by
  induction ranges generalizing previous with
  | nil => simp [ackRangesValid, ackedRangesFrom]
  | cons head rest ih =>
    rcases head with ⟨gap, count⟩
    simp only [ackRangesValid, ackedRangesFrom, List.mem_cons, forall_eq_or_imp]
    by_cases fits : gap.val + 2 + count.val ≤ previous
    · have cast : (previous : Int) - gap.val - 2 - count.val =
          ((previous - gap.val - 2 - count.val : Nat) : Int) := by omega
      rw [cast, ← ih]
      exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨fits, h⟩⟩
    · constructor
      · intro h
        omega
      · intro h
        omega

/-- Additional ACK ranges are valid exactly when their descent is at most the number before them.

That number is the smallest packet number acknowledged before these ranges.

Each range descends by its gap, plus two, plus its length, RFC 9000 §19.3.1.
-/
theorem ackRangesValid_iff_sum_le
    -- Let `previous` be the smallest packet number acknowledged before these ranges.
    (previous : Nat)
    -- Let `ranges` be the additional ACK ranges.
    (ranges : List AckRange) :
    -- The additional ranges are valid from `previous`.
    ackRangesValid previous ranges ↔
      -- Their total descent is at most `previous`.
      (ranges.map fun range => range.1.val + 2 + range.2.val).sum ≤ previous := by
  induction ranges generalizing previous with
  | nil => simp [ackRangesValid]
  | cons head rest ih =>
    simp only [ackRangesValid, List.map_cons, List.sum_cons, ih]
    omega

/-- Each additional range lowers the packet number by at least two. -/
private theorem two_mul_length_le_of_ackRangesValid (previous : Nat) (ranges : List AckRange)
    (h : ackRangesValid previous ranges) : 2 * ranges.length ≤ previous := by
  induction ranges generalizing previous with
  | nil => simp
  | cons head rest ih =>
    rcases head with ⟨gap, count⟩
    simp only [ackRangesValid] at h
    have := ih _ h.2
    simp only [List.length_cons]
    omega

/-- An ACK frame is well formed exactly when no acknowledged packet number is negative.

Each additional range lowers the packet number by at least two.

So their count stays below `2^62`, and is a QUIC integer.
-/
theorem valid_ack_iff (a : Ack) :
    (Frame.ack a).Valid ↔ ∀ range ∈ ackedRanges a, 0 ≤ range.2 := by
  simp only [Frame.Valid, ackedRanges, List.mem_cons, forall_eq_or_imp]
  have bound := a.largest.isLt
  by_cases fits : a.firstRange.val ≤ a.largest.val
  · have cast : (a.largest.val : Int) - a.firstRange.val =
        ((a.largest.val - a.firstRange.val : Nat) : Int) := by omega
    rw [cast, ← ackRangesValid_iff]
    refine ⟨fun ⟨_, _, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨?_, fits, h⟩⟩
    have := two_mul_length_le_of_ackRangesValid _ _ h
    omega
  · constructor
    · intro h
      omega
    · intro h
      omega

/-- An ACK frame is well formed exactly when its total descent is at most Largest Acknowledged.

The descent is First ACK Range plus, for each further range, its gap, two and its length.

The bound also keeps the range count a QUIC integer.
-/
theorem valid_ack_iff_sum_le
    -- Let `a` be the fields of an ACK frame.
    (a : Ack) :
    -- The ACK frame is well formed.
    (Frame.ack a).Valid ↔
      -- First ACK Range and the descent of the further ranges sum to at most Largest Acknowledged.
      a.firstRange.val + (a.ranges.map fun range => range.1.val + 2 + range.2.val).sum ≤
        a.largest.val := by
  simp only [Frame.Valid, ackRangesValid_iff_sum_le]
  constructor
  · intro valid
    omega
  · intro fits
    have twice := two_mul_length_le_of_ackRangesValid _ _
      ((ackRangesValid_iff_sum_le (a.largest.val - a.firstRange.val) a.ranges).mpr (by omega))
    have bound := a.largest.isLt
    omega

/-- A decoded ACK frame acknowledges no negative packet number, RFC 9000 §19.3.1. -/
theorem ackedRanges_nonneg_of_decodeList {packet : Packet.PacketType} {input rest : List UInt8}
    {a : Ack} (h : decodeList packet input = .ok (.ack a, rest)) :
    ∀ range ∈ ackedRanges a, 0 ≤ range.2 :=
  (valid_ack_iff a).mp (valid_of_decodeList h)

/-- Decoding a permitted encoded frame recovers that frame and the following bytes.

A STREAM without LEN must be the last frame in the packet, as RFC 9000 §19.8 requires.
-/
theorem decodeList_encodeList (frame : Frame) (packet : Packet.PacketType)
    (encoded rest : List UInt8)
    (written : encodeList frame = .ok encoded) (allowed : frame.allowed packet = true)
    (follows : permitsFollowingList frame rest) :
    decodeList packet (encoded ++ rest) = .ok (frame, rest) := by
  cases checked : validate frame with
  | error error =>
    simp only [encodeList, bind, Except.bind, checked] at written
    contradiction
  | ok u =>
    cases u
    have valid := valid_of_validate checked
    cases body : encodeBodyList frame with
    | error error =>
      simp only [encodeList, bind, Except.bind, checked, body] at written
      contradiction
    | ok data =>
      have fields := decodeBody_encodeBodyList frame rest valid follows
      simp only [bind, body, Except.bind] at fields
      simp only [encodeList, bind, pure, checked, body, Except.bind, Except.pure,
        Except.ok.injEq] at written
      subst encoded
      have kind : (UInt8.ofNat frame.type).toNat = frame.type :=
        UInt8.toNat_ofNat_of_lt' (by have := type_lt frame; simp only [UInt8.size]; omega)
      simp only [decodeList, bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
        List.cons_append, byte, kind, fields, Except.mapError, StateT.lift, checked,
        require, Encoding.ByteReader.require, allowed, ↓reduceIte]

/-- Encoding to packed bytes preserves the list encoder's result. -/
theorem encode_ok_iff (frame : Frame) (encoded : ByteArray) :
    encode frame = .ok encoded ↔ encodeList frame = .ok encoded.data.toList := by
  cases written : encodeList frame <;>
    simp [encode, written, Except.map, Base.toByteArray_eq_iff]

/-- Decoding packed bytes preserves the list reader's result and trailing bytes. -/
theorem decode_ok_iff (packet : Packet.PacketType) (input rest : ByteArray) (frame : Frame) :
    decode packet input = .ok (frame, rest) ↔
      decodeList packet input.data.toList = .ok (frame, rest.data.toList) := by
  cases read : decodeList packet input.data.toList <;>
    simp [decode, read, Except.map, Base.toByteArray_eq_iff, Prod.ext_iff]

/-- A decoded frame is permitted in the containing packet type. -/
theorem allowed_of_decode {packet : Packet.PacketType} {input rest : ByteArray}
    {frame : Frame} (accepted : decode packet input = .ok (frame, rest)) :
    frame.allowed packet = true :=
  allowed_of_decodeList ((decode_ok_iff packet input rest frame).mp accepted)

/-- A type that Table 3 forbids cannot be decoded as that frame. -/
theorem decode_ne_ok_of_not_allowed (packet : Packet.PacketType) (frame : Frame)
    (input rest : ByteArray) (forbidden : frame.allowed packet = false) :
    decode packet input ≠ .ok (frame, rest) := by
  intro accepted
  have allowed := allowed_of_decode accepted
  simp [forbidden] at allowed

/-- A decoded packed frame meets every format constraint, RFC 9000 §19. -/
theorem valid_of_decode {packet : Packet.PacketType} {input rest : ByteArray}
    {frame : Frame} (accepted : decode packet input = .ok (frame, rest)) : frame.Valid :=
  valid_of_decodeList ((decode_ok_iff packet input rest frame).mp accepted)

/-- A decoded ACK frame acknowledges no negative packet number, RFC 9000 §19.3.1. -/
theorem ackedRanges_nonneg_of_decode {packet : Packet.PacketType} {input rest : ByteArray}
    {a : Ack} (accepted : decode packet input = .ok (.ack a, rest)) :
    ∀ range ∈ ackedRanges a, 0 ≤ range.2 :=
  (valid_ack_iff a).mp (valid_of_decode accepted)

/-- A STREAM without LEN is the last frame in its packet, RFC 9000 §19.8. -/
def permitsFollowing (frame : Frame) (rest : ByteArray) : Prop :=
  match frame with
  | .stream _ _ false _ _ => rest = ByteArray.empty
  | _ => True

/-- Decoding a permitted packed encoding recovers the frame and its trailing bytes.

A STREAM without LEN must be the last frame in its packet, RFC 9000 §19.8. -/
theorem decode_encode (frame : Frame) (packet : Packet.PacketType) (encoded rest : ByteArray)
    (written : encode frame = .ok encoded) (allowed : frame.allowed packet = true)
    (follows : permitsFollowing frame rest) :
    decode packet (encoded ++ rest) = .ok (frame, rest) := by
  have writtenList := (encode_ok_iff frame encoded).mp written
  have followsList : permitsFollowingList frame rest.data.toList := by
    cases frame <;> try trivial
    case stream id offset lengthPresent fin data =>
      cases lengthPresent <;> simp_all [permitsFollowing, permitsFollowingList]
  apply (decode_ok_iff packet _ _ frame).mpr
  simpa [ByteArray.data_append] using
    decodeList_encodeList frame packet encoded.data.toList rest.data.toList
      writtenList allowed followsList

end EthLib.Networking.Quic.Frame
