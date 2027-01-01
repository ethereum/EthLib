module

public import EthLib.Networking.Quic.Packet
public import EthLib.Networking.Proofs.Quic.Wire
public import Mathlib.Tactic.SplitIfs
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: QUIC packet headers

The packet-number encoder keeps exactly the low bytes of the number.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Packet

open Wire
open EthLib.Networking.Encoding.ByteReader (bytes_append uint_encode require_true)

/-- The truncated packet number is the original number modulo the selected window. -/
theorem ofBE_encodePacketNumberList (width : PacketNumberLength) (number : Varint) :
    Base.ByteOrder.ofBE (encodePacketNumberList width number) =
      number.val % 256 ^ numberLength width :=
  Base.ByteOrder.ofBE_toBE _ _

/-- Packet-number encoding uses exactly the byte count selected by its two-bit length. -/
theorem length_encodePacketNumberList (width : PacketNumberLength) (number : Varint) :
    (encodePacketNumberList width number).length = numberLength width :=
  Base.ByteOrder.length_toList_toBE _ _

/-- A width's range holds the full number before any acknowledgement, or exceeds twice the gap. -/
def WidthSufficient (number : Varint) (largestAcked : Option Varint)
    (width : PacketNumberLength) : Prop :=
  match largestAcked with
  | none => number.val < 256 ^ numberLength width
  | some ack => ack.val < number.val ∧
      2 * (number.val - ack.val) < 256 ^ numberLength width

/-- Every width returned by the selector meets its packet-number bound. -/
theorem packetNumberWidth_sufficient (number : Varint) (largestAcked : Option Varint)
    (width : PacketNumberLength) (selected : packetNumberWidth number largestAcked = .ok width) :
    WidthSufficient number largestAcked width := by
  rcases width with ⟨w, hw⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals
    cases largestAcked <;>
      simp [packetNumberWidth, WidthSufficient, numberLength, pure, Except.pure,
        bind, Except.bind, throw, throwThe] at selected ⊢
    all_goals split_ifs at selected <;> simp_all

/-- The selector returns no more bytes than any sufficient width. -/
theorem packetNumberWidth_minimal (number : Varint) (largestAcked : Option Varint)
    (width other : PacketNumberLength)
    (selected : packetNumberWidth number largestAcked = .ok width)
    (sufficient : WidthSufficient number largestAcked other) : width.val ≤ other.val := by
  rcases width with ⟨w, hw⟩
  rcases other with ⟨o, ho⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have casesOther : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals rcases casesOther with rfl | rfl | rfl | rfl
  all_goals
    cases largestAcked <;>
      simp [packetNumberWidth, WidthSufficient, numberLength, pure, Except.pure,
        bind, Except.bind, throw, throwThe] at selected sufficient ⊢
    all_goals split_ifs at selected <;> simp_all

/-- Selection fails exactly when none of the four widths meets its packet-number bound. -/
theorem packetNumberWidth_error_iff (number : Varint) (largestAcked : Option Varint) :
    (∃ error, packetNumberWidth number largestAcked = .error error) ↔
      ∀ width, ¬WidthSufficient number largestAcked width := by
  constructor
  · rintro ⟨error, rejected⟩ width sufficient
    rcases width with ⟨w, hw⟩
    have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases casesWidth with rfl | rfl | rfl | rfl
    all_goals
      cases largestAcked <;>
        simp [packetNumberWidth, WidthSufficient, numberLength, pure, Except.pure,
        bind, Except.bind, throw, throwThe] at rejected sufficient
      all_goals split_ifs at rejected <;> solve | simp_all | omega
  · intro impossible
    cases selected : packetNumberWidth number largestAcked with
    | ok width => exact False.elim (impossible width
        (packetNumberWidth_sufficient number largestAcked width selected))
    | error error => exact ⟨error, rfl⟩

/-- An acknowledgement at or above the number being sent is rejected, with both numbers kept. -/
theorem packetNumberWidth_error_of_le (number ack : Varint) (order : number.val ≤ ack.val) :
    packetNumberWidth number (some ack) =
      .error (.acknowledgedNotEarlier number.val ack.val) := by
  simp [packetNumberWidth, order, throw, throwThe, bind, Except.bind]
  rfl

/-- Before any acknowledgement, the selected bytes retain the whole packet number. -/
theorem ofBE_encodePacketNumberList_of_packetNumberWidth_none (number : Varint)
    (width : PacketNumberLength) (selected : packetNumberWidth number none = .ok width) :
    Base.ByteOrder.ofBE (encodePacketNumberList width number) = number.val := by
  rw [ofBE_encodePacketNumberList,
    Nat.mod_eq_of_lt (packetNumberWidth_sufficient number none width selected)]

/-- Unsigned distance between packet numbers. -/
def distance (a b : Nat) : Nat := a - b + (b - a)

/-- Reading a length-prefixed connection ID recovers it and the following bytes. -/
theorem connectionId_encode (cid : ByteArray) (rest : List UInt8) (maximum : Nat)
    (hcid : cid.size ≤ maximum) (hmaximum : maximum < 256) :
    connectionId maximum (UInt8.ofNat cid.size :: (cid.data.toList ++ rest)) = .ok (cid, rest) := by
  have hbyte : (UInt8.ofNat cid.size).toNat = cid.size := by
    exact UInt8.toNat_ofNat_of_lt' (by simpa only [UInt8.size] using (by omega : cid.size < 256))
  simp [connectionId, hbyte, hcid, bytes_byteArray_append,
    bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure,
    require, Encoding.ByteReader.require]


/-- Reading the length and packet number undoes their encoding. -/
theorem lengthAndNumber_encode (width : PacketNumberLength) (length : Varint)
    (number : Nat) (rest : List UInt8) (hl : numberLength width ≤ length.val)
    (hn : number < 256 ^ numberLength width) :
    lengthAndNumber width
      (Varint.encodeList length
        ++ ((Base.ByteOrder.toBE (numberLength width) number).toList ++ rest)) =
      .ok ((length, number), rest) := by
  simp only [bind, pure, lengthAndNumber, StateT.bind, StateT.pure, Except.bind, Except.pure,
    varint_encode, require, Encoding.ByteReader.require, hl, uint_encode, Nat.mod_eq_of_lt hn,
    ↓reduceIte]

/-- Reading an Initial header recovers its fields and leaves the payload untouched. -/
theorem decodeList_initial
    -- `d` and `s` are the connection IDs, `t` is the token, and `rest` is any trailing bytes.
    (d s t : ByteArray) (rest : List UInt8)
    -- `w` is the packet-number length, `l` the Length field and `n` the packet number.
    (w : PacketNumberLength) (l : Varint) (n : Nat)
    -- The destination connection ID has at most 20 bytes.
    (hd : d.size ≤ 20)
    -- The source connection ID has at most 20 bytes.
    (hs : s.size ≤ 20)
    -- The token length is less than 2^62, so it fits a variable-length integer.
    (ht : t.size < 2 ^ 62)
    -- The Length field is at least the byte count of the packet number.
    (hl : numberLength w ≤ l.val)
    -- The packet number fits in its selected byte count.
    (hn : n < 256 ^ numberLength w)
    -- `shortLength` is the connection ID length of short headers, which a long header does not use.
    (shortLength : Nat) :
    -- The bytes are a version 1 Initial header, byte 0 0xc0 plus the length bits, then `rest`.
    decodeList shortLength (longPrefixList (UInt8.ofNat (192 + w.val)) 1 d s ++
      Varint.encodeList ⟨t.size, ht⟩ ++ t.data.toList ++ Varint.encodeList l ++
        (Base.ByteOrder.toBE (numberLength w) n).toList ++ rest) =
      -- The result is the Initial header with these fields, and `rest` is left unread.
      .ok (.initial d s t w l n, rest) := by
  have hw := w.isLt
  have hf : (UInt8.ofNat (192 + w.val)).toNat = 192 + w.val :=
    UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
  have hm : (192 + w.val) % 4 = w.val := by omega
  have hf128 : ¬192 + w.val < 128 := by omega
  have hf64 : (192 + w.val) / 64 % 2 = 1 := by omega
  have hf16 : (192 + w.val) / 16 % 4 = 0 := by omega
  have hf4 : (192 + w.val) / 4 % 4 = 0 := by omega
  simp only [show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 3 by decide,
    decodeList, widthOfFirst, longPrefixList, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure,
    Except.bind, Except.pure, byte, hf, hm, hf128, ↓reduceIte,
    uint_encode, Nat.one_mod, connectionId_encode _ _ 20 hd (by decide),
    connectionId_encode _ _ 20 hs (by decide), require, Encoding.ByteReader.require, hf64, hf16,
    hf4, Fin.eta, blob_byteArray_encode, Base.toByteArray_data_toList,
    lengthAndNumber_encode _ _ _ _ hl hn]

/-- Reading a 0-RTT header recovers its fields and leaves the payload untouched. -/
theorem decodeList_zeroRtt
    -- `d` and `s` are the connection IDs, and `rest` is any trailing bytes.
    (d s : ByteArray) (rest : List UInt8)
    -- `w` is the packet-number length, `l` the Length field and `n` the packet number.
    (w : PacketNumberLength) (l : Varint) (n : Nat)
    -- The destination connection ID has at most 20 bytes.
    (hd : d.size ≤ 20)
    -- The source connection ID has at most 20 bytes.
    (hs : s.size ≤ 20)
    -- The Length field is at least the byte count of the packet number.
    (hl : numberLength w ≤ l.val)
    -- The packet number fits in its selected byte count.
    (hn : n < 256 ^ numberLength w)
    -- `shortLength` is the connection ID length of short headers, which a long header does not use.
    (shortLength : Nat) :
    -- The bytes are a version 1 0-RTT header, byte 0 0xd0 plus the length bits, then `rest`.
    decodeList shortLength (longPrefixList (UInt8.ofNat (208 + w.val)) 1 d s ++
      Varint.encodeList l ++
        (Base.ByteOrder.toBE (numberLength w) n).toList ++ rest) =
      -- The result is the 0-RTT header with these fields, and `rest` is left unread.
      .ok (.zeroRtt d s w l n, rest) := by
  have hw := w.isLt
  have hf : (UInt8.ofNat (208 + w.val)).toNat = 208 + w.val :=
    UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
  have hm : (208 + w.val) % 4 = w.val := by omega
  have hf128 : ¬208 + w.val < 128 := by omega
  have hf64 : (208 + w.val) / 64 % 2 = 1 := by omega
  have hf16 : (208 + w.val) / 16 % 4 = 1 := by omega
  have hf4 : (208 + w.val) / 4 % 4 = 0 := by omega
  simp only [show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 3 by decide,
    decodeList, widthOfFirst, longPrefixList, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure,
    Except.bind, Except.pure, byte, hf, hm, hf128, ↓reduceIte,
    uint_encode, Nat.one_mod, connectionId_encode _ _ 20 hd (by decide),
    connectionId_encode _ _ 20 hs (by decide), require, Encoding.ByteReader.require, hf64, hf16,
    hf4, Fin.eta, lengthAndNumber_encode _ _ _ _ hl hn, ↓reduceIte]

/-- Reading a Handshake header recovers its fields and leaves the payload untouched. -/
theorem decodeList_handshake
    -- `d` and `s` are the connection IDs, and `rest` is any trailing bytes.
    (d s : ByteArray) (rest : List UInt8)
    -- `w` is the packet-number length, `l` the Length field and `n` the packet number.
    (w : PacketNumberLength) (l : Varint) (n : Nat)
    -- The destination connection ID has at most 20 bytes.
    (hd : d.size ≤ 20)
    -- The source connection ID has at most 20 bytes.
    (hs : s.size ≤ 20)
    -- The Length field is at least the byte count of the packet number.
    (hl : numberLength w ≤ l.val)
    -- The packet number fits in its selected byte count.
    (hn : n < 256 ^ numberLength w)
    -- `shortLength` is the connection ID length of short headers, which a long header does not use.
    (shortLength : Nat) :
    -- The bytes are a version 1 Handshake header, byte 0 0xe0 plus the length bits, then `rest`.
    decodeList shortLength (longPrefixList (UInt8.ofNat (224 + w.val)) 1 d s ++
      Varint.encodeList l ++
        (Base.ByteOrder.toBE (numberLength w) n).toList ++ rest) =
      -- The result is the Handshake header with these fields, and `rest` is left unread.
      .ok (.handshake d s w l n, rest) := by
  have hw := w.isLt
  have hf : (UInt8.ofNat (224 + w.val)).toNat = 224 + w.val :=
    UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
  have hm : (224 + w.val) % 4 = w.val := by omega
  have hf128 : ¬224 + w.val < 128 := by omega
  have hf64 : (224 + w.val) / 64 % 2 = 1 := by omega
  have hf16 : (224 + w.val) / 16 % 4 = 2 := by omega
  have hf4 : (224 + w.val) / 4 % 4 = 0 := by omega
  simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 3 by decide,
    show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    decodeList, widthOfFirst, longPrefixList, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure,
    Except.bind, Except.pure, byte, hf, hm, hf128, ↓reduceIte,
    uint_encode, Nat.one_mod, connectionId_encode _ _ 20 hd (by decide),
    connectionId_encode _ _ 20 hs (by decide), require, Encoding.ByteReader.require, hf64, hf16,
    hf4, Fin.eta, lengthAndNumber_encode _ _ _ _ hl hn, ↓reduceIte]

/-- Reading a short header recovers the spin bit, key phase and packet-number bytes. -/
theorem decodeList_oneRtt (d : ByteArray) (rest : List UInt8) (spin keyPhase : Bool)
    (w : PacketNumberLength) (n : Nat) (hd : d.size ≤ 20)
    (hn : n < 256 ^ numberLength w) :
    decodeList d.size ([UInt8.ofNat (64 + (if spin then 32 else 0) +
      (if keyPhase then 4 else 0) + w.val)] ++ d.data.toList ++
      (Base.ByteOrder.toBE (numberLength w) n).toList ++ rest) =
      .ok (.oneRtt d spin keyPhase w n, rest) := by
  let first := 64 + (if spin then 32 else 0) + (if keyPhase then 4 else 0) + w.val
  have hw := w.isLt
  have hfirst : (UInt8.ofNat first).toNat = first := by
    apply UInt8.toNat_ofNat_of_lt'
    simp only [UInt8.size]
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hm : first % 4 = w.val := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hf128 : first < 128 := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hf64 : first / 64 = 1 := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hf8 : first / 8 % 4 = 0 := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hspin : decide (first / 32 % 2 = 1) = spin := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false, iff_true]
      omega
  have hkey : decide (first / 4 % 2 = 1) = keyPhase := by
    dsimp only [first]
    cases spin <;> cases keyPhase <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false, iff_true]
      omega
  change decodeList d.size ([UInt8.ofNat first] ++ d.data.toList ++
    (Base.ByteOrder.toBE (numberLength w) n).toList ++ rest) = _
  simp only [decodeList, widthOfFirst, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure, byte,
    hfirst, hm, hf128, ↓reduceIte, Fin.eta, require, Encoding.ByteReader.require, hf64, hf8, hd,
    bytes_byteArray_append, Base.toByteArray_data_toList,
    uint_encode, Nat.mod_eq_of_lt hn, hspin, hkey]

/-- Retry decoding separates the token from the final 16-byte integrity tag (§17.2.5). -/
theorem decodeList_retry (d s t : ByteArray) (tag : Vector UInt8 16) (unused : Fin 16)
    (hd : d.size ≤ 20) (hs : s.size ≤ 20) (ht : t ≠ ByteArray.empty) (shortLength : Nat) :
    decodeList shortLength
      (longPrefixList (UInt8.ofNat (240 + unused.val)) 1 d s ++ t.data.toList ++ tag.toList) =
      .ok (.retry d s t tag unused, []) := by
  have hu := unused.isLt
  have hf : (UInt8.ofNat (240 + unused.val)).toNat = 240 + unused.val :=
    UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
  have hf128 : ¬240 + unused.val < 128 := by omega
  have hf64 : (240 + unused.val) / 64 % 2 = 1 := by omega
  have hf16 : (240 + unused.val) / 16 % 4 = 3 := by omega
  have hm : (240 + unused.val) % 16 = unused.val := by omega
  have htag : tag.toList.length = 16 := by simp
  have hlength : 16 < (t.data.toList ++ tag.toList).length := by
    have : 0 < t.size := by
      have nonempty : t.size ≠ 0 := fun empty => ht (ByteArray.size_eq_zero_iff.mp empty)
      omega
    simp only [List.length_append, Array.length_toList, htag]
    change 16 < t.size + 16
    omega
  have hsplit : (t.data.toList ++ tag.toList).length - 16 = t.size := by
    simp only [List.length_append, Array.length_toList, htag, Nat.add_sub_cancel]
    rfl
  have htake : (t.data.toList ++ tag.toList).take t.size = t.data.toList := by
    simp
  have hdrop : (t.data.toList ++ tag.toList).drop t.size = tag.toList := by
    simp
  simp only [decodeList, longPrefixList, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure, byte, hf,
    hf128, ↓reduceIte, uint_encode, Nat.one_mod, show (1 : Nat) ≠ 0 by decide,
    connectionId_encode _ _ 20 hd (by decide), connectionId_encode _ _ 20 hs (by decide),
    require, Encoding.ByteReader.require, hf64, hf16, remainder, hlength, hsplit, htake, hdrop,
    StateT.lift, Vector.toArray_toList, Base.exactArray_toArray, hm, Fin.eta,
    Base.toByteArray_data_toList]

/-- Reading four version bytes recovers a version and then reads the remaining versions. -/
private theorem versions_word (version : UInt32) (rest : List UInt8) :
    versions ((Base.ByteOrder.toBE 4 version.toNat).toList ++ rest) =
      (versions rest).map (version :: ·) := by
  have hword :
      UInt32.ofNat (Base.ByteOrder.ofBE (Base.ByteOrder.toBE 4 version.toNat).toList)
        = version := by
    rw [Base.ByteOrder.ofBE_toBE, Nat.mod_eq_of_lt version.toNat_lt]
    exact UInt32.ofNat_toNat
  -- Name the four bytes of the version, since the reader matches a list of exactly four.
  obtain ⟨a, b, c, d, h4⟩ :
      ∃ a b c d, (Base.ByteOrder.toBE 4 version.toNat).toList = [a, b, c, d] := by
    match (Base.ByteOrder.toBE 4 version.toNat).toList,
      Base.ByteOrder.length_toList_toBE 4 version.toNat with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [h4] at hword ⊢
  simp only [List.cons_append, List.nil_append, versions]
  cases result : versions rest with
  | error error => rfl
  | ok tail =>
    change Except.ok (UInt32.ofNat (Base.ByteOrder.ofBE [a, b, c, d]) :: tail) =
      Except.ok (version :: tail)
    rw [hword]

/-- A sequence of supported versions round trips (§17.2.1). -/
theorem versions_encode (values : List UInt32) :
    versions (values.flatMap fun v => (Base.ByteOrder.toBE 4 v.toNat).toList) = .ok values := by
  induction values with
  | nil => rfl
  | cons value tail ih =>
    simp only [List.flatMap_cons, versions_word, ih, Except.map]

/-- Version Negotiation decoding preserves arbitrary unused bits and both connection IDs. -/
theorem decodeList_versionNegotiation (d s : ByteArray) (unused : Fin 128)
    (vs : List UInt32) (hd : d.size ≤ 255) (hs : s.size ≤ 255) (shortLength : Nat) :
    decodeList shortLength (longPrefixList (UInt8.ofNat (128 + unused.val)) 0 d s ++
      vs.flatMap (fun v => (Base.ByteOrder.toBE 4 v.toNat).toList)) =
      .ok (.versionNegotiation d s unused vs, []) := by
  have hu := unused.isLt
  have hf : (UInt8.ofNat (128 + unused.val)).toNat = 128 + unused.val :=
    UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
  have hf128 : ¬128 + unused.val < 128 := by omega
  have hm : (128 + unused.val) % 128 = unused.val := by omega
  simp only [decodeList, longPrefixList, List.append_assoc, List.cons_append, List.nil_append,
    bind, pure, StateT.bind, StateT.pure, Except.bind, Except.pure, byte, hf,
    hf128, ↓reduceIte, uint_encode, Nat.zero_mod, show (0 : Nat) ≠ 1 by decide,
    connectionId_encode _ _ 255 hd (by decide), connectionId_encode _ _ 255 hs (by decide),
    remainder, StateT.lift, versions_encode, hm, Fin.eta]

/-- The connection supplies only a short header's destination-ID length. -/
def shortConnectionIdLength : Header → Nat
  | .oneRtt destination _ _ _ _ => destination.size
  | _ => 0

/-- Retry and Version Negotiation exhaust their containing datagram. -/
def permitsFollowingList (header : Header) (rest : List UInt8) : Prop :=
  match header with
  | .retry .. | .versionNegotiation .. => rest = []
  | _ => True

/-- Every well-formed header round trips, preserving bytes after a protected header. -/
theorem decodeList_encodeList (header : Header) (encoded rest : List UInt8)
    (valid : header.Valid) (written : encodeList header = .ok encoded)
    (follows : permitsFollowingList header rest) :
    decodeList (shortConnectionIdLength header) (encoded ++ rest) = .ok (header, rest) := by
  have checked : ¬¬header.Valid := not_not_intro valid
  cases header with
  | initial d s t w l n =>
    rcases valid with ⟨hd, hs, ht, hl, hn⟩
    simp only [encodeList, checked, ↓reduceIte, checkedVarint, ht, ↓reduceDIte,
      bind, pure, Except.bind, Except.pure, Except.ok.injEq] at written
    subst encoded
    exact decodeList_initial d s t rest w l n hd hs ht hl hn 0
  | zeroRtt d s w l n =>
    rcases valid with ⟨hd, hs, hl, hn⟩
    simp only [encodeList, checked, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at written
    subst encoded
    exact decodeList_zeroRtt d s rest w l n hd hs hl hn 0
  | handshake d s w l n =>
    rcases valid with ⟨hd, hs, hl, hn⟩
    simp only [encodeList, checked, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at written
    subst encoded
    exact decodeList_handshake d s rest w l n hd hs hl hn 0
  | oneRtt d spin keyPhase w n =>
    rcases valid with ⟨hd, hn⟩
    simp only [encodeList, checked, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at written
    subst encoded
    exact decodeList_oneRtt d rest spin keyPhase w n hd hn
  | retry d s t tag unused =>
    rcases valid with ⟨hd, hs, ht⟩
    simp only [encodeList, checked, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at written
    subst encoded
    subst rest
    simpa only [List.append_nil, shortConnectionIdLength] using
      decodeList_retry d s t tag unused hd hs ht 0
  | versionNegotiation d s unused vs =>
    rcases valid with ⟨hd, hs⟩
    simp only [encodeList, checked, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at written
    subst encoded
    subst rest
    simpa only [List.append_nil, shortConnectionIdLength] using
      decodeList_versionNegotiation d s unused vs hd hs 0

/-- The packet-number bytes retain exactly the low bytes of the original number. -/
theorem ofBE_encodePacketNumber (width : PacketNumberLength) (number : Varint) :
    Base.ByteOrder.ofBE (encodePacketNumber width number).data.toList =
      number.val % 256 ^ numberLength width := by
  simpa [encodePacketNumber] using ofBE_encodePacketNumberList width number

/-- Packet-number encoding uses exactly the selected byte count. -/
theorem size_encodePacketNumber (width : PacketNumberLength) (number : Varint) :
    (encodePacketNumber width number).size = numberLength width := by
  simpa [encodePacketNumber] using length_encodePacketNumberList width number

/-- Encoding to a byte array preserves the list encoder's result. -/
theorem encode_ok_iff (header : Header) (encoded : ByteArray) :
    encode header = .ok encoded ↔ encodeList header = .ok encoded.data.toList := by
  cases written : encodeList header <;>
    simp [encode, written, Except.map, Base.toByteArray_eq_iff]

/-- Decoding a byte array preserves the list reader's result and suffix. -/
theorem decode_ok_iff (shortLength : Nat) (input rest : ByteArray) (header : Header) :
    decode shortLength input = .ok (header, rest) ↔
      decodeList shortLength input.data.toList = .ok (header, rest.data.toList) := by
  cases read : decodeList shortLength input.data.toList <;>
    simp [decode, read, Except.map, Base.toByteArray_eq_iff, Prod.ext_iff]

/-- Retry and Version Negotiation exhaust their containing datagram. -/
def permitsFollowing (header : Header) (rest : ByteArray) : Prop :=
  match header with
  | .retry .. | .versionNegotiation .. => rest = ByteArray.empty
  | _ => True

/-- Every well-formed header round trips, preserving bytes after a protected header. -/
theorem decode_encode (header : Header) (encoded rest : ByteArray)
    (valid : header.Valid) (written : encode header = .ok encoded)
    (follows : permitsFollowing header rest) :
    decode (shortConnectionIdLength header) (encoded ++ rest) = .ok (header, rest) := by
  have writtenList := (encode_ok_iff header encoded).mp written
  have followsList : permitsFollowingList header rest.data.toList := by
    cases header <;> simp_all [permitsFollowing, permitsFollowingList]
  apply (decode_ok_iff _ _ _ _).mpr
  simpa [ByteArray.data_append] using
    decodeList_encodeList header encoded.data.toList rest.data.toList valid writtenList followsList

/-- A reconstructed number is at least as close to the expectation as any valid alternative.

The alternatives have the same truncated bytes and remain below the packet-number limit.
-/
theorem decodePacketNumber_closest (w : PacketNumberLength) (truncated expected result other : Nat)
    (decoded : decodePacketNumber w truncated expected = .ok result)
    (bounded : other < 2 ^ 62)
    (sameBytes : other % 256 ^ numberLength w = truncated) :
    distance result expected ≤ distance other expected := by
  rcases w with ⟨w, hw⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals
    simp only [decodePacketNumber, numberLength, Nat.reduceAdd, Nat.reducePow,
      bind, pure, Except.bind, Except.pure] at decoded sameBytes
    repeat' (split_ifs at decoded <;> simp_all [throw, throwThe])
    all_goals unfold distance; omega

/-- A reconstructed packet number keeps the received low bytes (Appendix A.3). -/
theorem decodePacketNumber_mod (w : PacketNumberLength) (truncated expected result : Nat)
    (decoded : decodePacketNumber w truncated expected = .ok result) :
    result % 256 ^ numberLength w = truncated := by
  rcases w with ⟨w, hw⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals
    simp only [decodePacketNumber, numberLength, Nat.reduceAdd, Nat.reducePow,
      bind, pure, Except.bind, Except.pure] at decoded ⊢
    repeat' (split_ifs at decoded <;> simp_all [throw, throwThe])
    all_goals omega

/-- A reconstructed packet number is below `2^62` (§12.3). -/
theorem decodePacketNumber_lt (w : PacketNumberLength) (truncated expected result : Nat)
    (decoded : decodePacketNumber w truncated expected = .ok result) : result < 2 ^ 62 := by
  simp only [decodePacketNumber, bind, pure, Except.bind, Except.pure] at decoded
  repeat' (split_ifs at decoded <;> simp_all)

/-- A sufficient width recovers the number at every expectation its receiver can hold.

The receiver is assumed to hold the acknowledged packet, if any, and no packet from this number on.

Its expectation lies from one past the acknowledged number, or zero, through this number. -/
theorem decodePacketNumber_encodePacketNumberList_of_sufficient (number : Varint)
    (largestAcked : Option Varint) (width : PacketNumberLength)
    (sufficient : WidthSufficient number largestAcked width) (expected : Nat)
    (afterAcknowledged : largestAcked.elim 0 (fun ack => ack.val + 1) ≤ expected)
    (atMost : expected ≤ number.val) :
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number)) expected =
      .ok number.val := by
  rw [ofBE_encodePacketNumberList]
  rcases width with ⟨w, hw⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals
    cases largestAcked <;>
      simp only [WidthSufficient, Option.elim, numberLength, Nat.reduceAdd, Nat.reducePow]
        at sufficient afterAcknowledged
    all_goals
      simp only [decodePacketNumber, numberLength, Nat.reduceAdd, Nat.reducePow,
        pure, Except.pure, bind, Except.bind]
      repeat' (split_ifs <;> simp_all [throw, throwThe])
      all_goals omega

/-- The selected width recovers the number at every expectation its receiver can hold. -/
theorem decodePacketNumber_encodePacketNumberList_of_packetNumberWidth (number : Varint)
    (largestAcked : Option Varint) (width : PacketNumberLength)
    (selected : packetNumberWidth number largestAcked = .ok width) (expected : Nat)
    (afterAcknowledged : largestAcked.elim 0 (fun ack => ack.val + 1) ≤ expected)
    (atMost : expected ≤ number.val) :
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number)) expected =
      .ok number.val :=
  decodePacketNumber_encodePacketNumberList_of_sufficient number largestAcked width
    (packetNumberWidth_sufficient number largestAcked width selected) expected
    afterAcknowledged atMost

/-- The packed bytes of the selected width recover the number at the same expectations. -/
theorem decodePacketNumber_encodePacketNumber_of_packetNumberWidth (number : Varint)
    (largestAcked : Option Varint) (width : PacketNumberLength)
    (selected : packetNumberWidth number largestAcked = .ok width) (expected : Nat)
    (afterAcknowledged : largestAcked.elim 0 (fun ack => ack.val + 1) ≤ expected)
    (atMost : expected ≤ number.val) :
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumber width number).data.toList)
      expected = .ok number.val := by
  simpa [encodePacketNumber] using
    decodePacketNumber_encodePacketNumberList_of_packetNumberWidth number largestAcked width
      selected expected afterAcknowledged atMost

/-! ## Exact reconstruction window and permitted arrival histories -/

/-- Exact reconstruction window for a truncated packet number at a given expectation. -/
theorem decodePacketNumber_encodePacketNumberList_eq_ok_iff (width : PacketNumberLength)
    (number : Varint) (expected : Nat) :
    -- Decoding the low bytes recovers `number` iff `expected` lies in the RFC 9000 window.
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number)) expected =
        .ok number.val ↔
      expected ≤ 2 ^ 62 ∧
        (number.val < 256 ^ numberLength width ∨
          number.val ≤ expected + 256 ^ numberLength width / 2) ∧
        (expected < number.val + 256 ^ numberLength width / 2 ∨
          (expected < 2 ^ 62 ∧ 2 ^ 62 ≤ number.val + 256 ^ numberLength width)) := by
  rw [ofBE_encodePacketNumberList]
  have hlt := number.isLt
  rcases width with ⟨w, hw⟩
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw' with rfl | rfl | rfl | rfl
  all_goals
    simp only [decodePacketNumber, numberLength, Nat.reduceAdd, Nat.reducePow,
      pure, Except.pure, bind, Except.bind]
    repeat' (split_ifs <;> simp_all [throw, throwThe])
    all_goals omega

/-- Minimum packet-number span `256 ^ numberLength w` needed to decode `number` at `expected`. -/
def packetNumberSpanDemand (number : Varint) (expected : Nat) : Nat :=
  if expected < 2 ^ 62 then
    min (2 * (expected + 1 - number.val)) (2 ^ 62 - number.val)
  else
    2 * (expected + 1 - number.val)

/-- A width assignment reconstructs every packet in `history` from expectation `expected`. -/
def ReconstructsPacketNumbers (width : Varint → PacketNumberLength) (history : List Varint)
    (expected : Nat) : Prop :=
  ∃ final, history.foldlM (fun s n =>
    if (decodePacketNumber (width n) (Base.ByteOrder.ofBE (encodePacketNumberList (width n) n))
        s).toOption = some n.val then
      some (max s (n.val + 1))
    else none) expected = some final

private def upperWindow (number : Varint) (span expected : Nat) : Prop :=
  expected < number.val + span / 2 ∨ (expected < 2 ^ 62 ∧ 2 ^ 62 ≤ number.val + span)

private theorem upperWindow_iff_demand_le (number : Varint) (expected span : Nat) :
    upperWindow number span expected ↔ packetNumberSpanDemand number expected ≤ span := by
  unfold upperWindow packetNumberSpanDemand
  split <;> omega

private theorem reconstructsPacketNumbers_cons_iff (width : Varint → PacketNumberLength)
    (expected : Nat) (head : Varint) (tail : List Varint) :
    ReconstructsPacketNumbers width (head :: tail) expected ↔
      decodePacketNumber (width head)
          (Base.ByteOrder.ofBE (encodePacketNumberList (width head) head)) expected =
        .ok head.val ∧
      ReconstructsPacketNumbers width tail (max expected (head.val + 1)) := by
  unfold ReconstructsPacketNumbers
  rw [List.foldlM_cons]
  cases h : decodePacketNumber (width head)
      (Base.ByteOrder.ofBE (encodePacketNumberList (width head) head)) expected with
  | error err => simp [Except.toOption]
  | ok v =>
    by_cases hv : v = head.val <;> simp [Except.toOption, hv]

private theorem reconstructs_all_iff (packets : List Varint) (allow : Varint → Varint → Prop)
    (width : Varint → PacketNumberLength) {lo hi : Nat}
    -- The initial expectation interval is ordered.
    (order : lo ≤ hi)
    -- The upper endpoint lies within the 62-bit packet-number space.
    (valid : hi ≤ 2 ^ 62) :
    -- Every permitted arrival history reconstructs from `[lo, hi]` iff the window bounds hold.
    (∀ xs : List Varint, xs ⊆ packets → xs.Pairwise allow →
      ∀ e, lo ≤ e → e ≤ hi → ReconstructsPacketNumbers width xs e) ↔
    ∀ n ∈ packets,
      let span := 256 ^ numberLength (width n)
      (n.val < span ∨ n.val ≤ lo + span / 2) ∧
      upperWindow n span hi ∧
      ∀ q ∈ packets, allow q n → upperWindow n span (q.val + 1) := by
  constructor
  · intro all n member
    have single (e : Nat) (a : lo ≤ e) (b : e ≤ hi) :=
      (decodePacketNumber_encodePacketNumberList_eq_ok_iff (width n) n e).mp
        ((reconstructsPacketNumbers_cons_iff width e n []).mp
          (all [n] (by simpa using member) (by simp) e a b)).1
    refine ⟨(single lo (Nat.le_refl _) order).2.1, (single hi order (Nat.le_refl _)).2.2, ?_⟩
    intro q inList allowed
    have pair := (reconstructsPacketNumbers_cons_iff width hi q [n]).mp
      (all [q, n] (by simp [inList, member]) (by simpa using allowed) hi order (Nat.le_refl _))
    have top := (decodePacketNumber_encodePacketNumberList_eq_ok_iff (width n) n _).mp
      ((reconstructsPacketNumbers_cons_iff width _ n []).mp pair.2).1
    unfold upperWindow
    omega
  · intro bounds xs sub ok e low high
    have start : ∀ n ∈ xs, upperWindow n (256 ^ numberLength (width n)) e := by
      intro n hn
      have top := (bounds n (sub hn)).2.1
      unfold upperWindow at top ⊢
      omega
    have limit : e ≤ 2 ^ 62 := by omega
    clear high
    induction xs generalizing e with
    | nil => exact ⟨e, rfl⟩
    | cons q rest ih =>
      obtain ⟨allowed, good⟩ := List.pairwise_cons.mp ok
      have hq := sub (List.mem_cons_self (a := q) (l := rest))
      refine (reconstructsPacketNumbers_cons_iff width e q rest).mpr
        ⟨(decodePacketNumber_encodePacketNumberList_eq_ok_iff (width q) q e).mpr
            ⟨limit, ?_, start q (by simp)⟩,
          ih (fun _ h => sub (List.mem_cons_of_mem _ h)) good _ (by omega) ?_ ?_⟩
      · have := (bounds q hq).1
        omega
      · intro n hn
        have mem := List.mem_cons_of_mem q hn
        have first := start n mem
        have more := (bounds n (sub mem)).2.2 q hq (allowed n hn)
        unfold upperWindow at *
        omega
      · have := q.isLt
        omega

private theorem not_decode_of_demand_gt (number : Varint) (expected state : Nat)
    (late : 256 ^ 4 < packetNumberSpanDemand number expected) (hs : expected ≤ state)
    (width : PacketNumberLength) :
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number)) state ≠
      .ok number.val := by
  intro ok
  have win := ((decodePacketNumber_encodePacketNumberList_eq_ok_iff width number state).mp ok).2.2
  have no := mt (upperWindow_iff_demand_le number expected (256 ^ 4)).mp (Nat.not_le.mpr late)
  have limit : 256 ^ numberLength width ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) width.isLt
  unfold upperWindow at no
  omega

/-- Extending `packetNumberWidth` floors reconstructs every permitted arrival iff each span fits.

The floors cover the lower bound, so reconstruction holds iff every upper span demand is met. -/
theorem reconstructsPacketNumbers_iff {lo hi : Nat} (packets : List Varint)
    (allow : Varint → Varint → Prop) (ack : Varint → Option Varint)
    (base width : Varint → PacketNumberLength)
    -- Each packet's base width comes from `packetNumberWidth` at its acknowledged packet.
    (chosen : ∀ n ∈ packets, packetNumberWidth n (ack n) = .ok (base n))
    -- Every acknowledged packet is already below the low initial expectation.
    (acked : ∀ n ∈ packets, (ack n).elim 0 (fun a => a.val + 1) ≤ lo)
    -- The initial expectation interval is ordered.
    (order : lo ≤ hi)
    -- The upper endpoint lies within the 62-bit packet-number space.
    (valid : hi ≤ 2 ^ 62)
    -- The chosen width assignment is at least as wide as the base width on every packet.
    (above : ∀ n ∈ packets, base n ≤ width n) :
    -- Every permitted arrival history reconstructs from `[lo, hi]` iff every span demand is met.
    (∀ xs : List Varint, xs ⊆ packets → xs.Pairwise allow →
      ∀ e, lo ≤ e → e ≤ hi → ReconstructsPacketNumbers width xs e) ↔
    ∀ n ∈ packets,
      packetNumberSpanDemand n hi ≤ 256 ^ numberLength (width n) ∧
      ∀ q ∈ packets, allow q n →
        packetNumberSpanDemand n (q.val + 1) ≤ 256 ^ numberLength (width n) := by
  refine (reconstructs_all_iff packets allow width order valid).trans ?_
  constructor
  · intro h n hn
    exact ⟨(upperWindow_iff_demand_le _ _ _).mp (h n hn).2.1,
      fun q hq a => (upperWindow_iff_demand_le _ _ _).mp ((h n hn).2.2 q hq a)⟩
  · intro fits n hn
    refine ⟨?_, (upperWindow_iff_demand_le _ _ _).mpr (fits n hn).1,
      fun q hq a => (upperWindow_iff_demand_le _ _ _).mpr ((fits n hn).2 q hq a)⟩
    have monotone : 256 ^ numberLength (base n) ≤ 256 ^ numberLength (width n) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (above n hn))
    have suff := packetNumberWidth_sufficient n (ack n) (base n) (chosen n hn)
    have bound := acked n hn
    cases eq : ack n with
    | none =>
      rw [eq] at suff
      simp only [WidthSufficient] at suff
      exact .inl (Nat.lt_of_lt_of_le suff monotone)
    | some a =>
      rw [eq] at suff bound
      simp only [WidthSufficient, Option.elim] at suff bound
      right
      omega

/-- Either 4-byte packet numbers reconstruct every arrival, or a history of at most 2 fails all. -/
theorem reconstructsPacketNumbers_four_or_exists_counterexample {lo hi : Nat}
    (packets : List Varint) (allow : Varint → Varint → Prop) (ack : Varint → Option Varint)
    (base : Varint → PacketNumberLength)
    -- Each packet's base width comes from `packetNumberWidth` at its acknowledged packet.
    (chosen : ∀ n ∈ packets, packetNumberWidth n (ack n) = .ok (base n))
    -- Every acknowledged packet is already below the low initial expectation.
    (acked : ∀ n ∈ packets, (ack n).elim 0 (fun a => a.val + 1) ≤ lo)
    -- The initial expectation interval is ordered.
    (order : lo ≤ hi)
    -- The upper endpoint lies within the 62-bit packet-number space.
    (valid : hi ≤ 2 ^ 62) :
    -- Either 4-byte widths always work, or one history of length at most 2 defeats every width.
    (∀ xs : List Varint, xs ⊆ packets → xs.Pairwise allow →
      ∀ e, lo ≤ e → e ≤ hi → ReconstructsPacketNumbers (fun _ => ⟨3, by decide⟩) xs e) ∨
    ∃ xs : List Varint, xs ⊆ packets ∧ xs.Pairwise allow ∧ xs.length ≤ 2 ∧
      ∀ width, ¬ ReconstructsPacketNumbers width xs hi := by
  by_cases works : ∀ xs : List Varint, xs ⊆ packets → xs.Pairwise allow →
      ∀ e, lo ≤ e → e ≤ hi → ReconstructsPacketNumbers (fun _ => ⟨3, by decide⟩) xs e
  · exact .inl works
  right
  have bad := mt (reconstructsPacketNumbers_iff packets allow ack base (fun _ => ⟨3, by decide⟩)
    chosen acked order valid (fun n _ => Nat.le_of_lt_succ (base n).isLt)).mpr works
  simp only [Classical.not_forall] at bad
  obtain ⟨n, hn, bad⟩ := bad
  by_cases one : packetNumberSpanDemand n hi ≤ 256 ^ 4
  · have pair : ¬ ∀ q ∈ packets, allow q n → packetNumberSpanDemand n (q.val + 1) ≤ 256 ^ 4 :=
      fun h => bad ⟨one, h⟩
    simp only [Classical.not_forall] at pair
    obtain ⟨q, hq, a, x⟩ := pair
    refine ⟨[q, n], by simp [hq, hn], by simpa using a, by simp, fun w h => ?_⟩
    have tail := ((reconstructsPacketNumbers_cons_iff w hi q [n]).mp h).2
    exact not_decode_of_demand_gt n (q.val + 1) _ (Nat.lt_of_not_ge x) (Nat.le_max_right _ _) _
      ((reconstructsPacketNumbers_cons_iff w _ n []).mp tail).1
  · refine ⟨[n], by simpa using hn, by simp, by simp, fun w h => ?_⟩
    exact not_decode_of_demand_gt n hi hi (Nat.lt_of_not_ge one) (Nat.le_refl _) _
      ((reconstructsPacketNumbers_cons_iff w _ n []).mp h).1

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem WidthError.code_injective (e₁ e₂ : WidthError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective WidthError.code

end EthLib.Networking.Quic.Packet
