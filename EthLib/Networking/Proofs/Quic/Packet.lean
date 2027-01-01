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

/-- The low bytes of a number decode back to it exactly in the window of Appendix A.3.

The bound on the expectation and the rejection of results from `2^62` are EthLib's (§12.3). -/
theorem decodePacketNumber_encodePacketNumberList_eq_ok_iff (width : PacketNumberLength)
    (number : Varint) (expected : Nat) :
    -- Decoding the low bytes at the expectation gives the number back.
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number)) expected =
        .ok number.val ↔
      -- The expectation is at most `2^62`, one past every packet number (§12.3).
      expected ≤ 2 ^ 62 ∧
        -- The number fits the window, or is at most half a window above the expectation.
        (number.val < 256 ^ numberLength width ∨
          number.val ≤ expected + 256 ^ numberLength width / 2) ∧
        -- The expectation is less than half a window above the number.
        (expected < number.val + 256 ^ numberLength width / 2 ∨
          -- Or the expectation is below `2^62` and no number one window higher is.
          (expected < 2 ^ 62 ∧ 2 ^ 62 ≤ number.val + 256 ^ numberLength width)) := by
  rw [ofBE_encodePacketNumberList]
  have bounded := number.isLt
  rcases width with ⟨w, hw⟩
  have casesWidth : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases casesWidth with rfl | rfl | rfl | rfl
  all_goals
    simp only [decodePacketNumber, numberLength, Nat.reduceAdd, Nat.reducePow,
      pure, Except.pure, bind, Except.bind]
    repeat' (split_ifs <;> simp_all [throw, throwThe])
    all_goals omega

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
  have bounded := number.isLt
  have wide : 256 ≤ 256 ^ numberLength width :=
    Nat.le_self_pow (Nat.succ_ne_zero _) 256
  refine (decodePacketNumber_encodePacketNumberList_eq_ok_iff width number expected).mpr
    ⟨by omega, ?_, .inl (by omega)⟩
  cases largestAcked with
  | none => exact .inl sufficient
  | some ack =>
    simp only [WidthSufficient, Option.elim] at sufficient afterAcknowledged
    omega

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

/-! ## Reordered arrivals

A history lists received packets in arrival order, each earlier one allowed before each later one.

It may repeat a packet allowed after itself, as the network can duplicate one.
-/

/-- The smallest window that decodes `number` when it arrives late, at the expectation `expected`.

It covers only the upper side of the exact window, for an expectation of at most `2^62`. -/
def lateArrivalWindow (number : Varint) (expected : Nat) : Nat :=
  if expected < 2 ^ 62 then
    -- Twice the lateness, or the window past which no higher candidate is below `2^62`.
    min (2 * (expected + 1 - number.val)) (2 ^ 62 - number.val)
  else
    -- At the expectation `2^62`, every higher candidate is at least `2^62`.
    2 * (expected + 1 - number.val)

/-- A receiver recovers each packet of `history`, in arrival order, from `expected`.

After each packet, the expectation is one past the largest number received (Appendix A.3). -/
def ReconstructsPacketNumbers (width : Varint → PacketNumberLength) :
    List Varint → Nat → Prop
  | [], _ => True
  | number :: later, expected =>
    decodePacketNumber (width number)
        (Base.ByteOrder.ofBE (encodePacketNumberList (width number) number)) expected =
      .ok number.val ∧
    ReconstructsPacketNumbers width later (max expected (number.val + 1))

/-- A late-arrival window fits iff the upper side of the exact window holds. -/
theorem lateArrivalWindow_le_iff (number : Varint) (expected window : Nat) :
    -- The late-arrival window fits in the window.
    lateArrivalWindow number expected ≤ window ↔
      -- The expectation is less than half a window above the number.
      (expected < number.val + window / 2 ∨
        -- Or the expectation is below `2^62` and no number one window higher is.
        (expected < 2 ^ 62 ∧ 2 ^ 62 ≤ number.val + window)) := by
  unfold lateArrivalWindow
  split <;> omega

/-- No width decodes `number` at or after an expectation whose late window exceeds 4 bytes. -/
private theorem decodePacketNumber_ne_of_lateArrivalWindow (number : Varint)
    (late expected : Nat) (tooLate : 256 ^ 4 < lateArrivalWindow number late)
    (afterLate : late ≤ expected) (width : PacketNumberLength) :
    decodePacketNumber width (Base.ByteOrder.ofBE (encodePacketNumberList width number))
      expected ≠ .ok number.val := by
  intro decoded
  have upper :=
    ((decodePacketNumber_encodePacketNumberList_eq_ok_iff width number expected).mp decoded).2.2
  have notUpper := mt (lateArrivalWindow_le_iff number late (256 ^ 4)).mpr
    (Nat.not_le.mpr tooLate)
  have atMostFour : 256 ^ numberLength width ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) width.isLt
  omega

/-- Every permitted arrival order of some packets decodes iff each packet's window fits.

Each packet is checked at both ends of the initial interval and after each packet before it. -/
theorem forall_reconstructsPacketNumbers_iff (packets : List Varint)
    (arrivesBefore : Varint → Varint → Prop) (width : Varint → PacketNumberLength)
    {lowestExpected highestExpected : Nat}
    -- The initial expectations form a nonempty interval.
    (order : lowestExpected ≤ highestExpected)
    -- The highest initial expectation is at most `2^62`, one past every packet number (§12.3).
    (valid : highestExpected ≤ 2 ^ 62) :
    -- Every history of these packets, in a permitted order, decodes from each initial expectation.
    (∀ history : List Varint, history ⊆ packets → history.Pairwise arrivesBefore →
      ∀ expected, lowestExpected ≤ expected → expected ≤ highestExpected →
        ReconstructsPacketNumbers width history expected) ↔
    ∀ number ∈ packets,
      -- The packet is not too far above the lowest initial expectation.
      (number.val < 256 ^ numberLength (width number) ∨
        number.val ≤ lowestExpected + 256 ^ numberLength (width number) / 2) ∧
      -- The window covers the packet's arrival at the highest initial expectation.
      lateArrivalWindow number highestExpected ≤ 256 ^ numberLength (width number) ∧
      -- The window covers the packet's arrival after each packet allowed before it.
      ∀ earlier ∈ packets, arrivesBefore earlier number →
        lateArrivalWindow number (earlier.val + 1) ≤ 256 ^ numberLength (width number) := by
  constructor
  · intro all number member
    have alone (expected : Nat) (low : lowestExpected ≤ expected)
        (high : expected ≤ highestExpected) :=
      (decodePacketNumber_encodePacketNumberList_eq_ok_iff (width number) number expected).mp
        (all [number] (by simpa using member) (by simp) expected low high).1
    refine ⟨(alone lowestExpected (Nat.le_refl _) order).2.1,
      (lateArrivalWindow_le_iff _ _ _).mpr
        (alone highestExpected order (Nat.le_refl _)).2.2, ?_⟩
    intro earlier earlierMember allowed
    have pair := all [earlier, number] (by simp [earlierMember, member])
      (by simpa using allowed) highestExpected order (Nat.le_refl _)
    have upper := ((decodePacketNumber_encodePacketNumberList_eq_ok_iff (width number) number
      _).mp pair.2.1).2.2
    apply (lateArrivalWindow_le_iff _ _ _).mpr
    omega
  · intro fits history sub permitted expected low high
    have start : ∀ number ∈ history,
        lateArrivalWindow number expected ≤ 256 ^ numberLength (width number) := by
      intro number member
      have upper := (lateArrivalWindow_le_iff _ _ _).mp (fits number (sub member)).2.1
      apply (lateArrivalWindow_le_iff _ _ _).mpr
      omega
    have limit : expected ≤ 2 ^ 62 := by omega
    clear high
    induction history generalizing expected with
    | nil => trivial
    | cons first rest ih =>
      obtain ⟨allowed, restPermitted⟩ := List.pairwise_cons.mp permitted
      have firstMember := sub (List.mem_cons_self (a := first) (l := rest))
      have firstUpper := (lateArrivalWindow_le_iff _ _ _).mp (start first (by simp))
      refine ⟨(decodePacketNumber_encodePacketNumberList_eq_ok_iff (width first) first
          expected).mpr ⟨limit, ?_, firstUpper⟩,
        ih (fun _ member => sub (List.mem_cons_of_mem _ member)) restPermitted _ (by omega) ?_
          ?_⟩
      · have := (fits first firstMember).1
        omega
      · intro number member
        have inHistory := List.mem_cons_of_mem first member
        have atStart := (lateArrivalWindow_le_iff _ _ _).mp (start number inHistory)
        have afterFirst := (lateArrivalWindow_le_iff _ _ _).mp
          ((fits number (sub inHistory)).2.2 first firstMember (allowed number member))
        apply (lateArrivalWindow_le_iff _ _ _).mpr
        omega
      · have := first.isLt
        omega

/-- With widths that meet the bound of §17.1, the arrival orders decode iff each late window fits.

With initial expectations past each acknowledged number, §17.1 covers the lower side. -/
theorem forall_reconstructsPacketNumbers_iff_of_widthSufficient (packets : List Varint)
    (arrivesBefore : Varint → Varint → Prop) (largestAcked : Varint → Option Varint)
    (width : Varint → PacketNumberLength) {lowestExpected highestExpected : Nat}
    -- Each packet's width meets the bound of §17.1 for its largest acknowledged number.
    (sufficient : ∀ number ∈ packets,
      WidthSufficient number (largestAcked number) (width number))
    -- Every initial expectation is past each packet's largest acknowledged number.
    (acknowledged : ∀ number ∈ packets,
      (largestAcked number).elim 0 (fun ack => ack.val + 1) ≤ lowestExpected)
    -- The initial expectations form a nonempty interval.
    (order : lowestExpected ≤ highestExpected)
    -- The highest initial expectation is at most `2^62`, one past every packet number (§12.3).
    (valid : highestExpected ≤ 2 ^ 62) :
    -- Every history of these packets, in a permitted order, decodes from each initial expectation.
    (∀ history : List Varint, history ⊆ packets → history.Pairwise arrivesBefore →
      ∀ expected, lowestExpected ≤ expected → expected ≤ highestExpected →
        ReconstructsPacketNumbers width history expected) ↔
    ∀ number ∈ packets,
      -- The window covers the packet's arrival at the highest initial expectation.
      lateArrivalWindow number highestExpected ≤ 256 ^ numberLength (width number) ∧
      -- The window covers the packet's arrival after each packet allowed before it.
      ∀ earlier ∈ packets, arrivesBefore earlier number →
        lateArrivalWindow number (earlier.val + 1) ≤ 256 ^ numberLength (width number) := by
  refine (forall_reconstructsPacketNumbers_iff packets arrivesBefore width order valid).trans ?_
  refine forall₂_congr fun number member => ?_
  refine ⟨fun bounds => bounds.2, fun fits => ⟨?_, fits⟩⟩
  have bound := acknowledged number member
  have fitsBound := sufficient number member
  revert bound fitsBound
  cases largestAcked number with
  | none =>
    intro _ fitsBound
    exact .inl fitsBound
  | some ack =>
    intro bound fitsBound
    simp only [WidthSufficient, Option.elim] at fitsBound bound
    omega

/-- If 4-byte numbers fail some permitted arrival order, at most two packets defeat every width.

That history fails from one initial expectation of the interval, whatever the widths. -/
theorem exists_short_history_forall_not_reconstructsPacketNumbers (packets : List Varint)
    (arrivesBefore : Varint → Varint → Prop) {lowestExpected highestExpected : Nat}
    -- Some permitted history fails from some initial expectation with 4-byte numbers.
    (fourFails : ¬ ∀ history : List Varint, history ⊆ packets →
      history.Pairwise arrivesBefore → ∀ expected, lowestExpected ≤ expected →
        expected ≤ highestExpected → ReconstructsPacketNumbers (fun _ => 3) history expected) :
    -- Some history fails from some initial expectation under every choice of widths.
    ∃ history expected,
      -- The history is a permitted order of at most two of the packets.
      history ⊆ packets ∧ history.Pairwise arrivesBefore ∧ history.length ≤ 2 ∧
      -- The expectation is one of the initial expectations.
      lowestExpected ≤ expected ∧ expected ≤ highestExpected ∧
      -- No width assignment recovers the history from it.
      ∀ width, ¬ ReconstructsPacketNumbers width history expected := by
  have order : lowestExpected ≤ highestExpected := by
    refine Nat.le_of_not_lt fun above => fourFails fun _ _ _ _ low high => ?_
    omega
  by_cases valid : ¬ highestExpected ≤ 2 ^ 62
  · -- Above `2^62`, the decoder rejects every packet of a failing history.
    simp only [Classical.not_forall] at fourFails
    obtain ⟨history, sub, _, _, _, _, fails⟩ := fourFails
    cases history with
    | nil => exact absurd trivial fails
    | cons number _ =>
      refine ⟨[number], highestExpected, by simpa using (List.cons_subset.mp sub).1, by simp,
        by simp, order, Nat.le_refl _, fun width decoded => ?_⟩
      have := ((decodePacketNumber_encodePacketNumberList_eq_ok_iff (width number) number
        _).mp decoded.1).1
      omega
  rw [Classical.not_not] at valid
  have failing := mt (forall_reconstructsPacketNumbers_iff packets arrivesBefore (fun _ => 3)
    order valid).mpr fourFails
  simp only [Classical.not_forall, Classical.not_and_iff_not_or_not] at failing
  obtain ⟨number, member, failing⟩ := failing
  rcases failing with early | late | afterEarlier
  · refine ⟨[number], lowestExpected, by simpa using member, by simp, by simp, Nat.le_refl _,
      order, fun width decoded => ?_⟩
    have lower := ((decodePacketNumber_encodePacketNumberList_eq_ok_iff (width number) number
      _).mp decoded.1).2.1
    have atMostFour : 256 ^ numberLength (width number) ≤ 256 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (width number).isLt
    have fourBytes : numberLength (3 : PacketNumberLength) = 4 := rfl
    simp only [fourBytes] at early
    omega
  · refine ⟨[number], highestExpected, by simpa using member, by simp, by simp, order,
      Nat.le_refl _, fun width decoded => ?_⟩
    exact decodePacketNumber_ne_of_lateArrivalWindow number highestExpected highestExpected
      (Nat.lt_of_not_ge late) (Nat.le_refl _) _ decoded.1
  · obtain ⟨earlier, earlierMember, allowed, tooLate⟩ := afterEarlier
    refine ⟨[earlier, number], highestExpected, by simp [earlierMember, member],
      by simpa using allowed, by simp, order, Nat.le_refl _, fun width decoded => ?_⟩
    exact decodePacketNumber_ne_of_lateArrivalWindow number (earlier.val + 1) _
      (Nat.lt_of_not_ge tooLate) (Nat.le_max_right _ _) _ decoded.2.1

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem WidthError.code_injective (e₁ e₂ : WidthError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective WidthError.code

end EthLib.Networking.Quic.Packet
