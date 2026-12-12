module

public import EthLib.Serialization.Ssz.Typed.Class
public import EthLib.Serialization.Proofs.Ssz.Codec.Canonicality
public import EthLib.Serialization.Proofs.Ssz.Codec.Totality

/-!
# Proofs: typed SSZ values encode as their untyped values do

A lawful typed value converts to an admissible value of a well-formed SSZ type and back.

The codec theorems of untyped values then carry over to the typed operations.

A lawful projection obeys every law but one: its untyped value may omit part of the value.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType

/--
The laws of a typed SSZ value whose untyped value may omit part of it.

Every typed value stands for a value that its SSZ type admits.

The typed root, bytes and decoding are those of the untyped value.

Reading the untyped value back need not give the typed value, since it may omit a part.
-/
class LawfulSszProjection (α : Type) [SszType α] : Prop where
  /-- The SSZ type is well formed. -/
  wellFormed : (desc α).wellFormed = .ok ()
  /-- Every typed value stands for a value that its SSZ type admits. -/
  fits : ∀ a : α, Fits (desc α) (toValue a)
  /-- An untyped value that reads back is the one its typed value stands for. -/
  toValue_of_ofValue : ∀ {value : Value} {a : α}, ofValue value = .ok a → toValue a = value
  /-- The type never refuses an untyped value that its SSZ type admits. -/
  ofValue_ne_error : ∀ {value : Value} {fault : Err}, Fits (desc α) value →
    ofValue (α := α) value ≠ .error fault
  /-- The root that the type gives a value is the root of its untyped value. -/
  root_eq : ∀ a : α, root a = Ssz.hashTreeRoot (desc α) (toValue a) := by intro; rfl
  /-- The bytes that the type gives a value are the bytes of its untyped value. -/
  encode_eq : ∀ a : α, encode a = Ssz.serialize (desc α) (toValue a) := by
    intro; rfl
  /-- The value that the type reads from bytes is the typed value of their untyped decoding. -/
  decode_eq : ∀ data : ByteArray,
      decode data = (do ofValue (α := α) (← Ssz.deserialize (desc α) data)) := by
    intro; rfl

/--
The laws of a typed SSZ value.

The two conversions are inverse on the values the typed side holds.
-/
class LawfulSszType (α : Type) [SszType α] : Prop where
  /-- The SSZ type is well formed. -/
  wellFormed : (desc α).wellFormed = .ok ()
  /-- Every typed value stands for a value that its SSZ type admits. -/
  fits : ∀ a : α, Fits (desc α) (toValue a)
  /-- Reading back an untyped value gives the typed value it came from. -/
  ofValue_toValue : ∀ a : α, ofValue (toValue a) = .ok a
  /-- An untyped value that reads back is the one its typed value stands for. -/
  toValue_of_ofValue : ∀ {value : Value} {a : α}, ofValue value = .ok a → toValue a = value
  /-- The type never refuses an untyped value that its SSZ type admits. -/
  ofValue_ne_error : ∀ {value : Value} {fault : Err}, Fits (desc α) value →
    ofValue (α := α) value ≠ .error fault
  /-- The root that the type gives a value is the root of its untyped value. -/
  root_eq : ∀ a : α, root a = Ssz.hashTreeRoot (desc α) (toValue a) := by intro; rfl
  /-- The bytes that the type gives a value are the bytes of its untyped value. -/
  encode_eq : ∀ a : α, encode a = Ssz.serialize (desc α) (toValue a) := by
    intro; rfl
  /-- The value that the type reads from bytes is the typed value of their untyped decoding. -/
  decode_eq : ∀ data : ByteArray,
      decode data = (do ofValue (α := α) (← Ssz.deserialize (desc α) data)) := by
    intro; rfl

/-- A lawful typed value is a lawful projection that omits nothing. -/
instance (priority := low) {α : Type} [SszType α] [LawfulSszType α] : LawfulSszProjection α where
  wellFormed := LawfulSszType.wellFormed
  fits := LawfulSszType.fits
  toValue_of_ofValue := LawfulSszType.toValue_of_ofValue
  ofValue_ne_error := LawfulSszType.ofValue_ne_error
  root_eq := LawfulSszType.root_eq
  encode_eq := LawfulSszType.encode_eq
  decode_eq := LawfulSszType.decode_eq

/-- A lawful projection is lawful when each value reads back from its untyped value. -/
theorem LawfulSszType.ofProjection {α : Type} [SszType α] [LawfulSszProjection α]
    (back : ∀ a : α, ofValue (toValue a) = .ok a) : LawfulSszType α where
  wellFormed := LawfulSszProjection.wellFormed
  fits := LawfulSszProjection.fits
  ofValue_toValue := back
  toValue_of_ofValue := LawfulSszProjection.toValue_of_ofValue
  ofValue_ne_error := LawfulSszProjection.ofValue_ne_error
  root_eq := LawfulSszProjection.root_eq
  encode_eq := LawfulSszProjection.encode_eq
  decode_eq := LawfulSszProjection.decode_eq

namespace SszType

variable {α : Type} [SszType α]

section Projection

variable [LawfulSszProjection α]

/-- Serializing a value is the untyped serialization of its untyped value. -/
theorem serialize_eq (a : α) :
    serialize a = Ssz.serialize (desc α) (toValue a) :=
  LawfulSszProjection.encode_eq a

/-- Deserializing bytes is the untyped deserialization, then the typed value of its result. -/
theorem deserialize_eq (data : ByteArray) :
    deserialize α data = (do ofValue (α := α) (← Ssz.deserialize (desc α) data)) :=
  LawfulSszProjection.decode_eq data

/-- The typed bytes are the untyped bytes of the value. -/
theorem serialize_ok_iff {a : α} {data : ByteArray} :
    serialize a = .ok data ↔ Ssz.serialize (desc α) (toValue a) = .ok data := by
  rw [serialize_eq]

/-- The typed root is the root of the untyped value, cut to one 32-byte node. -/
theorem hashTreeRoot_eq (a : α) :
    hashTreeRoot a = (do toChunk (← Ssz.hashTreeRoot (desc α) (toValue a))) := by
  rw [hashTreeRoot, LawfulSszProjection.root_eq]

/-- Deserializing the bytes of a value gives that value, when its untyped value reads back to it. -/
theorem deserialize_serialize_of {a : α} (back : ofValue (toValue a) = .ok a) {data : ByteArray}
    (wrote : serialize a = .ok data) : deserialize α data = .ok a := by
  -- The untyped codec reads back the untyped value, which converts back to the typed one.
  have read := roundTrip_of_encoding LawfulSszProjection.wellFormed (serialize_ok_iff.mp wrote)
  simp [deserialize_eq, read, bind, Except.bind, back]

/-- Bytes that deserialize are the bytes of the value they give, so the decoder is canonical. -/
theorem serialize_deserialize {a : α} {data : ByteArray} (read : deserialize α data = .ok a) :
    serialize a = .ok data := by
  rw [deserialize_eq] at read
  cases decoded : Ssz.deserialize (desc α) data with
  | error fault => simp [decoded, bind, Except.bind] at read
  | ok value =>
    simp only [decoded, bind, Except.bind] at read
    -- The untyped value re-encodes to the same bytes, and the typed value stands for it.
    have wrote := serialize_of_deserialize (desc α) LawfulSszProjection.wellFormed _ _ decoded
    rw [← LawfulSszProjection.toValue_of_ofValue read] at wrote
    exact serialize_ok_iff.mpr wrote

/-- A type of a fixed width serializes each value to exactly that many bytes. -/
theorem serialize_size {a : α} {data : ByteArray} {width : Nat}
    (fixed : (desc α).fixedSize = some width) (wrote : serialize a = .ok data) :
    data.size = width :=
  serialize_size_of_encoding LawfulSszProjection.wellFormed fixed (serialize_ok_iff.mp wrote)

/--
A value serializes, unless a composite part reaches `2^32` bytes.

An offset has four bytes, so a larger part has no offset to point at it.
-/
theorem serialize_ok_or_overflow (a : α) :
    (∃ data, serialize a = .ok data) ∨
    (∃ size, 2 ^ (8 * bytesPerOffset) ≤ size ∧ serialize a = .error (.offsetOverflow size)) := by
  rcases serialize_fits_or_overflow (LawfulSszProjection.fits a) with
    ⟨bytes, wrote⟩ | ⟨size, large, failed⟩
  · exact .inl ⟨bytes, serialize_ok_iff.mpr wrote⟩
  · exact .inr ⟨size, large, by simp [serialize_eq, failed]⟩

end Projection

variable [LawfulSszType α]

/-- Deserializing the bytes of a value gives that value. -/
theorem deserialize_serialize {a : α} {data : ByteArray} (wrote : serialize a = .ok data) :
    deserialize α data = .ok a :=
  deserialize_serialize_of (LawfulSszType.ofValue_toValue a) wrote

/-- Two values with the same bytes are equal. -/
theorem serialize_injective {a b : α} {data : ByteArray} (left : serialize a = .ok data)
    (right : serialize b = .ok data) : a = b :=
  Except.ok.inj ((deserialize_serialize left).symm.trans (deserialize_serialize right))

/-- Bytes that decode to the empty value are empty, when the empty bytes decode to it. -/
theorem size_eq_zero_iff_of_deserialize_empty {empty : α}
    (emptyRead : deserialize α ByteArray.empty = .ok empty) {a : α} {data : ByteArray}
    (wrote : serialize a = .ok data) : data.size = 0 ↔ a = empty := by
  constructor
  · intro size
    have : data = ByteArray.empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero size)
    subst this
    exact Except.ok.inj ((deserialize_serialize wrote).symm.trans emptyRead)
  · rintro rfl
    rw [Except.ok.inj (wrote.symm.trans (serialize_deserialize emptyRead))]
    rfl

end SszType

end EthLib.Serialization.Ssz
