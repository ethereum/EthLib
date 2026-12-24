module

public import EthLib.Serialization.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Class
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: basic typed SSZ values are lawful

Booleans, the unsigned integers and fixed byte vectors convert to SSZ values and back.

An integer type holds exactly the numbers below its bound, so its conversions are inverse.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType

/-- An integer read back at a width is a number below the width's bound, made into a value. -/
theorem SszType.ofUint_ok {α : Type} {width : Nat} {make : Nat → α} {value : Value} {a : α} :
    ofUint width make value = .ok a ↔ ∃ n, value = .uint n ∧ n < 2 ^ (8 * width) ∧ make n = a := by
  cases value with
  | uint n => by_cases below : n < 2 ^ (8 * width) <;> simp [ofUint, below]
  | _ => simp [ofUint]

/-- An integer read straight from its bytes is the one the untyped decoder reads. -/
theorem SszType.decodeUint_eq {α : Type} (width : Nat) (make : Nat → α) (data : ByteArray) :
    decodeUint width make data =
      (do ofUint width make (← Ssz.deserialize (.uint width) data)) := by
  unfold decodeUint
  by_cases size : data.size = width
  · have below := readUint_lt data 0 width (by omega)
    simp [Ssz.deserialize, size, ofUint, below]
  · simp [Ssz.deserialize, size]
    rfl

/-- An integer that fits its width gives the untyped encoder's bytes. -/
theorem SszType.encodeUint_eq (width n : Nat) (below : n < 2 ^ (8 * width)) :
    encodeUint width n = Ssz.serialize (.uint width) (.uint n) := by
  simp [encodeUint, Ssz.serialize, below]

/-- An integer type is lawful when its numbers are exactly those below the bound of its width. -/
theorem LawfulSszType.ofUint
    -- Fix a type with an SSZ instance, a byte width, and maps to and from numbers.
    {α : Type} [SszType α] {width : Nat} (toNat : α → Nat)
    (ofNat : Nat → α)
    -- The SSZ type is the unsigned integer of that width.
    (declared : desc α = .uint width)
    -- The width is one of the six that SSZ defines.
    (sized : [1, 2, 4, 8, 16, 32].contains width = true)
    -- A value stands for the untyped integer of its number.
    (written : ∀ a, toValue a = .uint (toNat a))
    -- An untyped value is read as an integer of the width, through the map from numbers.
    (read : ofValue (α := α) = ofUint width ofNat)
    -- The number of every value is below `2 ^ (8 * width)`.
    (bounded : ∀ a, toNat a < 2 ^ (8 * width))
    -- The map from numbers undoes the map to numbers.
    (left : ∀ a, ofNat (toNat a) = a)
    -- The map to numbers undoes the map from numbers below `2 ^ (8 * width)`.
    (right : ∀ n, n < 2 ^ (8 * width) → toNat (ofNat n) = n)
    -- The root is the untyped root.
    (rooted : ∀ a : α, SszType.root a = Ssz.hashTreeRoot (desc α) (toValue a) := by intro; rfl)
    -- The bytes are the untyped bytes.
    (encoded : ∀ a : α, SszType.encode a = Ssz.serialize (desc α) (toValue a) := by
      intro; rfl)
    -- The decoding is the untyped decoding, then the reading of the untyped value.
    (decoded : ∀ data : ByteArray,
      SszType.decode data = (do ofValue (α := α) (← Ssz.deserialize (desc α) data)) := by
      intro; rfl) :
    -- The type is lawful.
    LawfulSszType α where
  wellFormed := by simp only [declared, Desc.wellFormed, sized, ↓reduceIte]
  fits a := by rw [declared, written]; exact .uint (bounded a)
  ofValue_toValue a := by rw [read, written, ofUint_ok]; exact ⟨_, rfl, bounded a, left a⟩
  toValue_of_ofValue {value a} made := by
    rw [read, ofUint_ok] at made
    obtain ⟨n, rfl, below, rfl⟩ := made
    rw [written, right n below]
  ofValue_ne_error {value fault} fits made := by
    rw [declared] at fits
    cases fits with
    | uint bound =>
      rw [read] at made
      simp [SszType.ofUint, bound] at made
  root_eq := rooted
  encode_eq := encoded
  decode_eq := decoded

instance : LawfulSszType Bool where
  wellFormed := rfl
  fits b := .bool b
  ofValue_toValue _ := rfl
  toValue_of_ofValue {value _} made := by
    cases value <;> cases made
    rfl
  ofValue_ne_error {value fault} fits made := by
    cases fits
    simp [ofValue] at made
  decode_eq data := by
    have kind : SszType.desc Bool = .bool := rfl
    by_cases size : data.size = 1
    · have inside : 0 < data.size := by rw [size]; exact Nat.one_pos
      simp only [decode, kind, Ssz.deserialize, size, bne_self_eq_false,
        Bool.false_eq_true, ite_false, getElem?_pos data 0 inside, Option.getD_some]
      split <;> split <;> simp_all [ofValue]
      rfl
    · simp [decode, kind, Ssz.deserialize, size]
      rfl

instance : LawfulSszType UInt8 :=
  .ofUint UInt8.toNat UInt8.ofNat rfl rfl (fun _ => rfl) rfl UInt8.toNat_lt
    (fun _ => UInt8.ofNat_toNat) (fun _ below => UInt8.toNat_ofNat_of_lt' below)
    (encoded := fun a => encodeUint_eq 1 a.toNat (by simpa using a.toNat_lt))
    (decoded := decodeUint_eq 1 UInt8.ofNat)

instance : LawfulSszType UInt16 :=
  .ofUint UInt16.toNat UInt16.ofNat rfl rfl (fun _ => rfl) rfl UInt16.toNat_lt
    (fun _ => UInt16.ofNat_toNat) (fun _ below => UInt16.toNat_ofNat_of_lt' below)
    (encoded := fun a => encodeUint_eq 2 a.toNat (by simpa using a.toNat_lt))
    (decoded := decodeUint_eq 2 UInt16.ofNat)

instance : LawfulSszType UInt32 :=
  .ofUint UInt32.toNat UInt32.ofNat rfl rfl (fun _ => rfl) rfl UInt32.toNat_lt
    (fun _ => UInt32.ofNat_toNat) (fun _ below => UInt32.toNat_ofNat_of_lt' below)
    (encoded := fun a => encodeUint_eq 4 a.toNat (by simpa using a.toNat_lt))
    (decoded := decodeUint_eq 4 UInt32.ofNat)

instance : LawfulSszType UInt64 :=
  .ofUint UInt64.toNat UInt64.ofNat rfl rfl (fun _ => rfl) rfl UInt64.toNat_lt
    (fun _ => UInt64.ofNat_toNat) (fun _ below => UInt64.toNat_ofNat_of_lt' below)
    (encoded := fun a => encodeUint_eq 8 a.toNat (by simpa using a.toNat_lt))
    (decoded := decodeUint_eq 8 UInt64.ofNat)

instance : LawfulSszType (BitVec 128) :=
  .ofUint BitVec.toNat (BitVec.ofNat 128) rfl rfl (fun _ => rfl) rfl BitVec.isLt
    (fun _ => by simp) (fun _ below => Nat.mod_eq_of_lt below)
    (encoded := fun a => encodeUint_eq 16 a.toNat a.isLt)
    (decoded := decodeUint_eq 16 (BitVec.ofNat 128))

instance : LawfulSszType Base.U256 :=
  .ofUint BitVec.toNat (BitVec.ofNat 256) rfl rfl (fun _ => rfl) rfl BitVec.isLt
    (fun _ => by simp) (fun _ below => Nat.mod_eq_of_lt below)
    (encoded := fun a => encodeUint_eq 32 a.toNat a.isLt)
    (decoded := decodeUint_eq 32 (BitVec.ofNat 256))

instance {n : Nat} [NeZero n] : LawfulSszType (Vector UInt8 n) where
  wellFormed := by simp [desc, Desc.wellFormed, NeZero.ne n]
  fits v := .byteVector v.size_toArray
  ofValue_toValue v := by simp [toValue, ofValue]
  toValue_of_ofValue {value _} made := by
    cases value <;> simp only [ofValue] at made <;> try cases made
    -- Only bytes of the declared count read back, as the vector that holds them.
    rename_i data
    by_cases exact : data.size = n
    · rw [Base.exactBytes_of_size_eq _ exact, Except.ok.injEq] at made
      subst made
      rfl
    · rw [Base.exactBytes_of_size_ne _ exact] at made
      cases made
  ofValue_ne_error {value fault} fits made := by
    cases fits with
    | byteVector exact => simp [ofValue, Base.exactBytes_of_size_eq _ exact] at made
  encode_eq v := by
    by_cases wide : n ≥ 2 ^ (8 * bytesPerOffset)
    · simp [encode, desc, toValue, Ssz.serialize, wide, v.size_toArray, bind, Except.bind, throw,
        throwThe, MonadExceptOf.throw]
    · simp [encode, desc, toValue, Ssz.serialize, wide, v.size_toArray, pure, Except.pure]

/-- A structure around one value keeps the laws of the SSZ type of that value.

It needs its two conversions to undo each other. -/
theorem LawfulSszType.wrapper {α β : Type} [SszType β] [LawfulSszType β] (mk : β → α)
    (get : α → β) (get_mk : ∀ b, get (mk b) = b) (mk_get : ∀ a, mk (get a) = a) :
    @LawfulSszType α (SszType.wrapper mk get) :=
  letI : SszType α := SszType.wrapper mk get
  { wellFormed := LawfulSszType.wellFormed (α := β)
    fits a := LawfulSszType.fits (get a)
    ofValue_toValue a := by
      change mk <$> ofValue (α := β) (toValue (get a)) = .ok a
      rw [LawfulSszType.ofValue_toValue]
      exact congrArg Except.ok (mk_get a)
    toValue_of_ofValue {value a} made := by
      change mk <$> ofValue (α := β) value = .ok a at made
      change toValue (get a) = value
      -- The value read back is the one inside the structure that the untyped value gives.
      cases read : ofValue (α := β) value with
      | error e => rw [read] at made; cases made
      | ok b =>
        rw [read] at made
        cases made
        rw [get_mk]
        exact LawfulSszType.toValue_of_ofValue read
    ofValue_ne_error {value fault} fits made := by
      change mk <$> ofValue (α := β) value = .error fault at made
      -- The value inside is never refused, so neither is the structure.
      cases read : ofValue (α := β) value with
      | error e => exact LawfulSszType.ofValue_ne_error (α := β) fits read
      | ok b => rw [read] at made; cases made
    root_eq a := LawfulSszType.root_eq (get a)
    encode_eq a := LawfulSszType.encode_eq (get a)
    decode_eq data := by
      change mk <$> decode (α := β) data = _
      rw [LawfulSszType.decode_eq (α := β)]
      cases Ssz.deserialize (desc β) data <;> rfl }

end EthLib.Serialization.Ssz
