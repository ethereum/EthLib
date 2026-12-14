module

public import EthLib.Serialization.Rlp.Scalar
public import EthLib.Serialization.Proofs.Rlp.Canonical
public import EthLib.Serialization.Proofs.Rlp.Bound
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.ByteOrder

/-!
# `Serialization.Proofs.Rlp.Scalar`

The decoding of a scalar is the inverse of its encoding, and accepts only canonical input.

The item of a scalar holds that scalar, and an item that holds a scalar is its item.

The bytes `b` decode to the scalar `n` exactly when `b` is the encoding of `n`.

Every scalar below `2^256` has an encoding, so every 256-bit word does.

A scalar below 128 encodes to 1 byte, and one below `2^440` to 1 more than its big-endian bytes.

Under 56 bytes, a scalar's encoding has a closed form and a size bound from its byte width.
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

/-- The item of a scalar holds that scalar. -/
theorem toScalar_scalar (n : Nat) : (Item.scalar n).toScalar = .ok n := by
  -- `BE(n)` has no leading zero byte, and reads back as `n`.
  have hHead : (bigEndian n).data.toList.head? ≠ some 0 := fun h0 =>
    bigEndian_head_ne_zero n 0 h0 rfl
  simp [Item.scalar, Item.toScalar, hHead, bigEndian_value]

/-- An item that holds a scalar is the item of that scalar. -/
theorem eq_scalar_of_toScalar (x : Item) (n : Nat) (h : x.toScalar = .ok n) : x = .scalar n := by
  match x with
  | .bytes data =>
    simp only [Item.toScalar] at h
    by_cases hZero : data.data.toList.head? = some 0
    · simp [hZero] at h
    · simp only [hZero, ite_false, Except.ok.injEq] at h
      subst h
      -- Bytes with no leading zero are `BE` of the number they write.
      have hUnique := bigEndian_unique data.data.toList (fun b hb hb0 => by subst hb0; exact hZero hb)
      simp only [Item.scalar, Item.bytes.injEq]
      exact (Base.byteArray_eq_of_toList hUnique).symm
  | .list _ => simp [Item.toScalar] at h

/-- Two scalars with the same item are equal. -/
theorem scalar_injective (m n : Nat) (h : Item.scalar m = Item.scalar n) : m = n := by
  have := toScalar_scalar m
  rw [h, toScalar_scalar n] at this
  cases this
  rfl

/-- The scalar decoder accepts exactly the encodings of scalars, and returns the scalar. -/
theorem decodeScalar_eq_ok_iff (b : ByteArray) (n : Nat) :
    decodeScalar b = .ok n ↔ encode (.scalar n) = .ok b := by
  constructor
  · intro h
    unfold decodeScalar at h
    cases hDecode : decode b with
    | error e => simp [hDecode, bind, Except.bind] at h
    | ok x =>
      simp only [hDecode, bind, Except.bind] at h
      -- The item decoded is the item of the scalar, and the input is its encoding.
      rw [← eq_scalar_of_toScalar x n h]
      exact encode_decode b x hDecode
  · intro h
    simp [decodeScalar, decode_encode _ b h, bind, Except.bind, toScalar_scalar]

/-- A scalar whose big-endian bytes number fewer than `2^64` has an encoding. -/
theorem encode_scalar_succeeds_iff (n : Nat) :
    (∃ e, encode (.scalar n) = .ok e) ↔ (bigEndian n).size < 2 ^ 64 :=
  encode_bytes_succeeds_iff (bigEndian n)

/-- Every scalar below `2^256` encodes to at most 33 bytes. -/
theorem encode_scalar_exists_ok (n : Nat) (h : n < 2 ^ 256) :
    ∃ e, encode (.scalar n) = .ok e ∧ e.size ≤ 33 := by
  have hSize := bigEndian_size_le n 32 (by simpa using h)
  obtain ⟨e, he, -, hle⟩ := encode_bytes_exists_ok (bigEndian n) (by omega)
  exact ⟨e, he, by have := hle (by omega); omega⟩

/-- Every scalar below `2^256` has an encoding: at most 32 bytes, then a one-byte prefix. -/
theorem encode_scalar_succeeds (n : Nat) (h : n < 2 ^ 256) : ∃ e, encode (.scalar n) = .ok e :=
  (encode_scalar_exists_ok n h).imp fun _ ok => ok.1

/-- `BE(n)` is a single byte below `0x80` exactly when `n` is from 1 to 127. -/
theorem isSingleLowByte_bigEndian (n : Nat) :
    isSingleLowByte (bigEndian n) = true ↔ 0 < n ∧ n < 128 := by
  have hv := bigEndian_value n
  have hs := size_bigEndian n
  unfold isSingleLowByte
  generalize bigEndian n = d at hv hs
  obtain ⟨⟨l⟩⟩ := d
  match l with
  | [b] =>
    have h1 := Base.ByteOrder.ofBE_cons b []
    simp only [List.length_nil, Base.ByteOrder.ofBE_nil] at h1
    have h0 : ∀ h, (ByteArray.mk #[b])[0]'h = b := fun _ => rfl
    simp only [ByteArray.size, List.size_toArray, List.length_singleton] at hs ⊢
    simp only at hv
    simp only [_root_.dite_true, h0, decide_eq_true_eq, UInt8.lt_iff_toNat_lt]
    simp at h1
    have hb := b.toNat_lt
    have : (0x80 : UInt8).toNat = 128 := rfl
    have hn : n ≠ 0 := by rintro rfl; simp at hs
    rw [this]
    omega
  | [] =>
    simp [ByteArray.size] at hv hs ⊢
    omega
  | b :: c :: t =>
    simp [ByteArray.size] at hs ⊢
    have := Base.ByteOrder.pow_byteLength_sub_one_le (x := n)
      (by intro h; subst h; simp at hs)
    rw [← hs] at this
    simp [Nat.pow_succ] at this
    have := Nat.pow_pos (n := t.length) (by decide : 0 < 256)
    omega

/-- A scalar with fewer than 56 bytes encodes to 1 byte below 128, else to 1 more than `BE(n)`. -/
theorem encode_scalar_size (n : Nat) (h : Base.ByteOrder.byteLength n < 56) (e : ByteArray)
    (he : encode (Item.scalar n) = .ok e) :
    e.size = if n < 128 then 1 else 1 + Base.ByteOrder.byteLength n := by
  rw [encode_bytes_size _ _ he, size_bigEndian n, ite_eq_left h]
  have hi := isSingleLowByte_bigEndian n
  by_cases hlow : 0 < n ∧ n < 128
  · rw [ite_eq_left (hi.2 hlow), ite_eq_left hlow.2]
  · rw [Bool.eq_false_iff.2 (mt hi.1 hlow)]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [ite_eq_right (fun h128 => hlow ⟨hpos, h128⟩)]
      simp

/-- A scalar below `256^k`, for `k` below 56, encodes to at most `k + 1` bytes. -/
theorem encode_scalar_size_le {n k : Nat} {e : ByteArray} (hn : n < 256 ^ k) (hk : k < 56)
    (h : encode (Item.scalar n) = .ok e) : e.size ≤ k + 1 := by
  have hb := bigEndian_size_le n k hn
  have := (encode_bytes_size_le _ e h).2 (by omega)
  omega

/-- A scalar `n` under 56 bytes encodes to `n` if `0 < n < 128`, else `0x80 + ‖BE(n)‖ ++ BE(n)`. -/
theorem encode_scalar_eq (n : Nat) (h : Base.ByteOrder.byteLength n < 56) :
    encode (Item.scalar n) =
      .ok (if 0 < n ∧ n < 128 then ⟨#[n.toUInt8]⟩
        else ⟨#[(128 + Base.ByteOrder.byteLength n).toUInt8]⟩ ++ bigEndian n) := by
  have hsz : (bigEndian n).size < 2 ^ 64 := by
    have : (56 : Nat) < 2 ^ 64 := by decide
    rw [size_bigEndian]
    omega
  obtain ⟨e, he⟩ := (encode_scalar_succeeds_iff n).2 hsz
  rw [he]
  congr 1
  have hs := he
  simp only [Item.scalar, encode] at hs
  rcases encodeBytes_ok _ e hs with ⟨hSingle, rfl⟩ | ⟨hSingle, pre, hPre, rfl⟩
  · have hi := (isSingleLowByte_bigEndian n).1 hSingle
    rw [ite_eq_left hi]
    have hv := bigEndian_value n
    have hs1 := size_bigEndian n
    have hs2 : (bigEndian n).size = 1 := by
      have := Base.ByteOrder.byteLength_pos (x := n) (by omega)
      have := Base.ByteOrder.byteLength_le_of_lt (x := n) (k := 1) (by omega)
      omega
    generalize bigEndian n = d at hv hs2
    obtain ⟨⟨l⟩⟩ := d
    match l with
    | [b] =>
      have h1 := Base.ByteOrder.ofBE_cons b []
      simp only [List.length_nil, Base.ByteOrder.ofBE_nil] at h1
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hv h1
      subst hv
      simp [h1]
    | [] => simp [ByteArray.size] at hs2
    | b :: c :: t => simp [ByteArray.size] at hs2
  · have hnot : ¬ (0 < n ∧ n < 128) := fun hh =>
      by simp [(isSingleLowByte_bigEndian n).2 hh] at hSingle
    unfold lengthPrefix at hPre
    rw [size_bigEndian, ite_eq_left h] at hPre
    cases hPre
    rw [ite_eq_right hnot]
    rfl

end EthLib.Serialization.Rlp
