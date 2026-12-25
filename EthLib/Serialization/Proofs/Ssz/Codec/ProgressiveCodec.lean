module

public import EthLib.Serialization.Proofs.Ssz.Codec.CanonicalBits

/-!
The progressive types serialize and deserialize as their base types.

[EIP-7916][eip7916] states it for the progressive list and bitlist, without a limit.

[EIP-7495][eip7495] states it for the progressive container.

[eip7495]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7495.md#serialization
[eip7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#serialization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-! ## Progressive lists -/

/-- A progressive list without a limit encodes as a list of any limit at least its length. -/
theorem serialize_progressiveList_none (element : Desc) (elements : List Value) (cap : Nat)
    (h : elements.length ≤ cap) :
    serialize (.progressiveList element none) (.seq elements) =
      serialize (.list element cap) (.seq elements) := by
  simp [serialize, boundCheck, h, Bind.bind, Except.bind]

/-- A limit of at least `2^32 - 1` never refuses a sequence that the reader accepts. -/
private theorem listSlices_none_eq (element : Desc) (cap : Nat) (data : Bytes)
    (hcap : 2 ^ (8 * bytesPerOffset) - 1 ≤ cap) :
    listSlices element none data = listSlices element (some cap) data := by
  unfold listSlices
  by_cases h1 : data.size ≥ 2 ^ (8 * bytesPerOffset)
  · simp [h1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  by_cases h2 : data.size = 0
  · simp [h2]
  cases hf : element.fixedSize with
  | some width =>
    have h3 : ¬ cap < data.size / width := by
      have := Nat.div_le_self data.size width
      have : 2 ^ (8 * bytesPerOffset) - 1 ≤ cap := hcap
      omega
    by_cases hw : width = 0 <;> by_cases hm : data.size % width = 0 <;>
      simp [h1, h2, hw, hm, h3]
  | none =>
    simp [h1, h2]
    by_cases short : data.size < bytesPerOffset
    · simp [short]
    simp only [dite_eq_right short]
    let first := readUint data 0 bytesPerOffset (Nat.le_of_not_lt short)
    by_cases hd : data.size < first
    · unfold first at hd
      simp [hd, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · have h3 : ¬ cap < first / bytesPerOffset := by
        have := Nat.div_le_self first bytesPerOffset
        have : 2 ^ (8 * bytesPerOffset) - 1 ≤ cap := hcap
        omega
      unfold first at hd h3
      simp [hd, h3, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/--
A progressive list without a limit decodes as a list of any limit of at least `2^32 - 1`.

Both refuse an input of `2^32` bytes or more, and a shorter one holds at most `2^32 - 1` elements.
-/
theorem deserialize_progressiveList_none (element : Desc) (data : Bytes) (cap : Nat)
    (h : 2 ^ (8 * bytesPerOffset) - 1 ≤ cap) :
    deserialize (.progressiveList element none) data = deserialize (.list element cap) data := by
  unfold deserialize
  rw [listSlices_none_eq element cap data h]

/-! ## Progressive bitlists -/

/-- A progressive bitlist without a limit encodes as a bitlist of any limit at least its length. -/
theorem serialize_progressiveBitList_none (bits : Array Bool) (cap : Nat) (h : bits.size ≤ cap) :
    serialize (.progressiveBitList none) (.bits bits) = serialize (.bitList cap) (.bits bits) := by
  simp [serialize, boundCheck, h, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A limit of eight bits per input byte, less one, never refuses a delimited encoding. -/
private theorem unpackDelimited_none_eq (cap : Nat) (data : Bytes) (h : 8 * data.size ≤ cap + 1) :
    unpackDelimited none data = unpackDelimited (some cap) data := by
  unfold unpackDelimited
  by_cases h0 : data.size = 0
  · simp [h0, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  have := highestBit_lt (data[data.size - 1]?.getD 0)
  have hc : ¬ cap < 8 * (data.size - 1) + highestBit (data[data.size - 1]?.getD 0) := by omega
  simp [hc, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/--
An unbounded progressive bitlist decodes as a bitlist of limit at least `8 * n - 1`, for `n` bytes.

The last set bit of the input closes the sequence, so at most that many bits come before it.
-/
theorem deserialize_progressiveBitList_none (data : Bytes) (cap : Nat)
    (h : 8 * data.size ≤ cap + 1) :
    deserialize (.progressiveBitList none) data = deserialize (.bitList cap) data := by
  unfold deserialize
  rw [unpackDelimited_none_eq cap data h]

/-! ## Progressive containers -/

/-- A progressive container encodes as the container of its declared fields. -/
theorem serialize_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (value : Value) :
    serialize (.progressiveContainer active names fields) value =
      serialize (.container names fields) value := by
  cases value <;> rfl

/-- A progressive container decodes as the container of its declared fields. -/
theorem deserialize_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (data : Bytes) :
    deserialize (.progressiveContainer active names fields) data =
      deserialize (.container names fields) data := by
  unfold deserialize
  rfl

end EthLib.Serialization.Ssz
