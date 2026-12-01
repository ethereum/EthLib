module

public import EthLib.Cryptography.Hash.Keccak.Unpad
public import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
import EthLib.Base.Proofs.ByteList
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: unpadding inverts the padding of Keccak

Unpadding a padded message gives the message back, at every positive rate.

Unpadding succeeds only on a padded message, so it inverts the padding exactly on padded strings.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The bytes of a padded message are its message bytes, then its padding bytes. -/
private theorem toList_pad (rate : Nat) (msg : ByteArray) :
    (pad rate msg).toList = msg.toList ++
      List.ofFn fun i : Fin (rate - msg.size % rate) => paddingByte rate msg.size i := by
  simp [EthLib.Base.toList_eq_data_toList, pad, padding_data]

/-- A single padding byte is `0x81`. -/
private theorem ofFn_paddingByte_one {rate len : Nat} (hk : rate - len % rate = 1) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) = [0x81] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  rfl

/-- The padding of a message has one byte, or two bytes or more, at a positive rate. -/
private theorem paddingSize_eq_one_or_add_two {rate : Nat} (hr : 0 < rate) (len : Nat) :
    rate - len % rate = 1 ∨ ∃ m, rate - len % rate = m + 2 := by
  have := Nat.mod_lt len hr
  rcases h : rate - len % rate with _ | _ | m
  · omega
  · exact .inl rfl
  · exact .inr ⟨m, rfl⟩

/-- Two or more padding bytes are a byte `0x01`, zero bytes, and a last byte `0x80`. -/
private theorem ofFn_paddingByte {rate len m : Nat} (hk : rate - len % rate = m + 2) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) =
      0x01 :: List.replicate m 0 ++ [0x80] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn]
  -- Byte 0 is `0x01`, since the last byte comes later.
  --
  -- Byte `i + 1` is zero before the last byte and `0x80` at it.
  rcases i with _ | i
  · simp
  · simp only [List.cons_append, List.length_cons, List.length_append,
      List.length_replicate] at h2
    simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append,
      List.length_replicate]
    split <;> simp_all; split_ifs <;> first | rfl | omega

/-- A string that unpads to a message is that message, padded. -/
theorem pad_eq_of_unpad_eq_some {rate : Nat} {padded msg : ByteArray}
    (h : unpad rate padded = some msg) : pad rate msg = padded := by
  dsimp only [unpad] at h
  split at h
  · cases h
    assumption
  · cases h

/-- At a positive rate, the padding read from the end of a padded message has its true size. -/
theorem trailingPaddingSize_pad {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    trailingPaddingSize (pad rate msg) = rate - msg.size % rate := by
  unfold trailingPaddingSize
  rw [toList_pad, List.reverse_append]
  rcases paddingSize_eq_one_or_add_two hr msg.size with h | ⟨m, h⟩
  · rw [ofFn_paddingByte_one h, h]
    rfl
  · rw [ofFn_paddingByte h, h]
    simp [List.reverse_replicate]

/-- **Unpadding a padded message gives the message**, at every positive rate. -/
theorem unpad_pad {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    unpad rate (pad rate msg) = some msg := by
  -- Stripping the padding bytes read from the end leaves the message.
  have stripped : (pad rate msg).extract 0
      ((pad rate msg).size - trailingPaddingSize (pad rate msg)) = msg := by
    rw [trailingPaddingSize_pad hr]
    exact ByteArray.extract_append_eq_left (by simp [pad])
  simp [unpad, stripped]

/-- **A string unpads to a message exactly when it is that message, padded**, at a positive rate. -/
theorem unpad_eq_some_iff {rate : Nat} (hr : 0 < rate) (padded msg : ByteArray) :
    unpad rate padded = some msg ↔ pad rate msg = padded :=
  ⟨pad_eq_of_unpad_eq_some, fun h => h ▸ unpad_pad hr msg⟩

/--
At a positive rate, the empty string unpads to no message, as a padding has at least one byte.
-/
theorem unpad_empty {rate : Nat} (hr : 0 < rate) : unpad rate ByteArray.empty = none := by
  cases h : unpad rate ByteArray.empty with
  | none => rfl
  | some m =>
    have := lt_size_pad hr m
    rw [(unpad_eq_some_iff hr _ _).1 h] at this
    simp at this

/-- **Whole blocks then one block unpad as that block alone, with the whole blocks in front.**

The last block has exactly the rate in bytes.

When the last block does not unpad, neither does the whole string. -/
theorem unpad_append_block {rate : Nat} {bs B : ByteArray}
    (hbs : bs.size % rate = 0) (hB : B.size = rate) :
    unpad rate (bs ++ B) = (unpad rate B).map (bs ++ ·) := by
  -- At rate zero both strings are empty.
  rcases Nat.eq_zero_or_pos rate with rfl | hr
  · have hbs0 : bs = ByteArray.empty :=
      ByteArray.ext (Array.eq_empty_of_size_eq_zero ((Nat.mod_zero _).symm.trans hbs))
    subst hbs0
    rw [ByteArray.empty_append]
    cases unpad 0 B <;> simp
  -- Whole blocks in front leave the padding of a message unchanged.
  have shift : ∀ m' : ByteArray, padding rate (bs.size + m'.size) = padding rate m'.size :=
    fun m' => padding_congr (by rw [Nat.add_mod, hbs, Nat.zero_add, Nat.mod_mod])
  cases hB' : unpad rate B with
  | some m' =>
    rw [Option.map_some, unpad_eq_some_iff hr, ← (unpad_eq_some_iff hr _ _).1 hB']
    simp only [pad, ByteArray.size_append, shift, ByteArray.append_assoc]
  | none =>
    rw [Option.map_none]
    rcases h : unpad rate (bs ++ B) with _ | m
    · rfl
    exfalso
    rw [unpad_eq_some_iff hr] at h
    have hl := congrArg (fun a : ByteArray => a.data.toList) h
    simp only [pad, ByteArray.data_append, Array.toList_append] at hl
    have hlen : (padding rate m.size).data.toList.length ≤ rate := by simp
    -- The message runs past the whole blocks, since the padding fits in the last block.
    obtain ⟨c, hm, hc⟩ : ∃ c, m.data.toList = bs.data.toList ++ c ∧
        B.data.toList = c ++ (padding rate m.size).data.toList := by
      rcases List.append_eq_append_iff.1 hl with ⟨a, hbs', hP⟩ | ⟨c, hm, hc⟩
      · have ha : a = [] := by
          have := congrArg List.length hP
          have hB'' : B.data.size = rate := hB
          simp only [List.length_append, Array.length_toList, hB''] at this hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst ha
        exact ⟨[], by simpa using hbs'.symm, by simpa using hP.symm⟩
      · exact ⟨c, hm, hc⟩
    -- The rest of the message pads to the last block, so the last block unpads after all.
    have hsize : m.size = bs.size + c.length := by
      simpa using congrArg List.length hm
    have hpad : pad rate ⟨c.toArray⟩ = B := by
      apply ByteArray.ext
      apply Array.toList_inj.1
      simp only [pad, ByteArray.data_append, Array.toList_append, hc]
      rw [hsize, ← shift ⟨c.toArray⟩]
      rfl
    rw [(unpad_eq_some_iff hr _ _).2 hpad] at hB'
    cases hB'

open EthLib.Base in
/-- A block is a `j`-byte message and its padding exactly when its bits from `8 j` on are pad10*1.

Bit `8 i + t` of `n` is bit `t` of byte `i` of the block. -/
theorem exists_pad_eq_iff_testBit {rate : Nat} (hr : 0 < rate) {A : ByteArray}
    (hA : A.size = rate) {n j : Nat}
    (hn : ∀ i < rate, ∀ t < 8, n.testBit (8 * i + t) = (byteAtOrZero A i).toNat.testBit t) :
    (∃ m, pad rate m = A ∧ m.size = j) ↔
      j < rate ∧ ∀ k, 8 * j ≤ k → k ≤ 8 * rate - 1 →
        (n.testBit k ↔ k = 8 * j ∨ k = 8 * rate - 1) := by
  -- Past a `j`-byte message, a padded block sets only bit `8 j` and its last bit `8 rate - 1`.
  have hbit : ∀ m : ByteArray, m.size < rate → ∀ i, m.size ≤ i → i < rate → ∀ t < 8,
      ((byteAtOrZero (pad rate m) i).toNat.testBit t ↔
        8 * i + t = 8 * m.size ∨ 8 * i + t = 8 * rate - 1) := by
    intro m hm i hji hir t ht
    rw [byteAtOrZero_pad_of_le _ hji, Nat.mod_eq_of_lt hm, ite_eq_left (by omega),
      paddingByte_testBit _ _ _ _ ht, Nat.mod_eq_of_lt hm]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  constructor
  · rintro ⟨m, hpad, rfl⟩
    -- The padding adds a byte or more, so a message padded to one block is shorter than the rate.
    have hm : m.size < rate := by
      have h1 := lt_size_pad hr m
      rw [hpad, hA] at h1
      exact h1
    refine ⟨hm, fun k hjk hkr => ?_⟩
    have := hn (k / 8) (by omega) (k % 8) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    rw [this, ← hpad, hbit m hm _ (by omega) (by omega) _ (Nat.mod_lt _ (by decide)),
      Nat.div_add_mod]
  · rintro ⟨hj, hk⟩
    -- The message is the first `j` bytes of the block.
    have hsize : (A.extract 0 j).size = j := by simp [ByteArray.size_extract, hA, Nat.le_of_lt hj]
    have hp : (pad rate (A.extract 0 j)).size = rate := by
      rw [size_pad hr, hsize, blockCount, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mul_one]
    refine ⟨A.extract 0 j, eq_of_byteAtOrZero (by rw [hp, hA]) fun i => ?_, hsize⟩
    rcases Nat.lt_or_ge i j with hij | hji
    -- Below byte `j`, the padded message and the block have the same bytes.
    · rw [byteAtOrZero_pad_of_lt _ (by omega), byteAtOrZero_extract, ite_eq_left (by omega),
        Nat.zero_add]
    rcases Nat.lt_or_ge i rate with hir | hir
    -- From byte `j` to the end of the block, both hold the bits of pad10*1.
    · apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro t
      rcases Nat.lt_or_ge t 8 with ht | ht
      · rw [Bool.eq_iff_iff, hbit _ (by omega) i (by omega) hir t ht, ← hn i hir t ht, hsize,
          hk _ (by omega) (by omega)]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _)
            (Nat.pow_le_pow_right (by decide) ht)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _)
            (Nat.pow_le_pow_right (by decide) ht))]
    -- Past the block, both are 0.
    · rw [byteAtOrZero_of_size_le (by omega), byteAtOrZero_of_size_le (by omega)]

end EthLib.Cryptography.Hash.Keccak
