module

public import EthLib.Execution.Evm.Precompiles.Bls12381.G2
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Gas
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Encoding

/-!
# Proofs: `Evm.Precompiles.Bls12381.G2`

This file proves when G2ADD, G2MSM and MAP_FP2_TO_G2 fail and when they succeed.

Each output of the three has 256 bytes.

Each one rejects a wrong input length before it charges gas.

A G2MSM call costs at most `k` separate products, and at most one call on each of two batches.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Bls12381

open EthLib.Base (bind_ok_iff mapError_ok_iff ByteOrder.length_toList_toBE)
open EthLib.Cryptography.Bls (G2 G2.add)

/-- The raw bytes of a G2 point have 192 bytes. -/
theorem length_g2ToBytes (point : G2) : (g2ToBytes point).length = 192 := by
  simp [g2ToBytes]

/-- The padded encoding of a G2 point has 256 bytes. -/
theorem length_padG2_g2ToBytes (point : G2) : (padG2 (g2ToBytes point)).length = 256 := by
  simp [padG2, g2ToBytes, zeroPad, PAD_BYTES]

/-- G2ADD rejects any length other than 512 bytes, whatever the gas. -/
theorem bls12G2Add_invalidInputLength {data : ByteArray} (hsize : data.size ≠ 512) (gas : Nat) :
    bls12G2Add data gas = .error (.invalidInputLength data.size) := by
  simp [bls12G2Add, hsize, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- G2ADD runs out of gas below its price. -/
theorem bls12G2Add_outOfGas {data : ByteArray} (hsize : data.size = 512) {gas : Nat}
    (hgas : gas < GAS_G2ADD) :
    bls12G2Add data gas = .error (.outOfGas GAS_G2ADD gas) := by
  simp [bls12G2Add, hsize, hgas, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- G2ADD succeeds exactly on 512 bytes, with at least its price in gas. -/
theorem bls12G2Add_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- G2ADD returns the output `out`.
    bls12G2Add data gas = .ok out ↔
      -- The input is 512 bytes long.
      data.size = 512 ∧
      -- The gas is at least the price.
      GAS_G2ADD ≤ gas ∧
        -- There are raw bytes `raw0`, `raw1` and points `p0`, `p1` for the two halves.
        ∃ raw0 raw1 p0 p1,
          -- The first 256-byte half has zero padding, and its raw bytes are `raw0`.
          unpadG2 (data.data.toList.take 256) = .ok raw0 ∧
          -- The second half has zero padding, and its raw bytes are `raw1`.
          unpadG2 (data.data.toList.drop 256) = .ok raw1 ∧
          -- The bytes `raw0` decode to a point `p0`, without the subgroup check.
          bytesToG2 raw0 false = .ok p0 ∧
          -- The bytes `raw1` decode to a point `p1`, without the subgroup check.
          bytesToG2 raw1 false = .ok p1 ∧
          -- The output is the padded encoding of the sum of the two points.
          out = ⟨(padG2 (g2ToBytes (G2.add p0 p1))).toArray⟩ := by
  by_cases hsize : data.size ≠ 512
  · simp [bls12G2Add_invalidInputLength hsize gas, hsize]
  · have hsize' : data.size = 512 := Decidable.not_not.mp hsize
    by_cases hgas : gas < GAS_G2ADD
    · simp [bls12G2Add_outOfGas hsize' hgas, hsize', Nat.not_le.mpr hgas]
    · simp only [bls12G2Add, hsize', ne_eq, not_true_eq_false, ↓reduceIte, hgas,
        Nat.not_lt.mp hgas, true_and, bind, Except.bind, pure, Except.pure]
      cases hu0 : unpadG2 (data.data.toList.take 256) <;>
        cases hu1 : unpadG2 (data.data.toList.drop 256) <;> simp
      rename_i raw0 raw1
      cases hp0 : bytesToG2 raw0 false <;>
        cases hp1 : bytesToG2 raw1 false <;> simp [eq_comm]

/-- Every output of G2ADD has 256 bytes. -/
theorem bls12G2Add_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12G2Add data gas = .ok out) :
    out.size = 256 := by
  obtain ⟨-, -, -, -, p0, p1, -, -, -, -, rfl⟩ := (bls12G2Add_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG2_g2ToBytes]

/-! ## G2MSM -/

/-- G2MSM rejects an empty input or a length that is not a whole number of pairs, whatever the gas. -/
theorem bls12G2Msm_invalidInputLength {data : ByteArray}
    (hsize : data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G2 ≠ 0) (gas : Nat) :
    bls12G2Msm data gas = .error (.invalidInputLength data.size) := by
  unfold bls12G2Msm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsize)]
  rfl

/-- G2MSM runs out of gas below its price. -/
theorem bls12G2Msm_outOfGas {data : ByteArray} (hsize : ¬(data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G2 ≠ 0))
    {gas : Nat} (hgas : gas < bls12G2MsmGas (data.size / LENGTH_PER_PAIR_G2)) :
    bls12G2Msm data gas =
      .error (.outOfGas (bls12G2MsmGas (data.size / LENGTH_PER_PAIR_G2)) gas) := by
  unfold bls12G2Msm
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsize)]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hgas)]
  rfl

/-- G2MSM succeeds exactly on a nonzero whole number of 288-byte pairs, with its price in gas. -/
theorem bls12G2Msm_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- G2MSM returns the output `out`.
    bls12G2Msm data gas = .ok out ↔
      -- The input is not empty, and its length is a multiple of the 288-byte pair length.
      ¬(data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G2 ≠ 0) ∧
        -- The gas is at least the price for that number of pairs.
        bls12G2MsmGas (data.size / LENGTH_PER_PAIR_G2) ≤ gas ∧
        -- There are raw pairs `pairs` and a sum `q`.
        ∃ pairs q,
          -- Each point has zero padding, and `pairs` keeps its raw bytes with the 32-byte scalar.
          (chunks LENGTH_PER_PAIR_G2 (data.size / LENGTH_PER_PAIR_G2) data.data.toList).mapM
              (fun pair => do return (← unpadG2 (pair.take 256), pair.drop 256)) = .ok pairs ∧
            -- The multi-scalar multiplication of `pairs` succeeds with the point `q`.
            g2Msm pairs = .ok q ∧
            -- The output is the padded encoding of `q`.
            out = ⟨(padG2 (g2ToBytes q)).toArray⟩ := by
  by_cases hsize : data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G2 ≠ 0
  · rw [bls12G2Msm_invalidInputLength hsize gas]
    exact iff_of_false (by simp) fun h => h.1 hsize
  · by_cases hgas : gas < bls12G2MsmGas (data.size / LENGTH_PER_PAIR_G2)
    · rw [bls12G2Msm_outOfGas hsize hgas]
      exact iff_of_false (by simp) fun h => absurd h.2.1 (Nat.not_le.mpr hgas)
    · unfold bls12G2Msm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsize)]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgas)]
      -- Each step of the `do` block must succeed, and the output is built from the last result.
      simp only [hsize, not_false_eq_true, Nat.not_lt.mp hgas, true_and, bind_ok_iff, pure,
        Except.pure, Except.ok.injEq]
      -- Move both witnesses to the front and turn the output equation around.
      exact ⟨fun ⟨pairs, hm, q, hq, h⟩ => ⟨pairs, q, hm, hq, h.symm⟩,
        fun ⟨pairs, q, hm, hq, h⟩ => ⟨pairs, hm, q, hq, h.symm⟩⟩

/-- Every output of G2MSM has 256 bytes. -/
theorem bls12G2Msm_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12G2Msm data gas = .ok out) :
    out.size = 256 := by
  obtain ⟨-, -, _, _, -, -, rfl⟩ := (bls12G2Msm_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG2_g2ToBytes]

/-- Every entry of the discount table is at most 1000 thousandths. -/
theorem G2_K_DISCOUNT_le : ∀ i : Fin 128, G2_K_DISCOUNT[i] ≤ 1000 := by decide

/-- Every discount is at most 1000 thousandths. -/
theorem discountG2_le (k : Nat) : discountG2 k ≤ MULTIPLIER :=
  msmDiscount_le G2_K_DISCOUNT_le (by decide) k

/-- The price of `k` pairs is at most the price of `k` separate products. -/
theorem bls12G2MsmGas_le (k : Nat) : bls12G2MsmGas k ≤ k * GAS_G2MUL :=
  msmGas_le G2_K_DISCOUNT_le (by decide) GAS_G2MUL k

/-- Past 128 pairs, the discount stays at 524 thousandths. -/
theorem discountG2_of_lt {k : Nat} (hk : 128 < k) : discountG2 k = 524 :=
  msmDiscount_of_lt G2_K_DISCOUNT G2_MAX_DISCOUNT hk

/-- No entry of the discount table exceeds the entry before it. -/
theorem G2_K_DISCOUNT_succ_le : ∀ i : Fin 127, G2_K_DISCOUNT[i.val + 1] ≤ G2_K_DISCOUNT[i.val] := by
  decide

/-- From 1 pair on, more pairs never raise the discount. -/
theorem discountG2_le_of_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    discountG2 b ≤ discountG2 a :=
  msmDiscount_le_of_le G2_K_DISCOUNT_succ_le (by decide) ha hab

/-- Inside the table, two more pairs lower the discount strictly. -/
private theorem discountG2_add_two_lt : ∀ k : Fin 126,
    1 ≤ k.val → discountG2 (k.val + 2) < discountG2 k.val := by
  decide

/-- From 127 pairs on, the discount stays at 524 thousandths. -/
private theorem discountG2_of_le {k : Nat} (hk : 127 ≤ k) : discountG2 k = 524 := by
  by_cases h : k = 127 ∨ k = 128
  · rcases h with rfl | rfl <;> rfl
  · exact discountG2_of_lt (by omega)

/-- Below 127 pairs on the left, and unless each count is 1, adding lowers a discount. -/
private theorem discountG2_add_lt_left {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha127 : a < 127)
    (h11 : ¬(a = 1 ∧ b = 1)) :
    discountG2 (a + b) < discountG2 a ∨ discountG2 (a + b) < discountG2 b := by
  by_cases hb1 : b = 1
  · -- One pair has the full price: 1000 thousandths, and 3 pairs already have 923.
    subst hb1
    right
    have h1 : discountG2 (a + 1) ≤ discountG2 3 := discountG2_le_of_le (by omega) (by omega)
    have h2 : discountG2 3 = 923 := rfl
    have h3 : discountG2 1 = 1000 := rfl
    omega
  · left
    by_cases ha125 : a ≤ 125
    · have h1 : discountG2 (a + b) ≤ discountG2 (a + 2) :=
        discountG2_le_of_le (by omega) (by omega)
      have h2 : discountG2 (a + 2) < discountG2 a := discountG2_add_two_lt ⟨a, by omega⟩ ha
      omega
    · -- The last step of the table: 126 pairs have 525 thousandths, and the tail has 524.
      have ha126 : a = 126 := by omega
      subst ha126
      have h1 : discountG2 (126 + b) = 524 := discountG2_of_le (by omega)
      have h2 : discountG2 126 = 525 := rfl
      omega

/-- Unless both counts reach 127 pairs or each is 1, combining them lowers a discount. -/
private theorem discountG2_add_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ¬(127 ≤ a ∧ 127 ≤ b)) (h11 : ¬(a = 1 ∧ b = 1)) :
    discountG2 (a + b) < discountG2 a ∨ discountG2 (a + b) < discountG2 b := by
  by_cases ha127 : a < 127
  · exact discountG2_add_lt_left ha hb ha127 h11
  · have h' := discountG2_add_lt_left hb ha (by omega) (fun hh => h11 ⟨hh.2, hh.1⟩)
    rw [Nat.add_comm b a] at h'
    exact h'.symm

/-- The G2 price counts in halves, since 22500 / 1000 = 45 / 2, then rounds down. -/
private theorem bls12G2MsmGas_eq (k : Nat) : bls12G2MsmGas k = 45 * k * discountG2 k / 2 := by
  have h : bls12G2MsmGas k = k * 22500 * discountG2 k / 1000 := rfl
  rw [h]
  have e1 : k * 22500 * discountG2 k = 22500 * (k * discountG2 k) := by
    rw [Nat.mul_comm k 22500, Nat.mul_assoc]
  have e2 : 45 * k * discountG2 k = 45 * (k * discountG2 k) :=
    Nat.mul_assoc 45 k (discountG2 k)
  rw [e1, e2]
  omega

/-- Unless a count is 0, each is 1, or both reach 127 pairs, one G2MSM call costs less. -/
private theorem bls12G2MsmGas_add_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (htail : ¬(127 ≤ a ∧ 127 ≤ b)) (h11 : ¬(a = 1 ∧ b = 1)) :
    bls12G2MsmGas (a + b) < bls12G2MsmGas a + bls12G2MsmGas b := by
  rw [bls12G2MsmGas_eq, bls12G2MsmGas_eq, bls12G2MsmGas_eq]
  have hp1 : a * discountG2 (a + b) ≤ a * discountG2 a :=
    Nat.mul_le_mul_left a (discountG2_le_of_le ha (by omega))
  have hp2 : b * discountG2 (a + b) ≤ b * discountG2 b :=
    Nat.mul_le_mul_left b (discountG2_le_of_le hb (by omega))
  have e1 : 45 * (a + b) * discountG2 (a + b) =
      45 * (a * discountG2 (a + b)) + 45 * (b * discountG2 (a + b)) := by
    rw [Nat.left_distrib, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [e1, Nat.mul_assoc 45 a, Nat.mul_assoc 45 b]
  rcases discountG2_add_lt ha hb htail h11 with hd | hd
  · have hs : a * discountG2 (a + b) < a * discountG2 a := (Nat.mul_lt_mul_left (by omega)).mpr hd
    omega
  · have hs : b * discountG2 (a + b) < b * discountG2 b := (Nat.mul_lt_mul_left (by omega)).mpr hd
    omega

/-- One G2MSM call on two batches costs the same as one call on each exactly in three cases.

One count is zero, a count that the precompile rejects.

Or each count is 1 pair.

Or both counts have at least 127 pairs. -/
theorem bls12G2MsmGas_add_eq_iff (a b : Nat) :
    -- The price of `a + b` pairs equals the sum of the prices of `a` and of `b` pairs.
    bls12G2MsmGas (a + b) = bls12G2MsmGas a + bls12G2MsmGas b ↔
      -- One count is zero, each count is 1 pair, or both reach the flat tail of the discount.
      a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) ∨ 127 ≤ a ∧ 127 ≤ b := by
  by_cases ha : a = 0
  · subst ha
    simp [bls12G2MsmGas_eq]
  by_cases hb : b = 0
  · subst hb
    simp [bls12G2MsmGas_eq]
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    -- Two pairs keep the full price of 1000 thousandths.
    simp only [and_self, true_or, or_true, iff_true]
    decide
  by_cases htail : 127 ≤ a ∧ 127 ≤ b
  · simp only [htail, and_self, or_true, iff_true]
    rw [bls12G2MsmGas_eq, bls12G2MsmGas_eq, bls12G2MsmGas_eq, discountG2_of_le (by omega),
      discountG2_of_le htail.1, discountG2_of_le htail.2]
    -- In the tail, 45 * 524 is even, so no price rounds.
    omega
  · have hlt := bls12G2MsmGas_add_lt (by omega) (by omega) htail h11
    simp only [ha, hb, h11, htail, or_self, iff_false]
    omega

/-- One G2MSM call on two batches never costs more than one call on each batch. -/
theorem bls12G2MsmGas_add_le (a b : Nat) :
    -- The price of `a + b` pairs is at most the sum of the prices of `a` and of `b` pairs.
    bls12G2MsmGas (a + b) ≤ bls12G2MsmGas a + bls12G2MsmGas b := by
  by_cases h : a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) ∨ 127 ≤ a ∧ 127 ≤ b
  · exact Nat.le_of_eq ((bls12G2MsmGas_add_eq_iff a b).mpr h)
  · exact Nat.le_of_lt (bls12G2MsmGas_add_lt (by omega) (by omega) (by omega) (by omega))

/-! ## MAP_FP2_TO_G2 -/

/-- MAP_FP2_TO_G2 rejects any length other than 128 bytes, whatever the gas. -/
theorem bls12MapFp2ToG2_invalidInputLength {data : ByteArray} (hsize : data.size ≠ 128) (gas : Nat) :
    bls12MapFp2ToG2 data gas = .error (.invalidInputLength data.size) := by
  unfold bls12MapFp2ToG2
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsize)]
  rfl

/-- MAP_FP2_TO_G2 runs out of gas below its price. -/
theorem bls12MapFp2ToG2_outOfGas {data : ByteArray} (hsize : data.size = 128) {gas : Nat} (hgas : gas < GAS_G2MAP) :
    bls12MapFp2ToG2 data gas = .error (.outOfGas GAS_G2MAP gas) := by
  unfold bls12MapFp2ToG2
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true hgas)]
  rfl

/-- MAP_FP2_TO_G2 succeeds exactly on 128 bytes, with at least its price in gas.

Both paddings must be zero, and both field elements must be below the modulus.

The map of that element of `Fp2` to the twist must succeed.

The output is the padded encoding of the mapped point. -/
theorem bls12MapFp2ToG2_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    bls12MapFp2ToG2 data gas = .ok out ↔
      data.size = 128 ∧ GAS_G2MAP ≤ gas ∧
        ∃ c0 c1 u P, unpadFp (data.data.toList.take 64) = .ok c0 ∧
          unpadFp (data.data.toList.drop 64) = .ok c1 ∧ bytesToFq2 (c0 ++ c1) = .ok u ∧
          Cryptography.Bls.MapToCurve.mapToG2 u = .ok P ∧
          out = ⟨(padG2 (g2ToBytes P)).toArray⟩ := by
  by_cases hsize : data.size ≠ 128
  · rw [bls12MapFp2ToG2_invalidInputLength hsize gas]
    exact iff_of_false (by simp) fun h => hsize h.1
  · have hsize' : data.size = 128 := Decidable.not_not.mp hsize
    by_cases hgas : gas < GAS_G2MAP
    · rw [bls12MapFp2ToG2_outOfGas hsize' hgas]
      exact iff_of_false (by simp) fun h => absurd h.2.1 (Nat.not_le.mpr hgas)
    · simp only [bls12MapFp2ToG2, hgas, ↓reduceIte, hsize', Nat.not_lt.mp hgas, true_and]
      constructor
      · intro h
        obtain ⟨c0, h0, h⟩ := bind_ok_iff.mp h
        obtain ⟨c1, h1, h⟩ := bind_ok_iff.mp h
        obtain ⟨u, hu, h⟩ := bind_ok_iff.mp h
        obtain ⟨P, hp, h⟩ := bind_ok_iff.mp h
        exact ⟨c0, c1, u, P, h0, h1, hu, mapError_ok_iff.mp hp, (Except.ok.inj h).symm⟩
      · rintro ⟨c0, c1, u, P, h0, h1, hu, hp, rfl⟩
        exact bind_ok_iff.mpr ⟨c0, h0, bind_ok_iff.mpr ⟨c1, h1, bind_ok_iff.mpr ⟨u, hu,
          bind_ok_iff.mpr ⟨P, mapError_ok_iff.mpr hp, rfl⟩⟩⟩⟩

/-- Every output of MAP_FP2_TO_G2 has 256 bytes. -/
theorem bls12MapFp2ToG2_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12MapFp2ToG2 data gas = .ok out) :
    out.size = 256 := by
  obtain ⟨-, -, _, _, _, _, -, -, -, -, rfl⟩ := (bls12MapFp2ToG2_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG2_g2ToBytes]

end EthLib.Execution.Evm.Precompiles.Bls12381
