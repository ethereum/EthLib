module

public import EthLib.Execution.Evm.Precompiles.Bls12381.G1
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Gas
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Encoding

/-!
# Proofs: `Evm.Precompiles.Bls12381.G1`

This file proves when G1ADD, G1MSM and MAP_FP_TO_G1 fail and when they succeed.

Each output of the three has 128 bytes.

Each one rejects a wrong input length before it charges gas.

The discount of G1MSM never raises the price above that of `k` separate products.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Bls12381

open EthLib.Base (bind_ok_iff mapError_ok_iff ByteOrder.length_toList_toBE)
open EthLib.Cryptography.Bls (G1)

/-- The raw bytes of a G1 point have 96 bytes. -/
theorem length_g1ToBytes (point : G1) : (g1ToBytes point).length = 96 := by
  simp [g1ToBytes]

/-- The padded encoding of a G1 point has 128 bytes. -/
theorem length_padG1_g1ToBytes (point : G1) : (padG1 (g1ToBytes point)).length = 128 := by
  simp [padG1, g1ToBytes, zeroPad, PAD_BYTES]

/-- G1ADD rejects any length other than 256 bytes, whatever the gas. -/
theorem bls12G1Add_invalidInputLength {data : ByteArray} (hsize : data.size ≠ 256) (gas : Nat) :
    bls12G1Add data gas = .error (.invalidInputLength data.size) := by
  simp [bls12G1Add, hsize, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- G1ADD runs out of gas below its price. -/
theorem bls12G1Add_outOfGas {data : ByteArray} (hsize : data.size = 256) {gas : Nat}
    (hgas : gas < GAS_G1ADD) :
    bls12G1Add data gas = .error (.outOfGas GAS_G1ADD gas) := by
  simp [bls12G1Add, hsize, hgas, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- G1ADD succeeds exactly on 256 bytes, with at least its price in gas. -/
theorem bls12G1Add_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- G1ADD returns the output `out`.
    bls12G1Add data gas = .ok out ↔
      -- The input is 256 bytes long.
      data.size = 256 ∧
      -- The gas is at least the price.
      GAS_G1ADD ≤ gas ∧
        -- There are raw bytes `raw0`, `raw1` and points `p0`, `p1` for the two halves.
        ∃ raw0 raw1 p0 p1,
          -- The first 128-byte half has zero padding, and its raw bytes are `raw0`.
          unpadG1 (data.data.toList.take 128) = .ok raw0 ∧
          -- The second half has zero padding, and its raw bytes are `raw1`.
          unpadG1 (data.data.toList.drop 128) = .ok raw1 ∧
          -- The bytes `raw0` decode to a point `p0`, without the subgroup check.
          bytesToG1 raw0 false = .ok p0 ∧
          -- The bytes `raw1` decode to a point `p1`, without the subgroup check.
          bytesToG1 raw1 false = .ok p1 ∧
          -- The output is the padded encoding of the sum of the two points.
          out = ⟨(padG1 (g1ToBytes (G1.add p0 p1))).toArray⟩ := by
  by_cases hsize : data.size ≠ 256
  · simp [bls12G1Add_invalidInputLength hsize gas, hsize]
  · have hsize' : data.size = 256 := Decidable.not_not.mp hsize
    by_cases hgas : gas < GAS_G1ADD
    · simp [bls12G1Add_outOfGas hsize' hgas, hsize', Nat.not_le.mpr hgas]
    · simp only [bls12G1Add, hsize', ne_eq, not_true_eq_false, ↓reduceIte, hgas,
        Nat.not_lt.mp hgas, true_and, bind, Except.bind, pure, Except.pure]
      cases hu0 : unpadG1 (data.data.toList.take 128) <;>
        cases hu1 : unpadG1 (data.data.toList.drop 128) <;> simp
      rename_i raw0 raw1
      cases hp0 : bytesToG1 raw0 false <;>
        cases hp1 : bytesToG1 raw1 false <;> simp [eq_comm]

/-- Every output of G1ADD has 128 bytes. -/
theorem bls12G1Add_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12G1Add data gas = .ok out) :
    out.size = 128 := by
  obtain ⟨-, -, -, -, p0, p1, -, -, -, -, rfl⟩ := (bls12G1Add_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG1_g1ToBytes]

/-! ## G1MSM -/

/-- G1MSM rejects an empty input or a length that is not a whole number of pairs, whatever the gas. -/
theorem bls12G1Msm_invalidInputLength {data : ByteArray}
    (hsize : data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G1 ≠ 0) (gas : Nat) :
    bls12G1Msm data gas = .error (.invalidInputLength data.size) := by
  unfold bls12G1Msm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsize)]
  rfl

/-- G1MSM runs out of gas below its price. -/
theorem bls12G1Msm_outOfGas {data : ByteArray} (hsize : ¬(data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G1 ≠ 0))
    {gas : Nat} (hgas : gas < bls12G1MsmGas (data.size / LENGTH_PER_PAIR_G1)) :
    bls12G1Msm data gas =
      .error (.outOfGas (bls12G1MsmGas (data.size / LENGTH_PER_PAIR_G1)) gas) := by
  unfold bls12G1Msm
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsize)]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hgas)]
  rfl

/-- G1MSM succeeds exactly on a nonzero whole number of 160-byte pairs, with its price in gas. -/
theorem bls12G1Msm_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    -- G1MSM returns the output `out`.
    bls12G1Msm data gas = .ok out ↔
      -- The input is not empty, and its length is a multiple of the 160-byte pair length.
      ¬(data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G1 ≠ 0) ∧
        -- The gas is at least the price for that number of pairs.
        bls12G1MsmGas (data.size / LENGTH_PER_PAIR_G1) ≤ gas ∧
        -- There are raw pairs `pairs` and a sum `q`.
        ∃ pairs q,
          -- Each point has zero padding, and `pairs` keeps its raw bytes with the 32-byte scalar.
          (chunks LENGTH_PER_PAIR_G1 (data.size / LENGTH_PER_PAIR_G1) data.data.toList).mapM
              (fun pair => do return (← unpadG1 (pair.take 128), pair.drop 128)) = .ok pairs ∧
            -- The multi-scalar multiplication of `pairs` succeeds with the point `q`.
            g1Msm pairs = .ok q ∧
            -- The output is the padded encoding of `q`.
            out = ⟨(padG1 (g1ToBytes q)).toArray⟩ := by
  by_cases hsize : data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G1 ≠ 0
  · rw [bls12G1Msm_invalidInputLength hsize gas]
    exact iff_of_false (by simp) fun h => h.1 hsize
  · by_cases hgas : gas < bls12G1MsmGas (data.size / LENGTH_PER_PAIR_G1)
    · rw [bls12G1Msm_outOfGas hsize hgas]
      exact iff_of_false (by simp) fun h => absurd h.2.1 (Nat.not_le.mpr hgas)
    · unfold bls12G1Msm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsize)]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgas)]
      -- Each step of the `do` block must succeed, and the output is built from the last result.
      simp only [hsize, not_false_eq_true, Nat.not_lt.mp hgas, true_and, bind_ok_iff, pure,
        Except.pure, Except.ok.injEq]
      -- Move both witnesses to the front and turn the output equation around.
      exact ⟨fun ⟨pairs, hm, q, hq, h⟩ => ⟨pairs, q, hm, hq, h.symm⟩,
        fun ⟨pairs, q, hm, hq, h⟩ => ⟨pairs, hm, q, hq, h.symm⟩⟩

/-- Every output of G1MSM has 128 bytes. -/
theorem bls12G1Msm_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12G1Msm data gas = .ok out) :
    out.size = 128 := by
  obtain ⟨-, -, _, _, -, -, rfl⟩ := (bls12G1Msm_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG1_g1ToBytes]

/-- Every entry of the discount table is at most 1000 thousandths. -/
theorem G1_K_DISCOUNT_le : ∀ i : Fin 128, G1_K_DISCOUNT[i] ≤ 1000 := by decide

/-- Every discount is at most 1000 thousandths. -/
theorem discountG1_le (k : Nat) : discountG1 k ≤ MULTIPLIER :=
  msmDiscount_le G1_K_DISCOUNT_le (by decide) k

/-- The price of `k` pairs is at most the price of `k` separate products. -/
theorem bls12G1MsmGas_le (k : Nat) : bls12G1MsmGas k ≤ k * GAS_G1MUL :=
  msmGas_le G1_K_DISCOUNT_le (by decide) GAS_G1MUL k

/-- Past 128 pairs, the discount stays at 519 thousandths. -/
theorem discountG1_of_lt {k : Nat} (hk : 128 < k) : discountG1 k = 519 :=
  msmDiscount_of_lt G1_K_DISCOUNT G1_MAX_DISCOUNT hk

/-- Table bounds and monotonicity facts over the first 128 entries of the G1 discount table. -/
private theorem discountG1_table_facts : ∀ k : Fin 129,
    (1 ≤ k.val → k.val < 128 → discountG1 (k.val + 1) ≤ discountG1 k.val) ∧
    (1 ≤ k.val → k.val ≤ 126 → discountG1 (k.val + 2) < discountG1 k.val) := by decide

/-- From 128 pairs onward, the G1 discount stays at 519 thousandths. -/
private theorem discountG1_of_le {k : Nat} (hk : 128 ≤ k) : discountG1 k = 519 := by
  by_cases h : k = 128
  · subst h
    rfl
  · exact discountG1_of_lt (by omega)

/-- The G1 discount does not rise with the pair count from 1 pair onward. -/
private theorem discountG1_anti {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    discountG1 b ≤ discountG1 a := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hb : a + d < 128
    · have hstep : discountG1 (a + (d + 1)) ≤ discountG1 (a + d) := by
        have he : a + (d + 1) = (a + d) + 1 := by omega
        rw [he]
        exact (discountG1_table_facts ⟨a + d, by omega⟩).1
          (Nat.le_trans ha (Nat.le_add_right a d)) hb
      exact Nat.le_trans hstep ih
    · have h : discountG1 (a + (d + 1)) = discountG1 (a + d) := by
        rw [discountG1_of_le (by omega), discountG1_of_le (by omega)]
      rw [h]
      exact ih

/-- Below the flat tail on the left, adding two positive G1 counts lowers a discount. -/
private theorem discountG1_add_lt_left {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha128 : a < 128) :
    discountG1 (a + b) < discountG1 a ∨ discountG1 (a + b) < discountG1 b := by
  by_cases hb1 : b = 1
  · subst hb1
    right
    have h1 : discountG1 (a + 1) ≤ discountG1 2 :=
      discountG1_anti (a := 2) (b := a + 1) (by omega) (by omega)
    have h2 : discountG1 2 = 949 := rfl
    have h3 : discountG1 1 = 1000 := rfl
    omega
  · left
    by_cases ha126 : a ≤ 126
    · have h1 : discountG1 (a + b) ≤ discountG1 (a + 2) :=
        discountG1_anti (by omega) (by omega)
      have h2 : discountG1 (a + 2) < discountG1 a :=
        (discountG1_table_facts ⟨a, by omega⟩).2 ha ha126
      omega
    · have ha127 : a = 127 := by omega
      subst ha127
      have h1 : discountG1 (127 + b) = 519 := discountG1_of_le (by omega)
      have h2 : discountG1 127 = 520 := rfl
      omega

/-- Outside the flat tail, combining two positive G1 counts lowers at least one discount. -/
private theorem discountG1_add_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ¬(128 ≤ a ∧ 128 ≤ b)) :
    discountG1 (a + b) < discountG1 a ∨ discountG1 (a + b) < discountG1 b := by
  by_cases ha128 : a < 128
  · exact discountG1_add_lt_left ha hb ha128
  · have h' := discountG1_add_lt_left hb ha (by omega)
    rw [Nat.add_comm b a] at h'
    exact h'.symm

/-- Exact closed form of the G1 MSM gas price without division. -/
private theorem bls12G1MsmGas_eq (k : Nat) : bls12G1MsmGas k = 12 * k * discountG1 k := by
  have h : bls12G1MsmGas k = k * 12000 * discountG1 k / 1000 := rfl
  rw [h, Nat.mul_comm k 12000, Nat.mul_assoc, Nat.mul_assoc 12 k (discountG1 k)]
  omega

/-- Batching two G1 multi-scalar multiplications never costs more gas than running them apart. -/
theorem bls12G1MsmGas_add_le (a b : Nat) :
    -- The batched price is at most the sum of the two separate prices.
    bls12G1MsmGas (a + b) ≤ bls12G1MsmGas a + bls12G1MsmGas b := by
  rw [bls12G1MsmGas_eq, bls12G1MsmGas_eq, bls12G1MsmGas_eq]
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases hb : b = 0
  · subst hb
    simp
  have hx1 : discountG1 (a + b) ≤ discountG1 a := discountG1_anti (by omega) (by omega)
  have hx2 : discountG1 (a + b) ≤ discountG1 b := discountG1_anti (by omega) (by omega)
  have hp1 : a * discountG1 (a + b) ≤ a * discountG1 a := Nat.mul_le_mul_left a hx1
  have hp2 : b * discountG1 (a + b) ≤ b * discountG1 b := Nat.mul_le_mul_left b hx2
  have e1 : 12 * (a + b) * discountG1 (a + b) =
      12 * (a * discountG1 (a + b)) + 12 * (b * discountG1 (a + b)) := by
    rw [Nat.left_distrib, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [e1, Nat.mul_assoc 12 a, Nat.mul_assoc 12 b]
  omega

/-- Batching two G1 multi-scalar multiplications saves no gas in the empty or tail cases.

That holds exactly when one side is empty or both have at least 128 pairs. -/
theorem bls12G1MsmGas_add_eq_iff (a b : Nat) :
    -- The batched price equals the sum of the separate prices in exactly these cases.
    bls12G1MsmGas (a + b) = bls12G1MsmGas a + bls12G1MsmGas b ↔
      a = 0 ∨ b = 0 ∨ 128 ≤ a ∧ 128 ≤ b := by
  rw [bls12G1MsmGas_eq, bls12G1MsmGas_eq, bls12G1MsmGas_eq]
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases hb : b = 0
  · subst hb
    simp
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hx1 : discountG1 (a + b) ≤ discountG1 a := discountG1_anti ha1 (by omega)
  have hx2 : discountG1 (a + b) ≤ discountG1 b := discountG1_anti hb1 (by omega)
  have hp1 : a * discountG1 (a + b) ≤ a * discountG1 a := Nat.mul_le_mul_left a hx1
  have hp2 : b * discountG1 (a + b) ≤ b * discountG1 b := Nat.mul_le_mul_left b hx2
  have e1 : 12 * (a + b) * discountG1 (a + b) =
      12 * (a * discountG1 (a + b)) + 12 * (b * discountG1 (a + b)) := by
    rw [Nat.left_distrib, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [e1, Nat.mul_assoc 12 a, Nat.mul_assoc 12 b]
  constructor
  · intro heq
    by_cases htail : 128 ≤ a ∧ 128 ≤ b
    · exact Or.inr (Or.inr htail)
    · exfalso
      rcases discountG1_add_lt ha1 hb1 htail with hd | hd
      · have hs : a * discountG1 (a + b) < a * discountG1 a :=
          (Nat.mul_lt_mul_left (by omega)).mpr hd
        omega
      · have hs : b * discountG1 (a + b) < b * discountG1 b :=
          (Nat.mul_lt_mul_left (by omega)).mpr hd
        omega
  · intro hcase
    rcases hcase with rfl | rfl | ⟨ha128, hb128⟩
    · simp
    · simp
    · rw [discountG1_of_le (by omega), discountG1_of_le ha128, discountG1_of_le hb128]

/-! ## MAP_FP_TO_G1 -/

/-- MAP_FP_TO_G1 rejects any length other than 64 bytes, whatever the gas. -/
theorem bls12MapFpToG1_invalidInputLength {data : ByteArray} (hsize : data.size ≠ 64) (gas : Nat) :
    bls12MapFpToG1 data gas = .error (.invalidInputLength data.size) := by
  unfold bls12MapFpToG1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsize)]
  rfl

/-- MAP_FP_TO_G1 runs out of gas below its price. -/
theorem bls12MapFpToG1_outOfGas {data : ByteArray} (hsize : data.size = 64) {gas : Nat} (hgas : gas < GAS_G1MAP) :
    bls12MapFpToG1 data gas = .error (.outOfGas GAS_G1MAP gas) := by
  unfold bls12MapFpToG1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true hgas)]
  rfl

/-- MAP_FP_TO_G1 succeeds exactly on 64 bytes, with at least its price in gas.

The padding must be zero, and the field element must be below the modulus.

The map of that element to the curve must succeed.

The output is the padded encoding of the mapped point. -/
theorem bls12MapFpToG1_eq_ok_iff (data : ByteArray) (gas : Nat) (out : ByteArray) :
    bls12MapFpToG1 data gas = .ok out ↔
      data.size = 64 ∧ GAS_G1MAP ≤ gas ∧
        ∃ raw u P, unpadFp data.data.toList = .ok raw ∧ bytesToFieldElement raw = .ok u ∧
          Cryptography.Bls.MapToCurve.mapToG1 u = .ok P ∧
          out = ⟨(padG1 (g1ToBytes P)).toArray⟩ := by
  by_cases hsize : data.size ≠ 64
  · rw [bls12MapFpToG1_invalidInputLength hsize gas]
    exact iff_of_false (by simp) fun h => hsize h.1
  · have hsize' : data.size = 64 := Decidable.not_not.mp hsize
    by_cases hgas : gas < GAS_G1MAP
    · rw [bls12MapFpToG1_outOfGas hsize' hgas]
      exact iff_of_false (by simp) fun h => absurd h.2.1 (Nat.not_le.mpr hgas)
    · simp only [bls12MapFpToG1, hgas, ↓reduceIte, hsize', Nat.not_lt.mp hgas, true_and]
      constructor
      · intro h
        obtain ⟨raw, hr, h⟩ := bind_ok_iff.mp h
        obtain ⟨u, hu, h⟩ := bind_ok_iff.mp h
        obtain ⟨P, hp, h⟩ := bind_ok_iff.mp h
        exact ⟨raw, u, P, hr, hu, mapError_ok_iff.mp hp, (Except.ok.inj h).symm⟩
      · rintro ⟨raw, u, P, hr, hu, hp, rfl⟩
        exact bind_ok_iff.mpr ⟨raw, hr, bind_ok_iff.mpr ⟨u, hu,
          bind_ok_iff.mpr ⟨P, mapError_ok_iff.mpr hp, rfl⟩⟩⟩

/-- Every output of MAP_FP_TO_G1 has 128 bytes. -/
theorem bls12MapFpToG1_size {data : ByteArray} {gas : Nat} {out : ByteArray} (h : bls12MapFpToG1 data gas = .ok out) :
    out.size = 128 := by
  obtain ⟨-, -, _, _, _, -, -, -, rfl⟩ := (bls12MapFpToG1_eq_ok_iff data gas out).mp h
  simp [ByteArray.size, length_padG1_g1ToBytes]

end EthLib.Execution.Evm.Precompiles.Bls12381
