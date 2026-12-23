module

public import EthLib.Execution.Evm.Precompiles.Bls12381.G2
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Gas
public import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Encoding

/-!
# Proofs: `Evm.Precompiles.Bls12381.G2`

This file proves when G2ADD, G2MSM and MAP_FP2_TO_G2 fail and when they succeed.

Each output of the three has 256 bytes.

Each one rejects a wrong input length before it charges gas.

The discount of G2MSM never raises the price above that of `k` separate products.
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

/-- Table bounds and monotonicity facts over the first 128 entries of the G2 discount table. -/
private theorem discountG2_table_facts : ∀ k : Fin 129,
    (1 ≤ k.val → k.val < 128 → discountG2 (k.val + 1) ≤ discountG2 k.val) ∧
    (1 ≤ k.val → k.val ≤ 125 → discountG2 (k.val + 2) < discountG2 k.val) := by decide

/-- From 127 pairs onward, the G2 discount stays at 524 thousandths. -/
private theorem discountG2_of_le {k : Nat} (hk : 127 ≤ k) : discountG2 k = 524 := by
  by_cases h : k = 127 ∨ k = 128
  · rcases h with rfl | rfl <;> rfl
  · exact discountG2_of_lt (by omega)

/-- The G2 discount does not rise with the pair count from 1 pair onward. -/
private theorem discountG2_anti {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    discountG2 b ≤ discountG2 a := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hb : a + d < 128
    · have hstep : discountG2 (a + (d + 1)) ≤ discountG2 (a + d) := by
        have he : a + (d + 1) = (a + d) + 1 := by omega
        rw [he]
        exact (discountG2_table_facts ⟨a + d, by omega⟩).1
          (Nat.le_trans ha (Nat.le_add_right a d)) hb
      exact Nat.le_trans hstep ih
    · have h : discountG2 (a + (d + 1)) = discountG2 (a + d) := by
        rw [discountG2_of_le (by omega), discountG2_of_le (by omega)]
      rw [h]
      exact ih

/-- Below the flat tail on the left and away from `(1, 1)`, combining lowers a discount. -/
private theorem discountG2_add_lt_left {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha127 : a < 127)
    (h11 : ¬(a = 1 ∧ b = 1)) :
    discountG2 (a + b) < discountG2 a ∨ discountG2 (a + b) < discountG2 b := by
  by_cases hb1 : b = 1
  · subst hb1
    right
    have h1 : discountG2 (a + 1) ≤ discountG2 3 :=
      discountG2_anti (a := 3) (b := a + 1) (by omega) (by omega)
    have h2 : discountG2 3 = 923 := rfl
    have h3 : discountG2 1 = 1000 := rfl
    omega
  · left
    by_cases ha125 : a ≤ 125
    · have h1 : discountG2 (a + b) ≤ discountG2 (a + 2) :=
        discountG2_anti (by omega) (by omega)
      have h2 : discountG2 (a + 2) < discountG2 a :=
        (discountG2_table_facts ⟨a, by omega⟩).2 ha ha125
      omega
    · have ha126 : a = 126 := by omega
      subst ha126
      have h1 : discountG2 (126 + b) = 524 := discountG2_of_le (by omega)
      have h2 : discountG2 126 = 525 := rfl
      omega

/-- Outside the flat tail and `(1, 1)`, combining two positive G2 counts lowers a discount. -/
private theorem discountG2_add_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ¬(127 ≤ a ∧ 127 ≤ b)) (h11 : ¬(a = 1 ∧ b = 1)) :
    discountG2 (a + b) < discountG2 a ∨ discountG2 (a + b) < discountG2 b := by
  by_cases ha127 : a < 127
  · exact discountG2_add_lt_left ha hb ha127 h11
  · have h' := discountG2_add_lt_left hb ha (by omega) (fun hh => h11 ⟨hh.2, hh.1⟩)
    rw [Nat.add_comm b a] at h'
    exact h'.symm

/-- Exact closed form of the G2 MSM gas price with division by 2. -/
private theorem bls12G2MsmGas_eq (k : Nat) : bls12G2MsmGas k = 45 * k * discountG2 k / 2 := by
  have h : bls12G2MsmGas k = k * 22500 * discountG2 k / 1000 := rfl
  rw [h]
  have e1 : k * 22500 * discountG2 k = 22500 * (k * discountG2 k) := by
    rw [Nat.mul_comm k 22500, Nat.mul_assoc]
  have e2 : 45 * k * discountG2 k = 45 * (k * discountG2 k) :=
    Nat.mul_assoc 45 k (discountG2 k)
  rw [e1, e2]
  omega

/-- Outside the equality cases, batching two G2 multi-scalar multiplications saves gas strictly. -/
private theorem bls12G2MsmGas_add_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (htail : ¬(127 ≤ a ∧ 127 ≤ b)) (h11 : ¬(a = 1 ∧ b = 1)) :
    bls12G2MsmGas (a + b) < bls12G2MsmGas a + bls12G2MsmGas b := by
  rw [bls12G2MsmGas_eq, bls12G2MsmGas_eq, bls12G2MsmGas_eq]
  have hx1 : discountG2 (a + b) ≤ discountG2 a := discountG2_anti ha (by omega)
  have hx2 : discountG2 (a + b) ≤ discountG2 b := discountG2_anti hb (by omega)
  have hp1 : a * discountG2 (a + b) ≤ a * discountG2 a := Nat.mul_le_mul_left a hx1
  have hp2 : b * discountG2 (a + b) ≤ b * discountG2 b := Nat.mul_le_mul_left b hx2
  have e1 : 45 * (a + b) * discountG2 (a + b) =
      45 * (a * discountG2 (a + b)) + 45 * (b * discountG2 (a + b)) := by
    rw [Nat.left_distrib, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  rw [e1, Nat.mul_assoc 45 a, Nat.mul_assoc 45 b]
  rcases discountG2_add_lt ha hb htail h11 with hd | hd
  · have hs : a * discountG2 (a + b) < a * discountG2 a :=
      (Nat.mul_lt_mul_left (by omega)).mpr hd
    omega
  · have hs : b * discountG2 (a + b) < b * discountG2 b :=
      (Nat.mul_lt_mul_left (by omega)).mpr hd
    omega

/-- Batching two G2 multi-scalar multiplications never costs more gas than running them apart. -/
theorem bls12G2MsmGas_add_le (a b : Nat) :
    -- The batched price is at most the sum of the two separate prices.
    bls12G2MsmGas (a + b) ≤ bls12G2MsmGas a + bls12G2MsmGas b := by
  by_cases ha : a = 0
  · subst ha
    simp [bls12G2MsmGas_eq]
  by_cases hb : b = 0
  · subst hb
    simp [bls12G2MsmGas_eq]
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    decide
  by_cases htail : 127 ≤ a ∧ 127 ≤ b
  · obtain ⟨ha127, hb127⟩ := htail
    rw [bls12G2MsmGas_eq, bls12G2MsmGas_eq, bls12G2MsmGas_eq,
      discountG2_of_le (by omega), discountG2_of_le ha127, discountG2_of_le hb127]
    have e : ∀ k : Nat, 45 * k * 524 / 2 = 11790 * k := by
      intro k
      have ek : 45 * k * 524 = 23580 * k := by
        rw [Nat.mul_assoc, Nat.mul_comm k 524, ← Nat.mul_assoc]
      rw [ek]
      omega
    rw [e, e, e]
    omega
  · exact Nat.le_of_lt (bls12G2MsmGas_add_lt (by omega) (by omega) htail h11)

/-- Batching two G2 multi-scalar multiplications saves no gas in three exact cases.

That holds when one side is empty, both have 1 pair, or both have at least 127 pairs. -/
theorem bls12G2MsmGas_add_eq_iff (a b : Nat) :
    -- The batched price equals the sum of the separate prices in exactly these cases.
    bls12G2MsmGas (a + b) = bls12G2MsmGas a + bls12G2MsmGas b ↔
      a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) ∨ 127 ≤ a ∧ 127 ≤ b := by
  by_cases ha : a = 0
  · subst ha
    simp [bls12G2MsmGas_eq]
  by_cases hb : b = 0
  · subst hb
    simp [bls12G2MsmGas_eq]
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    constructor
    · intro _
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro _
      decide
  by_cases htail : 127 ≤ a ∧ 127 ≤ b
  · obtain ⟨ha127, hb127⟩ := htail
    rw [bls12G2MsmGas_eq, bls12G2MsmGas_eq, bls12G2MsmGas_eq,
      discountG2_of_le (by omega), discountG2_of_le ha127, discountG2_of_le hb127]
    have e : ∀ k : Nat, 45 * k * 524 / 2 = 11790 * k := by
      intro k
      have ek : 45 * k * 524 = 23580 * k := by
        rw [Nat.mul_assoc, Nat.mul_comm k 524, ← Nat.mul_assoc]
      rw [ek]
      omega
    rw [e, e, e]
    constructor
    · intro _
      exact Or.inr (Or.inr (Or.inr ⟨ha127, hb127⟩))
    · intro _
      omega
  · have hlt := bls12G2MsmGas_add_lt (by omega) (by omega) htail h11
    constructor
    · intro heq
      omega
    · intro hcase
      rcases hcase with h | h | h | h
      · exact absurd h ha
      · exact absurd h hb
      · exact absurd h h11
      · exact absurd h htail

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
