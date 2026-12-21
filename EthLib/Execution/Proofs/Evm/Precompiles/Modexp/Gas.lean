module

public import EthLib.Execution.Evm.Precompiles.Modexp.Gas

/-!
# Proofs: `Gas`

What the gas formula guarantees.

- At every fork, the iteration count follows the case split of EIP-198 for the exponent.
- From Fusaka, the price is never below the minimum, 500.
- From Fusaka, for lengths in bounds, the price is at most 528449536.
- At every fork, the price does not fall when an operand grows longer.
- Before Berlin, the complexity rises strictly with the longer operand.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Modexp

open EthLib.Base (Fork)

/-- The iteration count is at least 1, at every fork. -/
theorem one_le_iterations (fork : Fork) (expLen expHead : Nat) :
    1 ≤ iterations fork expLen expHead := by
  exact Nat.le_max_right _ _

/-- A short exponent, of at most 32 bytes, equal to zero is charged one iteration.

EIP-198: "If `length_of_EXPONENT <= 32`, and all bits in `EXPONENT` are 0, return 0".

The count is then raised to 1. -/
theorem iterations_short_zero (fork : Fork) {expLen : Nat} (h : expLen ≤ EXPONENT_HEAD_BYTES) :
    iterations fork expLen 0 = 1 := by
  simp [iterations, h]

/-- A short exponent is charged the index of its highest set bit, at least 1.

EIP-198: "return the index of the highest bit in `EXPONENT`". -/
theorem iterations_short (fork : Fork) {expLen : Nat} (expHead : Nat)
    (h : expLen ≤ EXPONENT_HEAD_BYTES) :
    iterations fork expLen expHead = max (Nat.log2 expHead) 1 := by
  simp [iterations, h]

/-- From Fusaka, a long exponent costs 16 per byte beyond 32, plus the top bit of its head.

EIP-7883 scales the 8 of EIP-198 to 16. -/
theorem iterations_long {fork : Fork} (hfork : fork ≥ .fusaka) {expLen : Nat} (expHead : Nat)
    (h : EXPONENT_HEAD_BYTES < expLen) :
    iterations fork expLen expHead
      = ITERATIONS_PER_EXTRA_EXPONENT_BYTE * (expLen - EXPONENT_HEAD_BYTES) + Nat.log2 expHead := by
  have h1 : ¬ expLen ≤ EXPONENT_HEAD_BYTES := Nat.not_le.mpr h
  have h2 : 1 ≤ ITERATIONS_PER_EXTRA_EXPONENT_BYTE * (expLen - EXPONENT_HEAD_BYTES) := by
    have : 0 < expLen - EXPONENT_HEAD_BYTES := Nat.sub_pos_of_lt h
    unfold ITERATIONS_PER_EXTRA_EXPONENT_BYTE
    omega
  simp only [iterations, ite_eq_right h1, hfork, ite_true]
  exact Nat.max_eq_left (by omega)

/-- From Fusaka, a long exponent with a zero head is charged exactly 16 per byte beyond 32.

EIP-198 says to return exactly `8 * (length_of_EXPONENT - 32)` here.

EIP-7883 scales that 8 to 16.

Read literally, the EIP-7883 pseudocode would charge one iteration less. -/
theorem iterations_long_zero_head {fork : Fork} (hfork : fork ≥ .fusaka) {expLen : Nat}
    (h : EXPONENT_HEAD_BYTES < expLen) :
    iterations fork expLen 0
      = ITERATIONS_PER_EXTRA_EXPONENT_BYTE * (expLen - EXPONENT_HEAD_BYTES) := by
  rw [iterations_long hfork 0 h]
  -- The zero head adds `log2 0 = 0`.
  --
  -- The literal EIP-7883 pseudocode adds the bit length of 0 minus 1, which is `-1`.
  simp

/-- From Fusaka, the price is never below the minimum, 500. -/
theorem min_gas_le_gasCost {fork : Fork} (hfork : fork ≥ .fusaka)
    (baseLen modLen expLen expHead : Nat) :
    MIN_GAS ≤ gasCost fork baseLen modLen expLen expHead := by
  simp only [gasCost, hfork, ite_true]
  exact Nat.le_max_left _ _

/-- Before Berlin, one extra byte of the longer operand strictly raises the complexity. -/
private theorem complexity_lt_complexity_succ_of_lt_berlin {fork : Fork} (before : fork < .berlin)
    (x : Nat) : complexity fork x 0 < complexity fork (x + 1) 0 := by
  have notBerlin : ¬fork ≥ .berlin := Nat.not_le.mpr before
  have notFusaka : ¬fork ≥ .fusaka := fun h => notBerlin (Nat.le_trans (by decide) h)
  simp only [complexity, notFusaka, notBerlin, ↓reduceIte,
    Nat.max_eq_left (Nat.zero_le x), Nat.max_eq_left (Nat.zero_le (x + 1))]
  by_cases low : x < 64
  · rw [ite_eq_left (by omega : x ≤ 64), ite_eq_left (by omega : x + 1 ≤ 64)]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr (by omega)
  · by_cases joinLow : x = 64
    · subst joinLow; decide
    · by_cases mid : x < 1024
      · rw [ite_eq_right (by omega : ¬x ≤ 64), ite_eq_left (by omega : x ≤ 1024),
          ite_eq_right (by omega : ¬x + 1 ≤ 64), ite_eq_left (by omega : x + 1 ≤ 1024)]
        have sq : x ^ 2 / 4 ≤ (x + 1) ^ 2 / 4 :=
          Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ x) 2)
        omega
      · by_cases joinHigh : x = 1024
        · subst joinHigh; decide
        · rw [ite_eq_right (by omega : ¬x ≤ 64), ite_eq_right (by omega : ¬x ≤ 1024),
            ite_eq_right (by omega : ¬x + 1 ≤ 64), ite_eq_right (by omega : ¬x + 1 ≤ 1024)]
          have sq : x ^ 2 / 16 ≤ (x + 1) ^ 2 / 16 :=
            Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ x) 2)
          omega

/-- Before Berlin, a strictly longer maximum operand has strictly higher complexity.

EIP-198 rises at every byte, including the joins at 64 and 1024 bytes. -/
theorem complexity_lt_complexity_of_lt_berlin {fork : Fork}
    -- The fork is before Berlin.
    (before : fork < .berlin)
    -- The second pair has a strictly longer maximum operand.
    {b m b' m' : Nat} (longer : max b m < max b' m') :
    -- Its complexity is strictly higher.
    complexity fork b m < complexity fork b' m' := by
  have eqMax : ∀ u v, complexity fork u v = complexity fork (max u v) 0 := fun u v => by
    simp only [complexity, Nat.max_eq_left (Nat.zero_le (max u v))]
  rw [eqMax b m, eqMax b' m']
  obtain ⟨d, hd⟩ : ∃ d, max b' m' = max b m + d + 1 := ⟨max b' m' - max b m - 1, by omega⟩
  rw [hd]
  clear hd longer
  induction d with
  | zero => exact complexity_lt_complexity_succ_of_lt_berlin before (max b m)
  | succ d ih =>
    have step := complexity_lt_complexity_succ_of_lt_berlin before (max b m + d + 1)
    rw [show max b m + (d + 1) + 1 = (max b m + d + 1) + 1 by omega]
    exact Nat.lt_trans ih step

/-- At every fork, a longer base does not lower the complexity. -/
theorem complexity_mono_base (fork : Fork) {b b' : Nat} (m : Nat) (h : b ≤ b') :
    complexity fork b m ≤ complexity fork b' m := by
  by_cases hfusaka : fork ≥ .fusaka
  · unfold complexity WORD_BYTES SMALL_LENGTH_BYTES MIN_COMPLEXITY
    simp only [hfusaka, ite_true]
    by_cases h1 : max b m > 32 <;> by_cases h2 : max b' m > 32
    · rw [ite_eq_left h1, ite_eq_left h2]
      -- Both operands are long: the word counts compare, and so do their squares.
      have : (max b m + 8 - 1) / 8 ≤ (max b' m + 8 - 1) / 8 := by omega
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left this 2)
    · -- A longer base cannot be short when the shorter one is long.
      omega
    · rw [ite_eq_right h1, ite_eq_left h2]
      -- The short side is 16.
      --
      -- A long operand has at least 5 words, so its complexity is at least 50.
      have : 5 ≤ (max b' m + 8 - 1) / 8 := by omega
      have : 5 ^ 2 ≤ ((max b' m + 8 - 1) / 8) ^ 2 := Nat.pow_le_pow_left this 2
      omega
    · rw [ite_eq_right h1, ite_eq_right h2]
      -- Both operands are short: both cost 16.
      exact Nat.le_refl _
  · by_cases hberlin : fork ≥ .berlin
    · unfold complexity WORD_BYTES
      simp only [hfusaka, hberlin, ↓reduceIte]
      exact Nat.pow_le_pow_left (by omega) 2
    · have before : fork < .berlin := Nat.lt_of_not_ge hberlin
      by_cases eq : max b m = max b' m
      · simp only [complexity, eq, Nat.le_refl]
      · exact Nat.le_of_lt (complexity_lt_complexity_of_lt_berlin before (by omega))

/-- At every fork, a longer modulus does not lower the complexity. -/
theorem complexity_mono_modulus (fork : Fork) (b : Nat) {m m' : Nat} (h : m ≤ m') :
    complexity fork b m ≤ complexity fork b m' := by
  -- The complexity is symmetric, so swap the two lengths and reuse the base case.
  have e : ∀ x y, complexity fork x y = complexity fork y x := by
    intro x y
    simp [complexity, Nat.max_comm]
  rw [e b m, e b m']
  exact complexity_mono_base fork b h

/-- A longer exponent does not lower the iteration count, for the same head, at every fork. -/
theorem iterations_mono (fork : Fork) {l l' : Nat} (expHead : Nat) (h : l ≤ l') :
    iterations fork l expHead ≤ iterations fork l' expHead := by
  unfold iterations ITERATIONS_PER_EXTRA_EXPONENT_BYTE EXPONENT_HEAD_BYTES
  by_cases hf : fork ≥ .fusaka <;> simp only [hf, ↓reduceIte] <;> split <;> split <;> omega

/-- The price formula is monotone in its complexity and iteration count at every fork. -/
private theorem gasCost_mono_parts (fork : Fork) {b m e h b' m' e' h' : Nat}
    (hc : complexity fork b m ≤ complexity fork b' m')
    (hi : iterations fork e h ≤ iterations fork e' h') :
    gasCost fork b m e h ≤ gasCost fork b' m' e' h' := by
  have prod : complexity fork b m * iterations fork e h ≤
      complexity fork b' m' * iterations fork e' h' := Nat.mul_le_mul hc hi
  unfold gasCost
  by_cases hf : fork ≥ .fusaka <;> by_cases hb : fork ≥ .berlin <;>
    simp only [hf, hb, ↓reduceIte] <;> omega

/-- At every fork, the price does not fall when the base grows longer. -/
theorem gasCost_mono_base (fork : Fork) {b b' : Nat} (m e h : Nat) (hb : b ≤ b') :
    gasCost fork b m e h ≤ gasCost fork b' m e h :=
  gasCost_mono_parts fork (complexity_mono_base fork m hb) (Nat.le_refl _)

/-- At every fork, the price does not fall when the modulus grows longer. -/
theorem gasCost_mono_modulus (fork : Fork) (b : Nat) {m m' : Nat} (e h : Nat) (hm : m ≤ m') :
    gasCost fork b m e h ≤ gasCost fork b m' e h :=
  gasCost_mono_parts fork (complexity_mono_modulus fork b hm) (Nat.le_refl _)

/-- At every fork, the price does not fall when the exponent grows longer, for the same head. -/
theorem gasCost_mono_exponent (fork : Fork) (b m : Nat) {l l' : Nat} (h : Nat) (hl : l ≤ l') :
    gasCost fork b m l h ≤ gasCost fork b m l' h :=
  gasCost_mono_parts fork (Nat.le_refl _) (iterations_mono fork h hl)

/-- From Fusaka, for lengths in bounds, the price is at most 528449536.

```text
    complexity  <= 2 * (1024 / 8)^2              = 32768
    iterations  <= 16 * (1024 - 32) + 255        = 16127
    price       <= 32768 * 16127                 = 528449536
```

The head holds 32 bytes, so its highest set bit has index at most 255. -/
theorem gasCost_le {fork : Fork} (hfork : fork ≥ .fusaka) {b m e h : Nat}
    (hb : b ≤ MAX_LENGTH_BYTES) (hm : m ≤ MAX_LENGTH_BYTES) (he : e ≤ MAX_LENGTH_BYTES)
    (hh : h < 2 ^ 256) : gasCost fork b m e h ≤ 528449536 := by
  unfold MAX_LENGTH_BYTES at hb hm he
  -- The complexity is largest at the longest lengths.
  have hc : complexity fork b m ≤ 32768 :=
    calc complexity fork b m ≤ complexity fork 1024 m := complexity_mono_base fork m hb
      _ ≤ complexity fork 1024 1024 := complexity_mono_modulus fork 1024 hm
      _ = 32768 := by simp [complexity, hfork, WORD_BYTES, SMALL_LENGTH_BYTES]
  -- The head has at most 256 bits, so the index of its highest bit is at most 255.
  have hlog : Nat.log2 h ≤ 255 := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · simp [h0]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.pos_iff_ne_zero.mp hpos)).mpr hh)
  -- The iteration count is largest at the longest exponent.
  have hi : iterations fork e h ≤ 16127 :=
    calc iterations fork e h ≤ iterations fork 1024 h := iterations_mono fork h he
      _ = ITERATIONS_PER_EXTRA_EXPONENT_BYTE * (1024 - EXPONENT_HEAD_BYTES) + Nat.log2 h :=
          iterations_long hfork h (by decide)
      _ ≤ 16127 := by unfold ITERATIONS_PER_EXTRA_EXPONENT_BYTE EXPONENT_HEAD_BYTES; omega
  simp only [gasCost, hfork, ite_true, MIN_GAS]
  exact Nat.max_le.mpr ⟨by decide, Nat.mul_le_mul hc hi⟩

/-- Before Berlin, the price is the one of EIP-198: complexity times iterations, over 20. -/
theorem gasCost_of_lt_berlin {fork : Fork} (h : fork < .berlin) (b m e head : Nat) :
    gasCost fork b m e head = complexity fork b m * iterations fork e head / 20 := by
  have hb : ¬fork ≥ .berlin := Nat.not_le.mpr h
  have hf : ¬fork ≥ .fusaka := fun hf => hb (Nat.le_trans (by decide) hf)
  simp [gasCost, hb, hf]

/-- From Berlin to Prague, the price is the one of EIP-2565.

It is the square of the words of the longer operand, times the iterations, over 3, at least 200. -/
theorem gasCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (before : fork < .fusaka)
    (b m e head : Nat) :
    gasCost fork b m e head =
      max 200 (((max b m + 7) / 8) ^ 2 * iterations fork e head / 3) := by
  have hf : ¬fork ≥ .fusaka := Nat.not_le.mpr before
  simp [gasCost, complexity, h, hf, WORD_BYTES]

/-- From Fusaka, the price is the one of EIP-7883.

The complexity is 16 up to 32 bytes, and twice the square of the words of the longer operand above.

It is multiplied by the iterations, with no division, and the price is at least 500. -/
theorem gasCost_of_fusaka_le {fork : Fork} (h : fork ≥ .fusaka) (b m e head : Nat) :
    gasCost fork b m e head =
      max 500 ((if max b m > 32 then 2 * ((max b m + 7) / 8) ^ 2 else 16) *
        iterations fork e head) := by
  simp [gasCost, complexity, h, WORD_BYTES, SMALL_LENGTH_BYTES, MIN_COMPLEXITY, MIN_GAS]

/-- At every fork, the price is at least `x^2 / 320`, for the longer operand length `x`.

- EIP-198 divides a complexity of at least `x^2 / 16` by 20.
- EIP-2565 divides a complexity of at least `x^2 / 64` by 3.
- EIP-7883 charges a complexity of at least `x^2 / 32` above 32 bytes, and at least 500. -/
theorem sq_div_le_gasCost (fork : Fork) (b m e head : Nat) :
    max b m ^ 2 / 320 ≤ gasCost fork b m e head := by
  have hi := one_le_iterations fork e head
  -- The words of the longer length, rounded up, cover it: `x ≤ 8 w`, so `x^2 ≤ 64 w^2`.
  have hw : max b m ^ 2 ≤ 64 * ((max b m + WORD_BYTES - 1) / WORD_BYTES) ^ 2 := by
    have h8 : max b m ≤ 8 * ((max b m + WORD_BYTES - 1) / WORD_BYTES) := by
      unfold WORD_BYTES; omega
    calc max b m ^ 2 ≤ (8 * ((max b m + WORD_BYTES - 1) / WORD_BYTES)) ^ 2 :=
          Nat.pow_le_pow_left h8 2
      _ = 64 * ((max b m + WORD_BYTES - 1) / WORD_BYTES) ^ 2 := by rw [Nat.mul_pow]
  generalize hx : max b m = x at hw
  generalize hW : ((x + WORD_BYTES - 1) / WORD_BYTES) ^ 2 = W at hw
  have hWi : W ≤ W * iterations fork e head := Nat.le_mul_of_pos_right W hi
  by_cases hf : fork ≥ .fusaka
  · -- EIP-7883: `2 w^2` above 32 bytes, else 16, times the iterations, and at least 500.
    simp only [gasCost, complexity, hf, ite_true, hx, hW, MIN_GAS]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    split
    · rw [Nat.mul_assoc]
      have : W ≤ 2 * (W * iterations fork e head) := by omega
      omega
    · next hs =>
      unfold SMALL_LENGTH_BYTES at hs
      have : x ^ 2 ≤ 32 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have := Nat.le_mul_of_pos_right MIN_COMPLEXITY hi
      unfold MIN_COMPLEXITY at *
      omega
  · by_cases hb : fork ≥ .berlin
    · -- EIP-2565: `w^2` times the iterations, over 3, and at least 200.
      simp only [gasCost, complexity, hf, hb, ite_true, ite_false, hx, hW]
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      omega
    · -- EIP-198: a complexity of at least `x^2 / 16`, times the iterations, over 20.
      simp only [gasCost, complexity, hf, hb, ite_false, hx]
      generalize hX : x ^ 2 = X at hw
      have hc : X / 16 ≤ (if x ≤ 64 then X else if x ≤ 1024 then X / 4 + 96 * x - 3072
          else X / 16 + 480 * x - 199680) := by
        split
        · omega
        · split <;> omega
      generalize (if x ≤ 64 then X else if x ≤ 1024 then X / 4 + 96 * x - 3072
          else X / 16 + 480 * x - 199680) = C at hc
      have := Nat.le_mul_of_pos_right C hi
      omega

/-- At every fork, a base or a modulus of at least `2^37` bytes costs at least `2^64`.

So no gas below `2^64` pays for such a length.

A length of `2^33` bytes is not enough: at Berlin, with one iteration, it costs `2^60 / 3`. -/
theorem two_pow_64_le_gasCost (fork : Fork) {b m : Nat} (e head : Nat) (h : 2 ^ 37 ≤ max b m) :
    2 ^ 64 ≤ gasCost fork b m e head := by
  refine Nat.le_trans ?_ (sq_div_le_gasCost fork b m e head)
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc 2 ^ 64 * 320 ≤ (2 ^ 37) ^ 2 := by decide
    _ ≤ max b m ^ 2 := Nat.pow_le_pow_left h 2

/-- Before Berlin, an empty base and modulus cost nothing, whatever the exponent.

EIP-198: the complexity of the length 0 is 0. -/
theorem gasCost_empty_of_lt_berlin {fork : Fork} (h : fork < .berlin) (e head : Nat) :
    gasCost fork 0 0 e head = 0 := by
  have hb : ¬fork ≥ .berlin := Nat.not_le.mpr h
  have hf : ¬fork ≥ .fusaka := fun hf => hb (Nat.le_trans (by decide) hf)
  simp [gasCost, complexity, hb, hf]

/-- From Berlin to Prague, an empty base and modulus cost 200, whatever the exponent.

EIP-2565: no word gives the complexity 0, raised to the least price. -/
theorem gasCost_empty_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (before : fork < .fusaka)
    (e head : Nat) : gasCost fork 0 0 e head = 200 := by
  rw [gasCost_of_berlin_le h before]
  simp

/-- From Fusaka, an empty base and modulus cost 16 per iteration, and at least 500.

EIP-7883: a length of at most 32 bytes has the complexity 16. -/
theorem gasCost_empty_of_fusaka_le {fork : Fork} (h : fork ≥ .fusaka) (e head : Nat) :
    gasCost fork 0 0 e head = max MIN_GAS (MIN_COMPLEXITY * iterations fork e head) := by
  simp [gasCost, complexity, h, SMALL_LENGTH_BYTES]

end EthLib.Execution.Evm.Precompiles.Modexp
