module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge
public import EthLib.Cryptography.Proofs.Sponge.TightIndifferentiability

/-!
# Proofs: Keccak-256 behaves as a random oracle, with the bound of Bertoni et al.

At the sizes of Keccak-256, the product sponge bound is below equation (6).

That equation is the closed form of [Bertoni et al.][sponge], §4.3.

So Keccak-256 over a uniform permutation behaves as a random oracle with that closed form.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge

/-! ## The numbers -/

/-- The birthday coefficient, with `Y = 2^1024`, `A = 2^576`, `B = 2^220` and `T = 2^100`. -/
private theorem coef_le {K Y A B T : ℝ} (hY : 0 < Y) (hA : 4 ≤ A) (hB : 4 ≤ B) (hT : 0 < T)
    (hK : K ≤ T) : (1 / (Y * A) + K / (T * (Y * B))) + 1 / (Y * A) ≤ 1 / Y := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have e1 : 1 / (Y * A) ≤ 1 / Y * (1 / 4) := by
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hA hY.le)
  have e2 : K / (T * (Y * B)) ≤ 1 / Y * (1 / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / Y * (1 / 4) * (T * (Y * B)) = T * B / 4 := by field_simp
    rw [this]
    nlinarith
  have hY1 : 0 < 1 / Y := by positivity
  linarith

/-- The birthday coefficient fits: `1 / 2^1600 + 1 / 2^e + 1 / (2^512 2^1088) <= 1 / 2^1024`.

It assumes `e ≥ 1026`. -/
private theorem coef_le_of_le {e : ℕ} (he : 1026 ≤ e) :
    (1 / 2 ^ 1600 + (1 : ℝ) / 2 ^ e) + 1 / ((2 : ℝ) ^ 512 * 2 ^ 1088) ≤
      1 / ((2 : ℝ) ^ 512) ^ 2 := by
  -- The powers are split so that no tactic evaluates a power of 2 above `2^1024`.
  have p1 : (2 : ℝ) ^ 1600 = 2 ^ 1024 * 2 ^ 576 := by
    rw [show (1600 : ℕ) = 1024 + 576 from rfl, pow_add]
  have p2 : (2 : ℝ) ^ e = 1 * (2 ^ 1024 * 2 ^ (e - 1024)) := by
    rw [one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have p3 : (2 : ℝ) ^ 512 * 2 ^ 1088 = 2 ^ 1024 * 2 ^ 576 := by
    rw [← pow_add, ← pow_add]
  have p4 : ((2 : ℝ) ^ 512) ^ 2 = 2 ^ 1024 := by
    rw [← pow_mul]
  have hA : (4 : ℝ) ≤ 2 ^ 576 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 576 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hB : (4 : ℝ) ≤ 2 ^ (e - 1024) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e - 1024) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [p1, p2, p3, p4]
  exact coef_le (by positivity) hA hB one_pos le_rfl

/-- The switch, the state term and the potential of `N` draws fit under the closed form.

The switch is `C(N, 2) / 2^1600`, and the state term is `C(N, 2) / 2^e` with `e ≥ 1026`. -/
private theorem num_le_of_le {e : ℕ} (he : 1026 ≤ e) (N : ℕ) :
    ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ e +
      capPot (2 ^ 512) 1 N ≤ spongeBound 1088 512 N := by
  set X : ℝ := 1 / 2 ^ 1600 + (1 : ℝ) / 2 ^ e with hXdef
  have hX0 : 0 ≤ X := by positivity
  have ha1 : (1 : ℝ) ≤ 2 ^ 512 := one_le_pow₀ (by norm_num)
  have hb1 : (1 : ℝ) ≤ 2 ^ 1088 := one_le_pow₀ (by norm_num)
  have hcore :=
    mul_choose_add_one_sub_capProd_le (2 ^ 512) (2 ^ 1088) X ha1 hb1 (coef_le_of_le he) N
  have hc0 : (0 : ℝ) ≤ 1 - capProd (2 ^ 512) 1 N := by
    linarith [capProd_le_one (a := 2 ^ 512) (by positivity) 1 N]
  -- The left side in the reals.
  have hL : ENNReal.ofReal (X * (N.choose 2 : ℕ) + (1 - capProd (2 ^ 512) 1 N)) =
      ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ e +
        capPot (2 ^ 512) 1 N := by
    have hreal : X * (N.choose 2 : ℕ) + (1 - capProd (2 ^ 512) 1 N) =
        ((N.choose 2 : ℕ) : ℝ) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ) / 2 ^ e +
          (1 - capProd (2 ^ 512) 1 N) := by
      rw [hXdef]
      generalize (2 : ℝ) ^ 1600 = A
      generalize (2 : ℝ) ^ e = B
      ring
    rw [hreal, ENNReal.ofReal_add (by positivity) hc0,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rfl
  -- The right side in the reals.
  have hS : spongeBound 1088 512 N = ENNReal.ofReal
      (((1 - 1 / 2 ^ 1088) * (N : ℝ) ^ 2 + (1 + 1 / 2 ^ 1088) * N) / (2 * 2 ^ 512)) := by
    rw [spongeBound_eq_ofReal, inv_pow, ← one_div, pow_succ (2 : ℝ) 512,
      mul_comm ((2 : ℝ) ^ 512) 2]
  rw [← hL, hS]
  exact ENNReal.ofReal_le_ofReal hcore

/-- **The product sponge bound at rate 1088 and capacity 512 is below the closed form.**

It holds for `2^k` rate rests with `k ≥ 514`, at every cost.

Keccak-256 has `k = 832`, and SHAKE256/320 has `k = 768`. -/
theorem spongeTightBound_le_spongeBound {k : ℕ} (hk : 514 ≤ k) (N : ℕ) :
    spongeTightBound (2 ^ 1600) (2 ^ 512) (2 ^ k * 2 ^ 512) N ≤ spongeBound 1088 512 N := by
  have h := num_le_of_le (e := k + 512) (by omega) N
  unfold spongeTightBound
  -- The casts are rewritten by hand, so that no tactic evaluates a large power of 2.
  have e1 : ((2 ^ 1600 : ℕ) : ℝ≥0∞) = 2 ^ 1600 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 512 : ℕ) : ℝ) = 2 ^ 512 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e3 : ((2 ^ k * 2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ (k + 512) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [e1, e2, e3, add_comm (capPot (2 ^ 512) 1 N), ← add_assoc]
  exact h

/-- **The product sponge bound of Keccak-256 is below the closed form of Bertoni et al.**

It holds at every cost. -/
theorem spongeTightBound_keccak256_le (N : ℕ) :
    spongeTightBound (2 ^ 1600) (2 ^ 512) (2 ^ 832 * 2 ^ 512) N ≤ spongeBound 1088 512 N :=
  spongeTightBound_le_spongeBound (by norm_num) N

/-! ## Indifferentiability -/

/-- **Keccak-256 is indifferentiable from a random oracle with the tight sponge bound.** -/
theorem keccak256_indifferentiable_spongeTightBound :
    Indifferentiable (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg))
      keccak256Cost (spongeTightBound (2 ^ 1600) (2 ^ 512) (2 ^ 832 * 2 ^ 512)) := by
  have h := keccak256_indifferentiable_of_spongeHash
    (indifferentiable_spongeHash_tight keccakPadding ((0, 0), 0))
  -- The bound of the instance is at the sizes of the state, the capacity and the rate rest.
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    natCard_spongeState256, natCard_bitVec512, Nat.card_prod, natCard_bitVec 832,
    natCard_bitVec512] at h
  exact h

/-- **Keccak-256 behaves as a random oracle**, over a uniform permutation.

Its bound is the closed form of Bertoni et al., equation (6), with `r = 1088` and `c = 512`. -/
theorem keccak256Indifferentiable : Keccak256Indifferentiable :=
  keccak256_indifferentiable_spongeTightBound.mono spongeTightBound_keccak256_le

/-- **A random-oracle bound on Keccak-256 holds over a uniform permutation.** -/
theorem keccak256_realProb_le_spongeBound
    -- The game `game` may ask the coins, the permutation and the hash, and `N` is a cost.
    {game : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Bool} {N : ℕ}
    -- The game costs at most `N`.
    (hN : WithinCost keccak256Cost game N)
    -- The value `δ` is a bound on a chance.
    {δ : ℝ≥0∞}
    -- With each simulator that asks once per call, its random-oracle image wins at most `δ`.
    (hδ : ∀ (σ : Type) (s₀ : σ) (S : QueryImpl (PermSpec State)
      (StateT σ (OracleComp (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_256))))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    -- In the real world the game wins with chance at most `δ` plus Bertoni et al.'s bound at `N`.
    realProb (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) game ≤
      δ + spongeBound 1088 512 N :=
  keccak256_realProb_le keccak256Indifferentiable hN hδ

end EthLib.Cryptography.Hash.Keccak
