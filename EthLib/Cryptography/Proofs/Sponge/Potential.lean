module

public import EthLib.Cryptography.Proofs.Indifferentiability

/-!
# Proofs: the product potential of the tight sponge bound

The potential bounds the chance that one of `n` uniform capacities hits a used capacity.

With `k = 1` and `a = 2^c`, it is the bound of Lemma 4 of [Bertoni et al., 2008][sponge], §4.2.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open ENNReal

/-! ## The product and the potential -/

/-- The product `prod_{j in [k, k + n)} max 0 (1 - j / a)`. -/
noncomputable def capProd (a : ℝ) (k n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico k (k + n), max 0 (1 - (j : ℝ) / a)

/-- The potential of `n` draws among `a` capacities, when the `i`-th draw avoids `k + i` of them.

It is one minus the product above. -/
noncomputable def capPot (a : ℝ) (k n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - capProd a k n)

/-- The product is not negative. -/
theorem capProd_nonneg (a : ℝ) (k n : ℕ) : 0 ≤ capProd a k n :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

/-- A factor of the product is at most 1. -/
theorem capFactor_le_one {a : ℝ} (ha : 0 < a) (j : ℕ) : max 0 (1 - (j : ℝ) / a) ≤ 1 :=
  max_le zero_le_one (by
    have : 0 ≤ (j : ℝ) / a := div_nonneg (Nat.cast_nonneg j) ha.le
    linarith)

/-- The product is at most 1. -/
theorem capProd_le_one {a : ℝ} (ha : 0 < a) (k n : ℕ) : capProd a k n ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun j _ => capFactor_le_one ha j

/-- The product of no factor is 1. -/
theorem capProd_zero (a : ℝ) (k : ℕ) : capProd a k 0 = 1 := by
  simp only [capProd, Nat.add_zero, Finset.Ico_self, Finset.prod_empty]

/-- The product is its first factor times the product from `k + 1` on. -/
theorem capProd_succ_bot (a : ℝ) (k n : ℕ) :
    capProd a k (n + 1) = max 0 (1 - (k : ℝ) / a) * capProd a (k + 1) n := by
  unfold capProd
  rw [show k + (n + 1) = k + 1 + n by omega,
    Finset.prod_eq_prod_Ico_succ_bot (by omega : k < k + 1 + n)]

/-- The product is the product of its first `n` factors times its last factor. -/
theorem capProd_succ_top (a : ℝ) (k n : ℕ) :
    capProd a k (n + 1) = capProd a k n * max 0 (1 - ((k + n : ℕ) : ℝ) / a) := by
  unfold capProd
  rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega : k ≤ k + n)]

/-- A factor shrinks as its index grows. -/
theorem capFactor_antitone {a : ℝ} (ha : 0 < a) {i j : ℕ} (h : i ≤ j) :
    max 0 (1 - (j : ℝ) / a) ≤ max 0 (1 - (i : ℝ) / a) := by
  refine max_le_max le_rfl ?_
  have : (i : ℝ) / a ≤ (j : ℝ) / a := div_le_div_of_nonneg_right (by exact_mod_cast h) ha.le
  linarith

/-- The product shrinks when the first index grows. -/
theorem capProd_succ_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ k, capProd a (k + 1) n ≤ capProd a k n := by
  induction n with
  | zero => intro k; simp [capProd_zero]
  | succ n ih =>
    intro k
    rw [capProd_succ_bot, capProd_succ_bot]
    exact mul_le_mul (capFactor_antitone ha (Nat.le_succ k)) (ih (k + 1))
      (capProd_nonneg _ _ _) (le_max_left _ _)

/-- The potential is at most 1. -/
theorem capPot_le_one (a : ℝ) (k n : ℕ) : capPot a k n ≤ 1 := by
  unfold capPot
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [capProd_nonneg a k n])

/-- One more draw does not lower the potential. -/
theorem capPot_mono_succ {a : ℝ} (ha : 0 < a) (k n : ℕ) : capPot a k n ≤ capPot a k (n + 1) := by
  unfold capPot
  refine ENNReal.ofReal_le_ofReal ?_
  rw [capProd_succ_top]
  have h0 := capProd_nonneg a k n
  have h1 := capFactor_le_one ha (k + n)
  nlinarith [le_max_left (0 : ℝ) (1 - ((k + n : ℕ) : ℝ) / a)]

/-- More draws do not lower the potential. -/
theorem capPot_mono_right {a : ℝ} (ha : 0 < a) (k : ℕ) {n n' : ℕ} (h : n ≤ n') :
    capPot a k n ≤ capPot a k n' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (capPot_mono_succ ha k _)

/-- More capacities to avoid do not lower the potential. -/
theorem capPot_mono_left {a : ℝ} (ha : 0 < a) {k k' : ℕ} (h : k ≤ k') (n : ℕ) :
    capPot a k n ≤ capPot a k' n := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [capProd_succ_le ha n m]

/-- **The step of the potential.**

A draw that hits with chance `p <= k / a`, then a potential `c` from `k + 1`, cost `c + p (1 - c)`.

That is at most the potential of one more draw from `k` on. -/
theorem capPot_step {a : ℝ} (ha : 0 < a) (k n : ℕ) {p : ℝ≥0∞}
    (hp : p ≤ ENNReal.ofReal ((k : ℝ) / a)) (hp1 : p ≤ 1) :
    capPot a (k + 1) n + p * (1 - capPot a (k + 1) n) ≤ capPot a k (n + 1) := by
  set Q := capProd a (k + 1) n with hQ
  have hQ0 : 0 ≤ Q := capProd_nonneg a (k + 1) n
  have hQ1 : Q ≤ 1 := capProd_le_one ha (k + 1) n
  have hx0 : 0 ≤ (k : ℝ) / a := div_nonneg (Nat.cast_nonneg k) ha.le
  set m := min ((k : ℝ) / a) 1 with hm
  have hm0 : 0 ≤ m := le_min hx0 zero_le_one
  have hpm : p ≤ ENNReal.ofReal m := by
    rw [hm]
    rcases le_total ((k : ℝ) / a) 1 with h | h
    · rw [min_eq_left h]; exact hp
    · rw [min_eq_right h, ENNReal.ofReal_one]; exact hp1
  have h1c : 1 - capPot a (k + 1) n = ENNReal.ofReal Q := by
    unfold capPot
    rw [← hQ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1
    ring
  rw [h1c]
  calc capPot a (k + 1) n + p * ENNReal.ofReal Q
      ≤ ENNReal.ofReal (1 - Q) + ENNReal.ofReal m * ENNReal.ofReal Q := by
        unfold capPot
        gcongr
    _ = ENNReal.ofReal (1 - Q + m * Q) := by
        rw [ENNReal.ofReal_add (by linarith) (mul_nonneg hm0 hQ0), ENNReal.ofReal_mul hm0]
    _ ≤ capPot a k (n + 1) := by
        unfold capPot
        refine ENNReal.ofReal_le_ofReal ?_
        rw [capProd_succ_bot, ← hQ]
        -- The first factor is `max 0 (1 - k / a) = 1 - m`.
        have hmax : max 0 (1 - (k : ℝ) / a) = 1 - m := by
          rw [hm]
          rcases le_total ((k : ℝ) / a) 1 with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]
          · rw [min_eq_right h, max_eq_left (by linarith)]
            ring
        rw [hmax]
        nlinarith

/-! ## The closed form -/

/-- **The potential and a birthday term fit under the closed form of Bertoni et al.**

Take `a` capacities, `a b` states, and `X` with `X + 1 / (a b) <= 1 / a^2`.

Then `X C(N, 2)` plus one minus the product of `N` factors from 1 on is at most the closed form.

The closed form is `((1 - 1 / b) N^2 + (1 + 1 / b) N) / (2 a)`. -/
theorem mul_choose_add_one_sub_capProd_le (a b X : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hX : X + 1 / (a * b) ≤ 1 / a ^ 2) (N : ℕ) :
    X * (N.choose 2 : ℕ) + (1 - capProd a 1 N) ≤
      ((1 - 1 / b) * (N : ℝ) ^ 2 + (1 + 1 / b) * N) / (2 * a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  induction N with
  | zero => simp [capProd_zero]
  | succ N ih =>
    set G := capProd a 1 N with hG
    have hG0 : 0 ≤ G := capProd_nonneg a 1 N
    have hG1 : G ≤ 1 := capProd_le_one ha0 1 N
    -- One more draw adds at most `G (N + 1) / a` to the potential.
    have hstep : 1 - capProd a 1 (N + 1) ≤ 1 - G + G * ((N + 1 : ℝ) / a) := by
      rw [capProd_succ_top, ← hG]
      have hcast : ((1 + N : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have := le_max_right (0 : ℝ) (1 - ((N : ℝ) + 1) / a)
      nlinarith
    have hchoose : ((N + 1).choose 2 : ℕ) = N.choose 2 + N := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    -- The closed form grows by `(N + 1) / a - N / (a b)`.
    have hclosed : ((1 - 1 / b) * ((N + 1 : ℕ) : ℝ) ^ 2 + (1 + 1 / b) * ((N + 1 : ℕ) : ℝ)) /
        (2 * a) = ((1 - 1 / b) * (N : ℝ) ^ 2 + (1 + 1 / b) * N) / (2 * a) +
          (((N : ℝ) + 1) / a - N / (a * b)) := by
      push_cast
      field_simp
      ring
    rw [hclosed, hchoose]
    push_cast
    -- It remains to fit the increment.
    have hinc : X * N + G * ((N + 1 : ℝ) / a) ≤ ((N : ℝ) + 1) / a - N / (a * b) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        simp [hG, capProd_zero]
      · -- After one draw the product is at most `1 - 1 / a`.
        have hG' : G ≤ 1 - 1 / a := by
          obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
          rw [hG, capProd_succ_bot]
          have h1 : max 0 (1 - ((1 : ℕ) : ℝ) / a) = 1 - 1 / a := by
            rw [max_eq_right]
            · norm_num
            · have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
              push_cast
              linarith
          rw [h1]
          have := capProd_le_one ha0 (1 + 1) n
          have := capProd_nonneg a (1 + 1) n
          have h1a : 0 ≤ 1 - 1 / a := by
            have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
            linarith
          nlinarith
        have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have key : X * N + N / (a * b) ≤ ((N : ℝ) + 1) / a ^ 2 := by
          have : (N : ℝ) * (X + 1 / (a * b)) ≤ (N : ℝ) * (1 / a ^ 2) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
          have h2 : (N : ℝ) * (1 / a ^ 2) ≤ ((N : ℝ) + 1) / a ^ 2 := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          calc X * N + N / (a * b) = (N : ℝ) * (X + 1 / (a * b)) := by ring
            _ ≤ _ := this.trans h2
        have hGa : G * (((N : ℝ) + 1) / a) ≤ (1 - 1 / a) * (((N : ℝ) + 1) / a) :=
          mul_le_mul_of_nonneg_right hG' (by positivity)
        have hexp : (1 - 1 / a) * (((N : ℝ) + 1) / a) =
            ((N : ℝ) + 1) / a - ((N : ℝ) + 1) / a ^ 2 := by
          field_simp
        linarith
    linarith

end EthLib.Cryptography.Sponge
