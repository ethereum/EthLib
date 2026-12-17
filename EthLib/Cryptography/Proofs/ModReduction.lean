module

public import VCVio.OracleComp.EvalDist.DiscreteTVDistFintype
public import VCVio.OracleComp.Constructions.SampleableType.Basic
import Mathlib.Data.Int.CardIntervalMod
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Proofs: reduction mod `p` of a uniform integer

A uniform integer below `N`, reduced mod `p`, is not quite uniform when `p` does not divide `N`.

With `b = N mod p`, the `b` smallest residues have one preimage more than the other `p - b`.

So its statistical distance from uniform is exactly `b (p - b) / (p N)`.

Hashing to a field reads an element this way, with `N` a power of 256 well above `p`.
-/

@[expose] public section

namespace EthLib.Cryptography

open OracleComp

/-- Below `N`, residue `y` mod `p` has `N / p` preimages, and one more if `y < N mod p`. -/
private theorem card_filter_natCast_eq {N p : ℕ} [NeZero p] (y : ZMod p) :
    (Finset.univ.filter fun x : Fin N => (x.val : ZMod p) = y).card
      = N / p + if y.val < N % p then 1 else 0 := by
  -- Mathlib counts the numbers below `N` congruent to `y` mod `p`.
  rw [← Nat.mod_eq_of_lt (ZMod.val_lt y), ← Nat.count_modEq_card N (Nat.pos_of_neZero p),
    Nat.count_eq_card_filter_range, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  -- Two numbers have the same cast to `ZMod p` exactly when they are congruent mod `p`.
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.isLt, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, hx, ZMod.natCast_zmod_val]
  · rintro ⟨hn, h⟩
    refine ⟨⟨n, hn⟩, ?_, rfl⟩
    show (n : ZMod p) = y
    rw [← ZMod.natCast_zmod_val y]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- A uniform integer below `N`, reduced mod `p`, is at distance `b (p - b) / (p N)` from uniform.

Here `b = N mod p`. -/
theorem discreteTVDist_natCast_uniform {N p : ℕ} [NeZero N] [NeZero p] :
    discreteTVDist ((fun x : Fin N => (x.val : ZMod p)) <$> ($ᵗ (Fin N))) ($ᵗ (ZMod p)) =
      ((N % p : ℕ) : ℝ) * ((p - N % p : ℕ) : ℝ) / ((p : ℝ) * N) := by
  -- With `p = n + 1`, `ZMod p` is `Fin p`, so a sum over it is a sum over `range p`.
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_neZero p)
  -- The distance is half the sum, over residues, of the gap to the uniform probability.
  rw [discreteTVDist.eq_half_sum_abs]
  -- Residue `y` has probability its count of preimages over `N`, and uniform gives it `1 / p`.
  simp only [prEvent_map, SampleableType.prEvent_uniformSample, card_filter_natCast_eq,
    Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Fintype.card_fin,
    ZMod.card, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_one,
    ENNReal.toReal_one]
  -- Write `N = p q + b` with `b < p`.
  set b := N % (n + 1) with hb
  set q := N / (n + 1) with hq
  have hbp : b < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  have hNqb : (N : ℝ) = (n + 1 : ℕ) * q + b := by
    rw [hb, hq]
    exact_mod_cast (Nat.div_add_mod N (n + 1)).symm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hppos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hcast : ((n + 1 - b : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - b := by
    rw [Nat.cast_sub hbp.le]
  have hsum : ∑ x : ZMod (n + 1),
        |((q + if x.val < b then 1 else 0 : ℕ) : ℝ) / N - 1 / ((n + 1 : ℕ) : ℝ)|
      = ∑ i ∈ Finset.range (n + 1),
        |((q + if i < b then 1 else 0 : ℕ) : ℝ) / N - 1 / ((n + 1 : ℕ) : ℝ)| :=
    Fin.sum_univ_eq_sum_range
      (fun i => |((q + if i < b then 1 else 0 : ℕ) : ℝ) / N - 1 / ((n + 1 : ℕ) : ℝ)|) _
  -- The `b` residues below `b` each sit `(p - b) / (p N)` above uniform.
  --
  -- The other `p - b` residues each sit `b / (p N)` below it.
  rw [hsum, ← Finset.sum_range_add_sum_Ico _ hbp.le,
    Finset.sum_congr (s₁ := Finset.range b) rfl
      (g := fun _ => ((n + 1 - b : ℕ) : ℝ) / ((n + 1 : ℕ) * N)) (fun i hi => ?_),
    Finset.sum_congr (s₁ := Finset.Ico b (n + 1)) rfl
      (g := fun _ => (b : ℝ) / ((n + 1 : ℕ) * N)) (fun i hi => ?_)]
  · simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, hcast]
    field_simp
    ring
  · -- Here `N = p q + b` makes the gap `q / N - 1 / p` equal to `-b / (p N)`.
    rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), Nat.add_zero, abs_of_nonpos]
    · field_simp
      linarith
    · rw [sub_nonpos, div_le_div_iff₀ hNpos hppos]
      nlinarith
  · -- Here the gap `(q + 1) / N - 1 / p` is `(p - b) / (p N)`.
    rw [ite_eq_left (Finset.mem_range.mp hi), hcast, Nat.cast_add, Nat.cast_one, abs_of_nonneg]
    · field_simp
      linarith
    · rw [sub_nonneg, div_le_div_iff₀ hppos hNpos]
      nlinarith

end EthLib.Cryptography
