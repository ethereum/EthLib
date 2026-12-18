module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.DivisionResistance
public import EthLib.Cryptography.Proofs.Secp256k1.Security.ForwardSolver

/-!
# Proofs: the bound on a key-only forger

The advantage of a key-only forger is at most a sum of four terms.

Two terms are in `|A|`, one is a solver's advantage, and one is a square root over a second solver.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], Theorem 2, Figures 7, 9 and 10.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open OracleComp OracleSpec ENNReal LazyPermutation

variable {F G A M : Type}

variable [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] [DecidableEq G]
  [FinEnum F] [FinEnum A] [SampleableType F] [SampleableType A] [UniformAnswerMeasure (Unit →ₒ A)]

/-- **The bound on a key-only forger, by its chance of a fork index.** -/
theorem keyOnlyAdvantage_le_add_forkIndex
    -- The scheme, and the test of the inverse solver.
    {scheme : Scheme F G A M} {inImage : A → Bool}
    -- The test agrees with the search over all scalars for a nonzero multiple of `g`.
    (hImage : ∀ α, inImage α = encodesPoint scheme α)
    -- The base point is nonzero.
    (hg : scheme.g ≠ 0)
    -- The element `2` is nonzero in the scalars.
    (h2 : (2 : F) ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- Opposite points share their encoding.
    (hneg : scheme.EncodeNeg)
    -- The key-only forger, and its query bound `q`.
    (adversary : KeyOnlyAdversary F G A M) {q : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q` times.
    (hq : ∀ X, IsQueryBoundP (adversary.main X) (·.isRight = true) q) :
    -- The advantage of the forger is at most the following sum.
    keyOnlyAdvantage scheme adversary ≤
      -- The term `C(q + 1, 2) / |A|`.
      ((q + 1).choose 2 : ℝ≥0∞) / FinEnum.card A +
        -- The advantage of the inverse solver of the discrete logarithm.
        Pr{let b ← (DiffieHellman.dlogExperiment scheme.g
          (inverseSolver scheme inImage adversary))}[b = true] +
        -- The chance that the run has a fork index, with the key `x` drawn uniformly.
        Pr{let x ← liftComp ($ᵗ F : ProbComp F) (OutsideSpec A)
           -- The forger runs with the outside oracle on the key `x g`.
           let tr ← keyOnlyOutsideRun scheme adversary (x • scheme.g)}[
          (forkIndex scheme (x • scheme.g) q tr).isSome] := by
  have h1 := keyOnlyAdvantage_le_indep scheme adversary hq
  have h3 := keyOnlyIndepAdvantage_le_forkIndex_add_notMem scheme adversary hq
  -- The inverse solver is efficient only when the test of the image is, as Definition 2 (a) asks.
  have h4 := prEvent_inverse_le_dlog (inImage := inImage) hImage hg h2 hsemi hneg adversary
  refine h1.trans ((add_le_add (h3.trans (add_le_add le_rfl h4)) le_rfl).trans_eq ?_)
  ring

omit [FinEnum F] in
/-- **The chance of a fork index is bounded by the forward solver and division resistance.** -/
theorem forkIndex_mul_le_dlog_add_division
    -- The scheme, and its base point is nonzero.
    {scheme : Scheme F G A M} (hg : scheme.g ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- The key-only forger, and the bound `q` on the fork index.
    (adversary : KeyOnlyAdversary F G A M) (q : ℕ) :
    -- The chance `acc` that the run has a fork index, with the key drawn uniformly.
    let acc := Pr{let x ← liftComp ($ᵗ F : ProbComp F) (OutsideSpec A)
                  let tr ← keyOnlyOutsideRun scheme adversary (x • scheme.g)}[
      (forkIndex scheme (x • scheme.g) q tr).isSome]
    -- Then `acc (acc / (q + 1) - 1 / |A|)` is at most a sum of two terms.
    acc * (acc / (q + 1 : ℝ≥0∞) - (FinEnum.card A : ℝ≥0∞)⁻¹) ≤
      -- The advantage of the forward solver of the discrete logarithm.
      Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme adversary q)}[
        b = true] +
        -- And `q + 1` times the advantage of the reduction to division resistance.
        (q + 1) * divisionAdvantage scheme (divisionReduction scheme adversary q) := by
  intro acc
  refine (le_prEvent_isSome_contextFork_keyOnlyOutsideRun_uniform scheme adversary q).trans ?_
  have key : ∀ P : Option (KeyOnlyTrace F A M × KeyOnlyTrace F A M) → Prop,
      Pr{let x ← liftComp ($ᵗ F : ProbComp F) (OutsideSpec A); let r ← (contextFork
          (keyOnlyOutsideRun scheme adversary (x • scheme.g)) (forkBound q) (.inr ())
          (forkIndex scheme (x • scheme.g) q))}[P r] =
        Pr{let r ← (liftComp ($ᵗ F : ProbComp F) (OutsideSpec A) >>= fun x ↦ contextFork
          (keyOnlyOutsideRun scheme adversary (x • scheme.g)) (forkBound q) (.inr ())
          (forkIndex scheme (x • scheme.g) q))}[P r] := fun P ↦ by
    rw [map_bind]
  -- The second term is division resistance of `H`.
  --
  -- The hash `H` is fixed here, while their §2.3 draws a key for it.
  --
  -- So the bound charges the named reduction, and no adversary of division resistance in general.
  refine le_trans ?_ (add_le_add (prEvent_contextFork_div_ne_le_dlog hg hsemi adversary q)
    (prEvent_contextFork_div_eq_le_divisionAdvantage scheme adversary q))
  rw [key, key, key]
  refine (prEvent_mono _ _ _ fun r hr ↦ ?_).trans (prEvent_or_le _ _ _)
  obtain ⟨⟨tr₁, tr₂⟩, rfl⟩ := Option.isSome_iff_exists.mp hr
  by_cases hd : scheme.hash tr₁.forgery.1 / tr₁.forgery.2.1 =
      scheme.hash tr₂.forgery.1 / tr₂.forgery.2.1
  · exact .inr ⟨tr₁, tr₂, rfl, hd⟩
  · exact .inl ⟨tr₁, tr₂, rfl, hd⟩

/-- Take `a`, a finite nonzero `Q`, and `c`, `B` with `a (a / Q - c)` at most `B`.

Then `a` is at most `Q c` plus the square root of `Q B`. -/
private theorem le_mul_add_rpow_of_mul_div_sub_le {a Q c B : ℝ≥0∞} (hQ0 : Q ≠ 0) (hQ : Q ≠ ⊤)
    (h : a * (a / Q - c) ≤ B) : a ≤ Q * c + (Q * B) ^ (2⁻¹ : ℝ) := by
  rcases le_or_gt a (Q * c) with hac | hac
  · exact le_add_right hac
  have hsub : Q * (a / Q - c) = a - Q * c := by
    rw [ENNReal.mul_sub (fun _ _ ↦ hQ), ENNReal.mul_div_cancel hQ0 hQ]
  have hsq : (a - Q * c) ^ (2 : ℝ) ≤ Q * B := by
    rw [ENNReal.rpow_two, sq]
    calc (a - Q * c) * (a - Q * c) ≤ a * (a - Q * c) := by gcongr; exact tsub_le_self
      _ = Q * (a * (a / Q - c)) := by rw [← hsub]; ring
      _ ≤ Q * B := by gcongr
  have hd : a - Q * c ≤ (Q * B) ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.le_rpow_inv_iff (by norm_num)]
    exact hsq
  calc a = Q * c + (a - Q * c) := (add_tsub_cancel_of_le hac.le).symm
    _ ≤ Q * c + (Q * B) ^ (2⁻¹ : ℝ) := by gcongr

/-- **The bound on a key-only forger.** -/
theorem keyOnlyAdvantage_le
    -- The scheme, and the test of the inverse solver.
    {scheme : Scheme F G A M} {inImage : A → Bool}
    -- The test agrees with the search over all scalars for a nonzero multiple of `g`.
    (hImage : ∀ α, inImage α = encodesPoint scheme α)
    -- The base point is nonzero.
    (hg : scheme.g ≠ 0)
    -- The element `2` is nonzero in the scalars.
    (h2 : (2 : F) ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- Opposite points share their encoding.
    (hneg : scheme.EncodeNeg)
    -- The key-only forger, and its query bound `q`.
    (adversary : KeyOnlyAdversary F G A M) {q : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q` times.
    (hq : ∀ X, IsQueryBoundP (adversary.main X) (·.isRight = true) q) :
    -- The advantage of the forger is at most the following sum.
    keyOnlyAdvantage scheme adversary ≤
      -- The term `C(q + 1, 2) / |A|`.
      ((q + 1).choose 2 : ℝ≥0∞) / FinEnum.card A +
        -- The advantage `ε''` of the inverse solver of the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (inverseSolver scheme inImage adversary)}[
          b = true] +
        -- The term `(q + 1) / |A|`.
        (q + 1 : ℝ≥0∞) / FinEnum.card A +
        -- The square root of `(q + 1) (ε' + (q + 1) ε_dr)`.
        ((q + 1 : ℝ≥0∞) *
          -- The advantage `ε'` of the forward solver, which works from a fork.
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme adversary q)}[
              b = true] +
            -- Plus `(q + 1) ε_dr`, for the reduction to division resistance of `H`.
            (q + 1) * divisionAdvantage scheme (divisionReduction scheme adversary q))) ^
          (2⁻¹ : ℝ) := by
  -- Each of the three adversaries is built from the forger.
  --
  -- Each advantage is a term of the bound.
  have h1 := keyOnlyAdvantage_le_add_forkIndex hImage hg h2 hsemi hneg adversary hq
  have h3 := le_mul_add_rpow_of_mul_div_sub_le (by positivity) (by simp)
    (forkIndex_mul_le_dlog_add_division hg hsemi adversary q)
  refine h1.trans ?_
  -- This is their Theorem 2.
  --
  -- Their `Q` is `q + 1` here, and their `|B|` is `|A|`.
  --
  -- Their bound is `√(2 Q^2 ε_dr + 2 Q ε') + ε'' + Q^2 / 2^L`, where `ε''` is the inverse solver's.
  --
  -- Here the terms in `|A|` sum to `Q (Q + 1) / (2 |A|)`, at most `Q^2 / |A|`.
  --
  -- The root here is `√(Q ε' + Q^2 ε_dr)`, so the bound here is at most theirs.
  --
  -- The theorems bound chances only; no theorem states the running times of the three adversaries.
  --
  -- Their key generation draws the key from the nonzero scalars; here it draws it from all of them.
  --
  -- So the advantage here is the source's times `(n - 1) / n`, where `n` is the number of scalars.
  calc _ ≤ ((q + 1).choose 2 : ℝ≥0∞) / FinEnum.card A +
          Pr{let b ← (DiffieHellman.dlogExperiment scheme.g
            (inverseSolver scheme inImage adversary))}[b = true] +
          ((q + 1 : ℝ≥0∞) * (FinEnum.card A : ℝ≥0∞)⁻¹ +
            ((q + 1 : ℝ≥0∞) *
              (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme adversary q)}[
                  b = true] +
                (q + 1) * divisionAdvantage scheme (divisionReduction scheme adversary q))) ^
              (2⁻¹ : ℝ)) := by gcongr
    _ = _ := by rw [div_eq_mul_inv ((q + 1 : ℝ≥0∞))]; ring

end EthLib.Cryptography.Secp256k1.Security
