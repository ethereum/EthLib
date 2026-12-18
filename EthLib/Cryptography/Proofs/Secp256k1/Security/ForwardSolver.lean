module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.ForwardCase
public import EthLib.Cryptography.Proofs.Secp256k1.Security.InverseCase

/-!
# Proofs: two forgeries on one forward query give the discrete logarithm

A solver finds the key whenever the fork succeeds and the two forgeries divide apart.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], Figure 9 and the text after Figure 10.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open OracleComp OracleSpec ENNReal LazyPermutation

variable {F G A M : Type}

variable [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] [DecidableEq G]

/-- The key from two forgeries on one point and the key `X`.

The key for the sign `1` is kept if it gives `X`, and the key for the sign `-1` is taken if not. -/
def extractForward (scheme : Scheme F G A M) (X : G) (z z' : M × F × F) : F :=
  -- The sign `η` with `R' = η R` is not known.
  --
  -- Their text leaves it unknown; here both signs are tried, and the one that gives `X` is kept.
  if forwardKey scheme z z' 1 • scheme.g = X then forwardKey scheme z z' 1
  else forwardKey scheme z z' (-1)

omit [DecidableEq F] in
/-- **Two valid forgeries on one point that divide apart give the key.** -/
theorem extractForward_eq
    -- The scheme, and its base point is nonzero.
    {scheme : Scheme F G A M} (hg : scheme.g ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- The key is `x g`, and two forgeries `(m, t, s)` and `(m', t', s')`.
    {x : F} {z z' : M × F × F}
    -- The scalar `t` is nonzero.
    (ht : z.2.1 ≠ 0)
    -- The scalar `s` is nonzero.
    (hs : z.2.2 ≠ 0)
    -- The scalar `t'` is nonzero.
    (ht' : z'.2.1 ≠ 0)
    -- The scalar `s'` is nonzero.
    (hs' : z'.2.2 ≠ 0)
    -- The point `U = H(m) g + t x g` is nonzero.
    (hU : scheme.hash z.1 • scheme.g + z.2.1 • x • scheme.g ≠ 0)
    -- The point `U' = H(m') g + t' x g` is nonzero.
    (hU' : scheme.hash z'.1 • scheme.g + z'.2.1 • x • scheme.g ≠ 0)
    -- The points `U / s` and `U' / s'` share their encoding.
    (hpt : forgeryPoint scheme (x • scheme.g) z = forgeryPoint scheme (x • scheme.g) z')
    -- The forgeries divide apart: `H(m) / t` and `H(m') / t'` differ.
    (hdiv : scheme.hash z.1 / z.2.1 ≠ scheme.hash z'.1 / z'.2.1) :
    -- The key from the two forgeries is `x`.
    extractForward scheme (x • scheme.g) z z' = x := by
  have hinj := smul_left_injective F hg
  obtain ⟨m, t, s⟩ := z
  obtain ⟨m', t', s'⟩ := z'
  simp only at ht hs ht' hs' hU hU' hdiv
  -- Both checks passed at the same point, so `R = U / s` and `R' = U' / s'` have one encoding.
  have hR : (s⁻¹ * (scheme.hash m + t * x)) • scheme.g ≠ 0 := by
    rw [mul_smul, add_smul, mul_smul]; exact smul_ne_zero (inv_ne_zero hs) hU
  have hR' : (s'⁻¹ * (scheme.hash m' + t' * x)) • scheme.g ≠ 0 := by
    rw [mul_smul, add_smul, mul_smul]; exact smul_ne_zero (inv_ne_zero hs') hU'
  rw [forgeryPoint_smul, forgeryPoint_smul] at hpt
  -- With a semi-injective encoding, `R' = η R` for a sign `η`.
  have key : s'⁻¹ * (scheme.hash m' + t' * x) = 1 * (s⁻¹ * (scheme.hash m + t * x)) ∨
      s'⁻¹ * (scheme.hash m' + t' * x) = -1 * (s⁻¹ * (scheme.hash m + t * x)) := by
    rcases hsemi _ _ hR hR' hpt with h | h
    · exact Or.inl (by rw [one_mul]; exact hinj h)
    · exact Or.inr (hinj (show _ • _ = (-1 * _) • _ by rw [neg_one_mul, neg_smul]; exact h))
  -- Let `r` be the discrete logarithm of `R`.
  --
  -- Then `s r = H(m) + t x` and `s' η r = H(m') + t' x`.
  --
  -- Divide by `t` and by `t'`, and subtract: `r (s / t - η s' / t') = H(m) / t - H(m') / t'`.
  --
  -- As `H(m) / t ≠ H(m') / t'`, `s / t - η s' / t'` is nonzero.
  --
  -- So `r` and then `x = (s r - H(m)) / t` follow.
  simp only [extractForward]
  -- The key from `η = 1` is kept if it gives `X`, and the other is taken if not.
  rcases key with h | h
  · have := forwardKey_eq_of (scheme := scheme) (z := (m, t, s)) (z' := (m', t', s'))
      ht hs ht' hs' h hdiv
    rw [this]; simp
  · split_ifs with hc
    · exact hinj hc
    · exact forwardKey_eq_of (scheme := scheme) (z := (m, t, s)) (z' := (m', t', s'))
        ht hs ht' hs' h hdiv

variable [FinEnum A] [SampleableType F] [SampleableType A]

/-- The solver of the discrete logarithm from a key-only forger, for forgeries on forward pairs.

It forks the key-only run on its instance `X` at the forgery's query, with uniform answers.

If the fork returns two forgeries, it returns the key they give, and `0` otherwise.

It runs the forger twice, so it is efficient when the forger, the hash and the encoding are.

No theorem states the running time.

It reads the base point of the scheme, not its first argument. -/
def forwardSolver (scheme : Scheme F G A M) (adversary : KeyOnlyAdversary F G A M) (q : ℕ) :
    DiffieHellman.DLogAdversary F G := fun _ X => do
  -- Their fork reuses the coins `ρ`.
  --
  -- The fork here draws fresh coins after the forked query.
  let r ← simulateQ outsideSample (contextFork (keyOnlyOutsideRun scheme adversary X)
    (forkBound q) (.inr ()) (forkIndex scheme X q))
  pure <| match r with
    | some (tr₁, tr₂) => extractForward scheme X tr₁.forgery tr₂.forgery
    | none => 0

variable [UniformAnswerMeasure (Unit →ₒ A)]

/-- **A fork whose forgeries divide apart gives the discrete logarithm.** -/
theorem prEvent_contextFork_div_ne_le_dlog
    -- The scheme, and its base point is nonzero.
    {scheme : Scheme F G A M} (hg : scheme.g ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- The key-only forger.
    (adversary : KeyOnlyAdversary F G A M)
    -- The bound `q` on the fork index only, so no bound on the queries of the forger is assumed.
    (q : ℕ) :
    -- Draw the key uniformly, and fork the key-only run at the forgery's query.
    Pr{let x ← liftComp ($ᵗ F : ProbComp F) (OutsideSpec A)
       let r ← contextFork (keyOnlyOutsideRun scheme adversary (x • scheme.g)) (forkBound q)
         (.inr ()) (forkIndex scheme (x • scheme.g) q)}[
      -- The fork returns two forgeries `(m, t, s)` and `(m', t', s')`.
      ∃ tr₁ tr₂, r = some (tr₁, tr₂) ∧
        -- They divide apart: `H(m) / t` and `H(m') / t'` differ.
        scheme.hash tr₁.forgery.1 / tr₁.forgery.2.1 ≠
          scheme.hash tr₂.forgery.1 / tr₂.forgery.2.1] ≤
      -- That happens at most as often as the forward solver finds the discrete logarithm.
      Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme adversary q)}[
        b = true] := by
  -- Their `Q` is `q + 1` here.
  --
  -- The discrete-logarithm game draws the key from all scalars, as the key-only game does.
  --
  -- Their key generation draws it from the nonzero scalars.
  have hrun : ∀ x : F, EvalDistEq
      (simulateQ outsideSample (contextFork (keyOnlyOutsideRun scheme adversary (x • scheme.g))
        (forkBound q) (.inr ()) (forkIndex scheme (x • scheme.g) q)))
      (contextFork (keyOnlyOutsideRun scheme adversary (x • scheme.g))
        (forkBound q) (.inr ()) (forkIndex scheme (x • scheme.g) q)) := fun x =>
    simulateQ_outsideSample_evalDistEq _
  have hL := (((evalDistEq_liftComp_uniform (superSpec := OutsideSpec A) ($ᵗ F : ProbComp F)).symm
    ).bind hrun).prEvent_eq (fun r => ∃ tr₁ tr₂, r = some (tr₁, tr₂) ∧
        scheme.hash tr₁.forgery.1 / tr₁.forgery.2.1 ≠
          scheme.hash tr₂.forgery.1 / tr₂.forgery.2.1)
  simp only [map_bind] at hL
  rw [← hL]
  simp only [DiffieHellman.dlogExperiment, forwardSolver, bind_assoc, pure_bind]
  simp only [map_bind, map_pure, decide_eq_true_eq]
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  simp only [bind_pure_comp]
  refine prEvent_mono_of_support _ _ _ fun r hr hE => ?_
  rw [support_simulateQ_outsideSample] at hr
  obtain ⟨tr₁, tr₂, rfl, hne⟩ := hE
  obtain ⟨hm₁, hm₂⟩ := mem_support_keyOnlyOutsideRun_of_mem_support_contextFork scheme adversary
    _ q hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpt, hv₁, hv₂⟩ :=
    forward_eq_of_mem_support_contextFork scheme adversary _ q hr
  obtain ⟨-, ht, hs, hU, -⟩ :=
    of_verified_of_mem_support_keyOnlyOutsideRun scheme adversary _ hm₁ hv₁
  obtain ⟨-, ht', hs', hU', -⟩ :=
    of_verified_of_mem_support_keyOnlyOutsideRun scheme adversary _ hm₂ hv₂
  exact extractForward_eq hg hsemi ht hs ht' hs' hU hU' hpt hne
