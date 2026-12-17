module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.Conflict
public import EthLib.Cryptography.Proofs.Secp256k1.Security.KeylessForger
public import EthLib.Cryptography.Proofs.Secp256k1.Security.KeyOnlyBound

/-!
# Proofs: the bound on a chosen-message forger of ECDSA

Theorem 1 of the source bounds a chosen-message forger, by a key-only forger.

With Theorem 2 of the source, the second bound here has no key-only forger.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], Theorems 1 and 2, Figures 4 to 6.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open OracleComp OracleSpec ENNReal

variable {F G A M : Type}

variable [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M]
  [FinEnum F] [SampleableType F] [FinEnum A]

/-- **The bound on a chosen-message forger, by a key-only forger.** -/
theorem forgeAdvantage_le_keyOnly
    -- The scheme, and its base point is nonzero.
    {scheme : Scheme F G A M} (hg : scheme.g ≠ 0)
    -- The encoding is semi-injective.
    (hsemi : scheme.SemiInjective)
    -- The normal form keeps or negates `s`.
    (hnorm : scheme.NormalizeSign)
    -- The signer tries at most `fuel` nonces per message.
    (fuel : ℕ)
    -- The forger, and its two query bounds `q_Π` and `q_S`.
    (adversary : Adversary F G A M) {qPerm qSign : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q_Π` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, it asks for signatures at most `q_S` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- The advantage of the forger is at most the sum of four terms.
    forgeAdvantage scheme fuel adversary ≤
      -- The advantage of the key-only forger built from it.
      keyOnlyAdvantage scheme (keylessForger scheme fuel adversary) +
        -- The advantage of the solver of the discrete logarithm built from it.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        -- The advantage of the collision finder built from it.
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        -- The bound on a conflict in the cache of `Π`.
        conflictBound F A fuel qPerm qSign := by
  -- The bound departs from their Theorem 1 in the ways that the comments of this proof list.
  --
  -- This is their Theorem 1.
  --
  -- Their bound is `ε_0 + ε_cr + 3 Q Q_s / ((q - 1) / 2 - Q)`.
  --
  -- There `Q = Q_s + Q_Π`, and `q` is the group order.
  --
  -- The proof follows their games of Figures 4 and 5, and their forger of Figure 6.
  --
  -- Departures that touch no single step below:
  -- - The signing oracle answers a repeated message from its cache, as RFC 6979 does.
  --   Their signing oracle draws a fresh nonce on each request.
  -- - Their key generation draws the key from the nonzero scalars.
  --   Here it draws it from all of them.
  -- - No theorem states the running times of the forger, the solver or the finder.
  --
  -- The game with the signer that has no key has the law of the game with `Π` programmed.
  --
  -- Their Game G3 records a pair of `Π` only when a nonce signs.
  --
  -- Their Game G2 records it before its checks.
  --
  -- So their claim that the forger wins as often in both games does not follow as written.
  --
  -- The signer with no key here records the pairs of failed nonces too.
  have hwin : Pr{let z ← programmedExperiment scheme fuel adversary}[
      ProgrammedWin scheme z ∧ ¬z.2.2.1.Conflict] ≤
      Pr{let z ← keylessExperiment scheme fuel adversary}[ProgrammedWin scheme z] := by
    rw [EvalDistEq.prEvent_eq (keylessExperiment_evalDistEq_programmedExperiment hg fuel adversary)]
    exact prEvent_mono _ _ _ fun z hz => hz.1
  -- First the third term: a forgery on the hash of a signed message is a collision of `H`.
  --
  -- The hash `H` is fixed, while their §2.3 draws a key for it.
  --
  -- So the bound charges the named finder of collisions.
  --
  -- It charges no adversary against collisions in general.
  calc forgeAdvantage scheme fuel adversary
      ≤ noCollisionAdvantage scheme fuel adversary +
          collisionAdvantage scheme (collisionFinder scheme fuel adversary) :=
        forgeAdvantage_le_noCollisionAdvantage_add_collisionAdvantage scheme fuel adversary
    _ ≤ (keyOnlyAdvantage scheme (keylessForger scheme fuel adversary) +
          Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
            b = true] + conflictBound F A fuel qPerm qSign) +
          collisionAdvantage scheme (collisionFinder scheme fuel adversary) := by
        gcongr
        -- This step bounds the first two terms, a win with no conflict, by the signer with no key.
        --
        -- Their forger signs again at line 30 of Figure 6, which may fail.
        --
        -- Their forger also asks `Π` again when it signs there.
        --
        -- Here the case of a programmed point is charged to a named solver instead.
        --
        -- That solver finds the discrete logarithm.
        --
        -- That adds the second term.
        --
        -- This step also bounds the last term, the chance of a conflict in the cache of `Π`.
        --
        -- The signer tries up to `fuel` nonces per request, where theirs tries one.
        --
        -- So their `Q_s` becomes `fuel · q_S` in the bound on a conflict.
        --
        -- The check of the forgery may relay one more query of `Π`.
        --
        -- Their Definition 4 rules that out.
        --
        -- So their `Q_Π` becomes `q_Π + 1` there.
        --
        -- The bound on a conflict keeps the three terms of their proof, before they sum them.
        --
        -- Its terms are in `|A|` and `|F|`, with `N = q_Π + 1 + fuel · q_S` for their `Q`.
        --
        -- No theorem compares the two.
        exact (noCollisionAdvantage_le_programmed scheme fuel adversary).trans
          (add_le_add (hwin.trans (prEvent_keylessExperiment_win_le hg hsemi hnorm fuel adversary))
            (prEvent_programmedExperiment_conflict_le hg hsemi fuel adversary hPerm hSign))
    _ = _ := add_right_comm _ _ _

variable [SampleableType A] [UniformAnswerMeasure (Unit →ₒ A)]

/-- **The bound on a chosen-message forger.** -/
theorem forgeAdvantage_le
    -- The scheme, and the test of the inverse solver.
    {scheme : Scheme F G A M} {inImage : A → Bool}
    -- The test agrees with a search over the nonzero multiples of the base point.
    (hImage : ∀ α, inImage α = encodesPoint scheme α)
    -- The base point is nonzero, and `2` is nonzero in the scalars.
    (hg : scheme.g ≠ 0) (h2 : (2 : F) ≠ 0)
    -- The encoding is semi-injective, and opposite points share their encoding.
    (hsemi : scheme.SemiInjective) (hneg : scheme.EncodeNeg)
    -- The normal form keeps or negates `s`.
    (hnorm : scheme.NormalizeSign)
    -- The signer tries at most `fuel` nonces per message.
    (fuel : ℕ)
    -- The forger, and its two query bounds `q_Π` and `q_S`.
    (adversary : Adversary F G A M) {qPerm qSign : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q_Π` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, it asks for signatures at most `q_S` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- The key-only forger built from it, which the next two solvers and the reduction are built on.
    let forger := keylessForger scheme fuel adversary
    -- The advantage of the forger is at most the following sum.
    forgeAdvantage scheme fuel adversary ≤
      -- The key-only forger's bound adds `C(q_Π + 1, 2) / |A|`.
      ((qPerm + 1).choose 2 : ℝ≥0∞) / FinEnum.card A +
        -- It adds the advantage of the inverse solver of the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (inverseSolver scheme inImage forger)}[
          b = true] +
        -- It adds `(q_Π + 1) / |A|`.
        (qPerm + 1 : ℝ≥0∞) / FinEnum.card A +
        -- It adds the square root of `q_Π + 1` times a sum of two terms.
        ((qPerm + 1 : ℝ≥0∞) *
          -- The advantage of the forward solver of the discrete logarithm, which works from a fork.
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme forger qPerm)}[
              b = true] +
            -- And `q_Π + 1` times the advantage of the reduction to division resistance.
            (qPerm + 1) * divisionAdvantage scheme (divisionReduction scheme forger qPerm))) ^
          (2⁻¹ : ℝ) +
        -- The advantage of the solver of the discrete logarithm built from the forger.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        -- The advantage of the collision finder built from the forger.
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        -- The bound on a conflict in the cache of `Π`.
        conflictBound F A fuel qPerm qSign := by
  -- The bound has the departures of both bounds, which the comments of the two proofs list.
  intro forger
  -- Bound the key-only forger in turn, by their Theorem 2.
  --
  -- The departures of that bound add to those of the first:
  -- - Their `Q` is `q_Π + 1` there, and the bound there has another form.
  --   It is at most theirs term by term, which no theorem states.
  -- - Its solvers of the discrete logarithm draw the key from all scalars.
  --   That is a gap of at most `1 / q`.
  -- - Its inverse solver is efficient only when the test of the image is.
  -- - Its proof marks each new forward query with a query of the coins at the code of its point.
  -- - It covers the encodings where opposite points share their encoding, as ECDSA's does.
  --   So it covers the case of ECDSA of their Definition 2 (b), and not the injective case.
  have hkey := keyOnlyAdvantage_le hImage hg h2 hsemi hneg forger
    (isQueryBoundP_keylessForger scheme fuel adversary hPerm)
  refine (forgeAdvantage_le_keyOnly hg hsemi hnorm fuel adversary hPerm hSign).trans ?_
  gcongr ?_ + _ + _ + _

end EthLib.Cryptography.Secp256k1.Security
