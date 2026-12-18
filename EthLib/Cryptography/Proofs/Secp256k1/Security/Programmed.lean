module

public import EthLib.Cryptography.Proofs.ProgrammedPermutation
public import EthLib.Cryptography.Proofs.Secp256k1.Security.Collision
public import EthLib.Cryptography.Proofs.Secp256k1.Security.JointGame

/-!
# Proofs: the ECDSA game with `Π` programmed by the signer

Here the signer programs `Π`.

The adversary's queries go to an overlay in front of the lazy permutation.

The chance to win the lazy game with no collision is at most a sum of two chances in this game.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], Figures 4 and 5, from Game G1 to Game G2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open OracleComp OracleSpec ENNReal LazyPermutation

variable {F G A M : Type} [FinEnum A]

variable [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq M]

/-! ## The game with `Π` programmed -/

omit [DecidableEq G] [DecidableEq M] in
/-- A nonzero nonce, with `Π` programmed, programs the query of its point with a uniform answer. -/
theorem simulateQ_programPermImpl_signNonceQ_run
    -- The scheme, the key `x` and the message `m`.
    (scheme : Scheme F G A M) (x : F) (m : M)
    -- A nonzero nonce `k`, and the starting state.
    {k : F} (hk : k ≠ 0) (s : ProgrammedCache A × PermCache A) :
    -- The nonce run with `Π` programmed is as follows.
    (simulateQ programPermImpl (signNonceQ scheme x m k)).run s =
      -- From the answer `b`, the nonce takes `t = ψ(b)`.
      (fun b => ((let t := scheme.reduce b
          -- The nonce takes `u = H(m) + x t`.
          let u := scheme.hash m + x * t
          -- A zero `k`, `t` or `u` fails, else the signature is `t` and the normal form of `u / k`.
          if k = 0 ∨ t = 0 ∨ u = 0 then none else some (t, scheme.normalize (u / k))),
        -- The pair of the encoding of `k g` and `b` joins the cache, tagged as programmed.
        (((scheme.encode (k • scheme.g), b), true) :: s.1, s.2))) <$>
        -- The answer `b` is drawn uniformly at the encoding of `k g`.
        uniformOutside [] (scheme.encode (k • scheme.g)) := by
  simp only [signNonceQ, hk, ite_false, conversionQ, simulateQ_map, StateT.run_map]
  have hq : (simulateQ programPermImpl (query (spec := unifSpec + PermSpec A)
      (.inr (.inl (scheme.encode (k • scheme.g)))))).run s =
      (fun b => (b, (((scheme.encode (k • scheme.g), b), true) :: s.1, s.2))) <$>
        (uniformOutside [] (scheme.encode (k • scheme.g)) : ProbComp A) := by
    simp [simulateQ_query]
    rfl
  rw [hq, Functor.map_map, Functor.map_map]

variable [SampleableType F]

/-- The game with `Π` programmed by the signer, after their Game G2.

It differs from it in these ways.

Its conflicts do not stop it, its signer tries up to `fuel` nonces, and it always checks.

That check may relay a new query of `Π`.

Its key is drawn from all scalars.

The win, with no collision and a new message, is a separate event.

It draws the key, and runs the adversary with the overlay of `Π` and the programming signer.

Then it checks the forgery through the overlay, also when its message was signed.

It returns the forgery, the result of the check, and the final states. -/
def programmedExperiment (scheme : Scheme F G A M) (fuel : ℕ) (adversary : Adversary F G A M) :
    ProbComp (((M × F × F) × Bool) × JointState F M (ProgrammedCache A × PermCache A)) := do
  let x ← $ᵗ F
  -- The lazy game keeps one cache of `Π`, and the signer asks `Π` like the adversary does.
  --
  -- Here the signer programs `Π` instead.
  --
  -- The adversary's queries go to an overlay.
  --
  -- The overlay answers from its own cache.
  --
  -- Otherwise it asks the lazy permutation, and records the answer.
  --
  -- So the lazy permutation sees only the relayed queries.
  --
  -- Each pair of the overlay's cache carries a flag: set by the signer, or relayed.
  --
  -- Their `Π_S` holds the pairs set by the signer, and their `Π_O` the relayed pairs.
  --
  -- The overlay and the programming oracle come from a shared module on lazy permutations.
  --
  -- Their aborts in lines 05, 11, 13 and 25 are conflicts here.
  --
  -- The relayed query of the check adds one more source of conflict.
  --
  -- They stop the game, where here the game goes on and the event excludes them.
  (simulateQ (jointImpl overlayLazyOracle
      -- For each nonzero nonce, the signer draws the answer uniformly from all of `A`.
      --
      -- It records the pair, also when its signature then fails.
      --
      -- Their signer tries one nonce, and the one here tries up to `fuel`.
      --
      -- Each nonzero nonce asks `Π` once, so it records a pair.
      --
      -- Their line 14 records it before the checks of lines 16 and 19 too.
      --
      -- So the cache holds up to `fuel` pairs set by the signer per signing query.
      --
      -- So their counts of `Q_s` pairs set by the signer become `fuel` times `Q_s`.
      --
      -- The keyless signer of their Game G3 must record the pairs of failed nonces as well.
      --
      -- Otherwise the cache, and the answers of later queries, differ from the ones here.
      --
      -- Their Figure 5 records only at line 40, after the checks of lines 31, 34 and 36.
      --
      -- So this departs from the source.
      (liftFresh programPermOracle fun m => signFreshQ scheme x m fuel))
    -- The game also always checks the forgery, through the overlay, even on a signed message.
    --
    -- Their Definition 4 rules out the new query of `Π` that this check may relay.
    --
    -- So a bound on the chance of a conflict counts that query too.
    (runWithCheck scheme adversary (x • scheme.g))).run ([], ([], []))

/-- Whether a run of the game with `Π` programmed wins with no collision.

The forged message is new, the check passes, and no other signed message has its hash. -/
def ProgrammedWin (scheme : Scheme F G A M)
    (z : ((M × F × F) × Bool) × JointState F M (ProgrammedCache A × PermCache A)) : Prop :=
  signed z.2.1 z.1.1.1 = false ∧ z.1.2 = true ∧ collisionOf scheme z.2.1 z.1.1.1 = none

/-- **A win with no collision, against the game with `Π` programmed.**

The chance to win the chosen-message game with no collision is at most a sum of two chances.

Both are chances in the programmed game.

The first is the chance to win there with no collision and no conflict in the cache of `Π`.

The second is the chance of a conflict there.

The module on conflicts bounds the second chance, for a nonzero base point and a semi-injective `φ`.

With the base point `0`, every nonce programs the same query, and the second one conflicts. -/
theorem noCollisionAdvantage_le_programmed (scheme : Scheme F G A M) (fuel : ℕ)
    (adversary : Adversary F G A M) :
    noCollisionAdvantage scheme fuel adversary ≤
      Pr{let z ← programmedExperiment scheme fuel adversary}[
        ProgrammedWin scheme z ∧ ¬z.2.2.1.Conflict] +
      Pr{let z ← programmedExperiment scheme fuel adversary}[z.2.2.1.Conflict] := by
  rw [noCollisionAdvantage_eq_lazy, StateT.run'_eq, prEvent_map,
    simulateQ_lazyPermImpl_experimentViewQ_run, jointExperiment, programmedExperiment,
    prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_add]
  gcongr
  rw [prEvent_jointRun_eq_runWithCheck scheme adversary _ lazyPermOracle [] _
    fun f c => collisionOf scheme c f.1 = none]
  have hfresh := fun m (s : ProgrammedCache A × PermCache A) (hs : s.2 = s.1.relayed)
      (_ : ¬s.1.Conflict) (Q : Option (F × F) × PermCache A → Prop) =>
    dominatedUntilBad_programPermImpl.prEvent_simulateQ_run_map_and_not_bad_le
      preservesInv_programPermImpl_relayed preservesInv_programPermImpl_conflict
      (signFreshQ scheme x m fuel) s hs Q
  -- A conflict is two pairs of the cache that share a query or an answer.
  --
  -- Until a conflict, the lazy game puts at least as much mass on each outcome as this game.
  have hdom := dominatedUntilBad_jointImpl dominatedUntilBad_overlayLazyOracle hfresh
  have hinv := preservesInv_jointImpl (F := F) preservesInv_overlayLazyOracle_relayed
    fun m => simulateQ_run_preservesInv _ _ preservesInv_programPermImpl_relayed
      (signFreshQ scheme x m fuel)
  have hbad := preservesInv_jointImpl (F := F) preservesInv_overlayLazyOracle_conflict
    fun m => simulateQ_run_preservesInv _ _ preservesInv_programPermImpl_conflict
      (signFreshQ scheme x m fuel)
  refine (hdom.prEvent_simulateQ_run_le_map_or_bad hinv hbad
    (runWithCheck scheme adversary (x • scheme.g)) ([], ([], [])) rfl
    fun z => signed z.2.1 z.1.1.1 = false ∧ z.1.2 = true ∧
      collisionOf scheme z.2.1 z.1.1.1 = none).trans ?_
  refine (prEvent_mono _ _
    (fun z => (ProgrammedWin scheme z ∧ ¬z.2.2.1.Conflict) ∨ z.2.2.1.Conflict)
    fun z hz => ?_).trans (prEvent_or_le _ _ _)
  by_cases hc : z.2.2.1.Conflict
  · exact Or.inr hc
  · exact Or.inl ⟨hz.resolve_right hc, hc⟩

end EthLib.Cryptography.Secp256k1.Security
