module

import EthLib.Cryptography.Proofs.BadOnBudget
public import EthLib.Cryptography.Proofs.Merkle.RandomOracle.Collision
public import EthLib.Cryptography.Proofs.RandomOracleWithCoins
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic

/-!
# Proofs: collisions of the hash beside the duplexing calls

In the ideal world, the hash and the duplexing calls are two independent random oracles.

That is the model of [Bellare, Rogaway, CCS 1993][ro], §2, "Oracles".

Two messages with one digest among the cached hashes are then as rare as for the hash alone.

[ro]: https://cseweb.ucsd.edu/~mihir/papers/ro.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal

variable {Msg Dg A : Type}

/-- **The birthday bound for the hash, beside the duplexing calls.**

A computation asks the hash at most `Q` times, and draws coins and makes duplexing calls freely.

It caches two messages with one digest with chance at most `Q · Q / |Dg|`.

It is looser than the standard `Q (Q - 1) / (2 |Dg|)`.

Both random oracles start with no answer. -/
theorem prEvent_hashCollision_le [DecidableEq Msg] [DecidableEq A] [SampleableType Dg]
    [SampleableType A] {α : Type} (X : OracleComp (DuplexRomSpec Msg Dg A) α) {Q : ℕ}
    (hX : IsQueryBoundP X (isDuplexHashQuery (Dg := Dg) · = true) Q) :
    Pr{let z ← (simulateQ (DuplexOracleSpec Msg Dg A).romImpl X).run ∅}[
        Merkle.RandomOracle.Collision z.2.fst] ≤
      Q * ((Q : ℝ≥0∞) / Nat.card Dg) := by
  classical
  -- A call other than a hash is a coin draw or a duplexing call.
  have hne {t : (DuplexRomSpec Msg Dg A).Domain} (ht : isDuplexHashQuery (Dg := Dg) t = false) :
      ∀ m, t ≠ .inr (.inl m) := by
    rintro m rfl
    simp [isDuplexHashQuery] at ht
  -- The hash part of the cache and the budget left add up to at most `Q`.
  refine prEvent_bad_le_of_isQueryBound (impl := (DuplexOracleSpec Msg Dg A).romImpl)
    (fun (b : ℕ) (c : (DuplexOracleSpec Msg Dg A).QueryCache) =>
      QueryCache.enncard c.fst + b ≤ Q)
    (fun c => Merkle.RandomOracle.Collision c.fst)
    (fun b : ℕ => b * ((Q : ℝ≥0∞) / Nat.card Dg)) ?_ ?_ hX (by simp)
    (by simp [Merkle.RandomOracle.Collision])
  · rintro t b c hq hinv - z hz -
    cases ht : isDuplexHashQuery (Dg := Dg) t
    -- A coin or a duplexing call keeps the hash part and the budget.
    · rw [fst_eq_of_mem_support_romImpl (hne ht) c hz]
      simpa [ht] using hinv
    · obtain ⟨m, rfl⟩ : ∃ m, t = .inr (.inl m) := by
        rcases t with _ | m | _ <;> simp_all [isDuplexHashQuery]
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt (by simpa [isDuplexHashQuery] using hq)
      -- A hash caches at most one more digest, and spends one query of the budget.
      have hz' : (z.1, z.2.fst) ∈ support (((Msg →ₒ Dg).randomOracle m).run c.fst) := by
        rw [← fst_randomOracle_inl (O := (A →ₒ A)) m c, support_map]
        exact ⟨z, hz, rfl⟩
      have hc := QueryImpl.withCaching_run_eq_cacheQuery _ hz'
      simp only at hc
      rw [hc]
      simp only [isDuplexHashQuery, ↓reduceIte, Nat.add_sub_cancel]
      refine (add_le_add (QueryCache.enncard_cacheQuery_le c.fst m z.1) le_rfl).trans ?_
      calc _ = c.fst.enncard + ((0 + b + 1 : ℕ) : ℝ≥0∞) := by
            push_cast
            ring
        _ ≤ Q := hinv
  · rintro t b c hq hinv hbad
    cases ht : isDuplexHashQuery (Dg := Dg) t
    -- A coin or a duplexing call keeps the hash part, so it makes no collision.
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
        hbad (fst_eq_of_mem_support_romImpl (hne ht) c hz ▸ h)]
      simp [ht]
    · obtain ⟨m, rfl⟩ : ∃ m, t = .inr (.inl m) := by
        rcases t with _ | m | _ <;> simp_all [isDuplexHashQuery]
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt (by simpa [isDuplexHashQuery] using hq)
      simp only [isDuplexHashQuery, ↓reduceIte, Nat.add_sub_cancel]
      -- A hash is charged `Q / |Dg|`, and the rest of the budget pays for the rest of the run.
      have hsplit : ((0 + b + 1 : ℕ) : ℝ≥0∞) * ((Q : ℝ≥0∞) / Nat.card Dg) =
          (Q : ℝ≥0∞) / Nat.card Dg + ((0 + b : ℕ) : ℝ≥0∞) * ((Q : ℝ≥0∞) / Nat.card Dg) := by
        push_cast
        ring
      rw [hsplit]
      gcongr
      -- Seen through the hash part of the cache, the query is a query of the hash alone.
      have hmap : Pr{let z ← ((DuplexOracleSpec Msg Dg A).romImpl (.inr (.inl m))).run c}[
          Merkle.RandomOracle.Collision z.2.fst] =
          Pr{let w ← ((Msg →ₒ Dg).randomOracle m).run c.fst}[
            Merkle.RandomOracle.Collision w.2] := by
        rw [← fst_randomOracle_inl (O := (A →ₒ A)) m c, prEvent_map]
        rfl
      rw [hmap]
      rcases hm : c.fst m with _ | d
      -- A fresh digest makes a collision only by hitting one of the at most `Q` cached digests.
      · rw [QueryImpl.withCaching_run_none _ hm, prEvent_map]
        refine (Merkle.RandomOracle.prEvent_collision_cacheQuery_le hbad hm).trans ?_
        gcongr
        exact le_trans le_self_add hinv
      -- A cached message keeps the cache.
      · rw [QueryImpl.withCaching_run_some _ hm]
        simp [hbad]

end EthLib.Cryptography.Sponge
