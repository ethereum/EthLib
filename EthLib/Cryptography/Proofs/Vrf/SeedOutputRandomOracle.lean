module

public import EthLib.Cryptography.Proofs.Vrf.Oracle
public import EthLib.Cryptography.Proofs.EvalDistEq
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import EthLib.Cryptography.Proofs.Vrf.KeyGen

/-!
# Proofs: the outputs of the tree of a seed with a cached random oracle

Key generation derives secret `i` as the hash of a prefix, the seed and `i`.

The oracle answers that hash, then the hash of the output input of `i` with that secret.

The seed and distinct indices are fixed, and the cache may hold answers at the secret inputs.

If it holds none at their output inputs, the outputs are independent uniform values.

A theorem carries the empty cache over to a uniform permutation, and none to Keccak-f[1600].
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open OracleSpec OracleComp

/-- Answering each hash call with Keccak-256 gives the outputs of the tree of the seed. -/
theorem evalWithAnswerFn_seedOutputs (seed : Seed) (indices : List UInt32) :
    evalWithAnswerFn (QueryImpl.ofFn hash)
      (indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s)) =
      indices.map (evaluate seed) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mapM_cons, List.map_cons, ← ih]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, oracleHash,
      evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, evaluate, secret, outputHash]

/-- **The outputs of the tree of a seed at distinct indices are independent uniform values.**

A random oracle answers the hash of each secret and of each output.

The seed and the indices are fixed before the oracle answers their output inputs. -/
theorem run_seedOutputs_evalDistEq (seed : Seed) (indices : List UInt32)
    (cache : HashSpec.QueryCache) (distinct : indices.Nodup)
    -- The cache may hold answers at secret, leaf and node inputs, such as those of the tree.
    --
    -- It holds none at the output input of each index with its cached secret.
    --
    -- At an index whose secret is not cached, it holds none at an output input with any secret.
    (fresh : ∀ i ∈ indices, ∀ s, (cache (secretInput seed i)).all (· = s) →
      cache (outputInput i s) = none) :
    ((simulateQ HashSpec.randomOracle
      (indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s))).run' cache) =ᵈ
      indices.mapM fun _ => ($ᵗ Digest) := by
  induction indices generalizing cache with
  | nil => exact EvalDistEq.of_eq (by simp [StateT.run'_eq])
  | cons i rest ih =>
    rw [List.nodup_cons] at distinct
    have there : ∀ j ∈ rest, ∀ s, (cache (secretInput seed j)).all (· = s) →
        cache (outputInput j s) = none :=
      fun j hj => fresh j (List.mem_cons_of_mem i hj)
    -- An answer cached at an input that no later secret or output input equals keeps them as is.
    have keep (c : HashSpec.QueryCache) (t : ByteArray) (u : Digest)
        (secretApart : ∀ j ∈ rest, secretInput seed j ≠ t)
        (outputApart : ∀ j ∈ rest, ∀ s, outputInput j s ≠ t)
        (unanswered : ∀ j ∈ rest, ∀ s, (c (secretInput seed j)).all (· = s) →
          c (outputInput j s) = none) :
        ∀ j ∈ rest, ∀ s, ((c.cacheQuery t u) (secretInput seed j)).all (· = s) →
          (c.cacheQuery t u) (outputInput j s) = none := fun j hj s => by
      rw [QueryCache.cacheQuery_of_ne _ _ (secretApart j hj),
        QueryCache.cacheQuery_of_ne _ _ (outputApart j hj s)]
      exact unanswered j hj s
    -- A later index differs from the first, so its secret input differs too.
    have secretOfSecret : ∀ j ∈ rest, secretInput seed j ≠ secretInput seed i :=
      fun j hj h => distinct.1 ((secretInput_inj.mp h).2 ▸ hj)
    -- A secret input is never an output input.
    have outputOfSecret : ∀ j ∈ rest, ∀ s, outputInput j s ≠ secretInput seed i :=
      fun j _ s h => secretInput_ne_outputInput seed i j s h.symm
    have secretOfOutput (u : Digest) : ∀ j ∈ rest, secretInput seed j ≠ outputInput i u :=
      fun j _ => secretInput_ne_outputInput seed j i u
    -- A later index differs from the first, so its output inputs differ too.
    have outputOfOutput (u : Digest) : ∀ j ∈ rest, ∀ s, outputInput j s ≠ outputInput i u :=
      fun j hj _ h => distinct.1 ((outputInput_inj.mp h).1 ▸ hj)
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, oracleHash, simulateQ_spec_query,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, randomOracle.run_eq]
    cases hc : cache (secretInput seed i) with
    | some u =>
      have here : cache (outputInput i u) = none :=
        fresh i List.mem_cons_self u (by simp [hc])
      calc
        _ = ($ᵗ Digest >>= fun y => List.cons y <$>
            (simulateQ HashSpec.randomOracle (rest.mapM fun i => do
              let s ← oracleHash (secretInput seed i)
              oracleHash (outputInput i s))).run' (cache.cacheQuery (outputInput i u) y)) := by
          simp [here, StateT.run'_eq, oracleHash]
        _ =ᵈ ($ᵗ Digest >>= fun y => List.cons y <$> rest.mapM fun _ => ($ᵗ Digest)) :=
          EvalDistEq.bind_right _ fun y =>
            (ih _ distinct.2
              (keep _ _ y (secretOfOutput u) (outputOfOutput u) there)).map _
        _ = _ := by simp [map_eq_bind_pure_comp]
    | none =>
      -- Caching a fresh secret leaves the output input of that secret unanswered.
      have after (s : Digest) :
          (cache.cacheQuery (secretInput seed i) s) (outputInput i s) = none := by
        rw [QueryCache.cacheQuery_of_ne _ _ fun h => secretInput_ne_outputInput seed i i s h.symm,
          fresh i List.mem_cons_self s (by simp [hc])]
      calc
        _ = ($ᵗ Digest >>= fun s => $ᵗ Digest >>= fun y => List.cons y <$>
            (simulateQ HashSpec.randomOracle (rest.mapM fun i => do
              let s ← oracleHash (secretInput seed i)
              oracleHash (outputInput i s))).run'
                ((cache.cacheQuery (secretInput seed i) s).cacheQuery (outputInput i s) y)) := by
          simp [after, StateT.run'_eq, oracleHash]
        _ =ᵈ ($ᵗ Digest >>= fun _ => $ᵗ Digest >>= fun y =>
            List.cons y <$> rest.mapM fun _ => ($ᵗ Digest)) :=
          EvalDistEq.bind_right _ fun s => EvalDistEq.bind_right _ fun y =>
            (ih _ distinct.2 (keep _ _ y (secretOfOutput s) (outputOfOutput s)
              (keep _ _ s secretOfSecret outputOfSecret there))).map _
        -- Nothing after the draw of the secret reads it, so that draw drops.
        _ =ᵈ ($ᵗ Digest >>= fun y => List.cons y <$> rest.mapM fun _ => ($ᵗ Digest)) :=
          EvalDistEq.bind_const _ _
        _ = _ := by simp [map_eq_bind_pure_comp]

end EthLib.Cryptography.Vrf
