module

public import EthLib.Cryptography.Proofs.Vrf.SeedOutputRandomOracle
public import EthLib.Cryptography.Proofs.Vrf.SeedSecrets
public import EthLib.Cryptography.Proofs.RandomOracleTable
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Proofs: the root and the outputs of the tree of a seed with a random oracle

A computation of the oracle runs first, then the outputs of the tree of a seed at distinct indices.

The cache answers no output input that the outputs can read, and the computation queries none.

The outputs are then independent uniform values, independent of the value of the computation.

Computing the root from the empty cache is such a computation, as it queries no output input.

A theorem carries the case of the root over to a uniform permutation, and none to Keccak-f[1600].
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open OracleSpec OracleComp

/-- **The outputs of the tree of a seed are independent of a computation before them.**

A random oracle answers the computation, then the outputs at distinct indices.

The cache answers no output input that the outputs can read, and the computation queries none.

The pair then has the law of the computation alone, paired with independent uniform values. -/
theorem run_prod_seedOutputs_evalDistEq {α : Type} (oa : OracleComp HashSpec α) (seed : Seed)
    (indices : List UInt32) (cache : HashSpec.QueryCache) (distinct : indices.Nodup)
    -- The cache may hold answers at any other input, such as the secret, leaf and node inputs.
    --
    -- It holds none at the output input of each index with its cached secret.
    --
    -- At an index whose secret is not cached, it holds none at an output input with any secret.
    (fresh : ∀ i ∈ indices, ∀ s, (cache (secretInput seed i)).all (· = s) →
      cache (outputInput i s) = none)
    -- The computation may query any other input, such as the secret, leaf and node inputs.
    --
    -- It queries no output input at which the cache must hold no answer.
    (avoids : oa.AllQueriesSatisfy fun x => ∀ i ∈ indices, ∀ s,
      (cache (secretInput seed i)).all (· = s) → x ≠ outputInput i s) :
    ((simulateQ HashSpec.randomOracle (do
      let a ← oa
      let ys ← indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s)
      return (a, ys))).run' cache) =ᵈ do
      let a ← (simulateQ HashSpec.randomOracle oa).run' cache
      let ys ← indices.mapM fun _ => ($ᵗ Digest)
      return (a, ys) := by
  -- Both sides run the computation first, then continue from its value and the cache it leaves.
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, StateT.run'_eq, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  -- The run caches no output input that the computation avoids.
  have uncached := cache_eq_none_of_mem_support_run_randomOracle avoids (fun x outside => by
    simp only [not_forall, not_not, ne_eq] at outside
    obtain ⟨i, mem, s, held, rfl⟩ := outside
    exact fresh i mem s held) hz
  -- The run keeps every answer of the cache, the cached secrets among them.
  have kept := QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching _ oa hz
  calc
    _ = (Prod.mk z.1 <$> (simulateQ HashSpec.randomOracle (indices.mapM fun i => do
          let s ← oracleHash (secretInput seed i)
          oracleHash (outputInput i s))).run' z.2) := by
      simp [StateT.run'_eq]
    _ =ᵈ (Prod.mk z.1 <$> indices.mapM fun _ => ($ᵗ Digest)) := by
      refine (run_seedOutputs_evalDistEq seed indices z.2 distinct fun i mem s read => ?_).map _
      refine uncached _ fun avoid => avoid i mem s ?_ rfl
      -- A secret that the cache held is the secret that the outputs read.
      cases held : cache (secretInput seed i) with
      | none => rfl
      | some u => rwa [QueryCache.le_def.mp kept held] at read
    _ = _ := by simp [map_eq_bind_pure_comp]

/-- Events on a computation and on the outputs of a seed after it hold with the product chance.

A random oracle answers both, with the outputs at distinct indices.

The cache answers no output input that the outputs can read, and the computation queries none.

The second factor is the chance of its event for independent uniform values. -/
theorem prEvent_prod_seedOutputs_and {α : Type} (oa : OracleComp HashSpec α) (seed : Seed)
    (indices : List UInt32) (cache : HashSpec.QueryCache) (distinct : indices.Nodup)
    -- The cache may hold answers at any other input, such as the secret, leaf and node inputs.
    --
    -- It holds none at the output input of each index with its cached secret.
    --
    -- At an index whose secret is not cached, it holds none at an output input with any secret.
    (fresh : ∀ i ∈ indices, ∀ s, (cache (secretInput seed i)).all (· = s) →
      cache (outputInput i s) = none)
    -- The computation may query any other input, such as the secret, leaf and node inputs.
    --
    -- It queries no output input at which the cache must hold no answer.
    (avoids : oa.AllQueriesSatisfy fun x => ∀ i ∈ indices, ∀ s,
      (cache (secretInput seed i)).all (· = s) → x ≠ outputInput i s)
    (E : α → Prop) (F : List Digest → Prop) :
    Pr{let z ← (simulateQ HashSpec.randomOracle (do
      let a ← oa
      let ys ← indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s)
      return (a, ys))).run' cache}[E z.1 ∧ F z.2] =
      Pr{let a ← (simulateQ HashSpec.randomOracle oa).run' cache}[E a] *
        Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[F ys] := by
  rw [(run_prod_seedOutputs_evalDistEq oa seed indices cache distinct fresh avoids).prEvent_eq]
  simp

/-- Answering each hash call with Keccak-256 gives the published root of the tree of the seed. -/
theorem evalWithAnswerFn_rootOf_seed (seed : Seed) :
    evalWithAnswerFn (QueryImpl.ofFn hash)
      (rootOf oracleHash fun i => oracleHash (secretInput seed i)) = keyGen seed := by
  rw [← rootOf_secret]
  change simulateQ (QueryImpl.ofFn hash) (rootOf oracleHash _) = _
  -- Answering the calls passes through each bind of the tree, down to the leaves and the nodes.
  rw [rootOf, rootOf, Merkle.root, Merkle.root,
    Merkle.node_map (φ := fun {β} (x : OracleComp HashSpec β) =>
      (simulateQ (QueryImpl.ofFn hash) x : Id β)) (map_bind := fun _ _ => simulateQ_bind _ _ _)]
  congr 1

/-- **Events on the root of the tree of a seed and on its outputs hold with the product chance.**

From the empty cache, a random oracle computes the root, then the outputs at distinct indices.

The second factor is the chance of its event for independent uniform values. -/
theorem prEvent_rootOf_seedOutputs_and (seed : Seed) (indices : List UInt32)
    (distinct : indices.Nodup) (E : Digest → Prop) (F : List Digest → Prop) :
    Pr{let z ← (simulateQ HashSpec.randomOracle (do
      let r ← rootOf oracleHash fun i => oracleHash (secretInput seed i)
      let ys ← indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s)
      return (r, ys))).run' ∅}[E z.1 ∧ F z.2] =
      Pr{let r ← (simulateQ HashSpec.randomOracle
        (rootOf oracleHash fun i => oracleHash (secretInput seed i))).run' ∅}[E r] *
        Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[F ys] := by
  -- Computing the root queries no output input of those indices, with any secret.
  have rootAvoids : AllQueriesSatisfy
      (rootOf oracleHash fun i => oracleHash (secretInput seed i))
      fun x => ∀ i ∈ indices, ∀ s, x ≠ outputInput i s := by
    rw [rootOf, Merkle.root]
    refine Merkle.node_rec (nodeWith oracleHash)
      (fun {β} (x : OracleComp HashSpec β) => x.AllQueriesSatisfy fun y =>
        ∀ i ∈ indices, ∀ s, y ≠ outputInput i s)
      allQueriesSatisfy_bind _ (fun j => ?_) (fun _ _ _ => ?_) _
    -- A leaf hashes a secret input, then a leaf input.
    · simp [leafOf, oracleHash, secretInput_ne_outputInput, leafInput_ne_outputInput]
    -- A node hashes a node input.
    · simp [nodeWith, oracleHash, nodeInput_ne_outputInput]
  exact prEvent_prod_seedOutputs_and _ seed indices ∅ distinct (fun _ _ _ _ => rfl)
    (rootAvoids.mono fun _ avoid i mem s _ => avoid i mem s) E F

end EthLib.Cryptography.Vrf
