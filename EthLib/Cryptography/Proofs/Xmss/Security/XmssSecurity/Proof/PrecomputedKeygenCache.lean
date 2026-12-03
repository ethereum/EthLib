module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CacheReplayEval
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.IdealStatement
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Execution
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.LazyScheme
public import EthLib.Cryptography.Proofs.SupportBind
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.HashOracle

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity

theorem hashCacheOfLog_eq_finalCache_of_empty {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (result : (alpha × QueryLog HashSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ randomOracle computation.withQueryLog).run ∅)) :
    hashCacheOfLog result.1.2 = result.2 := by
  rw [hashCacheOfLog]
  exact (withQueryLog_finalCache_eq_extendHashCacheWithLog
    computation ∅ result hmem).symm

theorem withQueryLog_cache_projection {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (initialCache : QueryCache HashSpec) :
    Prod.map Prod.fst id <$>
        (simulateQ randomOracle computation.withQueryLog).run initialCache =
      (simulateQ randomOracle computation).run initialCache := by
  change (fun result : (alpha × QueryLog HashSpec) × QueryCache HashSpec =>
    (result.1.1, result.2)) <$>
      (simulateQ randomOracle computation.withQueryLog).run initialCache = _
  rw [← StateT.run_map, ← simulateQ_map,
    show Prod.fst <$> computation.withQueryLog = computation from
      loggingOracle.fst_map_run_simulateQ computation]

namespace Concrete

def materializePrecomputation (cache : QueryCache HashSpec)
    (secretKey : SecretKey) : SecretKey :=
  precomputedSecretKey secretKey.parameter secretKey.chainStart secretKey.topChainStart
    secretKey.topSigned cache

def materializeCachedKeyResult
    (result : (PublicKey × SecretKey) × QueryCache HashSpec) :
    (PublicKey × SecretKey) × QueryCache HashSpec :=
  ((result.1.1, materializePrecomputation result.2 result.1.2), result.2)

theorem precomputedKeygen_support_secretKey_uses_finalCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl precomputedKeygen).run ∅)) :
    keyResult.1.2 = materializePrecomputation keyResult.2 keyResult.1.2 := by
  -- Unfold key generation by its equation and bind on any computation, so it never runs.
  rw [precomputedKeygen.eq_def] at hmem
  obtain ⟨parameter, parameterCache, hparameter, hmem⟩ :=
    exists_eq_of_mem_support_simulateQ_bind _ _ _ _ hmem
  obtain ⟨secret, secretCache, hsecret, hmem⟩ :=
    exists_eq_of_mem_support_simulateQ_bind _ _ _ _ (hmem _ rfl)
  obtain ⟨topSecret, topSecretCache, htopSecret, hmem⟩ :=
    exists_eq_of_mem_support_simulateQ_bind _ _ _ _ (hmem _ rfl)
  obtain ⟨topBase, topBaseCache, htopBase, hmem⟩ :=
    exists_eq_of_mem_support_simulateQ_bind _ _ _ _ (hmem _ rfl)
  obtain ⟨treeResult, rootCache, hroot, hout⟩ :=
    exists_eq_of_mem_support_simulateQ_bind _ _ _ _ (hmem _ rfl)
  replace hout := hout _ rfl
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  subst keyResult
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq sampleSecret parameterCache (secret, secretCache) hsecret
  have h3 : topSecretCache = secretCache :=
    xmssRom_lift_probComp_cache_eq sampleTopSecret secretCache (topSecret, topSecretCache) htopSecret
  have h4 : topBaseCache = topSecretCache :=
    xmssRom_lift_probComp_cache_eq sampleTopBase topSecretCache (topBase, topBaseCache) htopBase
  have hcache0 : topBaseCache = ∅ := h4.trans (h3.trans (h2.trans h1))
  let honest : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
    honestKeygen parameter secret topSecret (fun key _ => pure (topBase key))
  rw [lift_hash_romImpl, hcache0] at hroot
  have hcache := hashCacheOfLog_eq_finalCache_of_empty honest (treeResult, rootCache) hroot
  simp only [materializePrecomputation, precomputedSecretKey]
  rw [hcache]

theorem evalDist_materialized_keygen_eq_precomputedKeygen :
    (materializeCachedKeyResult <$>
      (simulateQ romImpl keygen).run ∅) =ᵈ
      ((simulateQ romImpl precomputedKeygen).run ∅) := by
  rw [← erasePrecomputedKeygen_eq_keygen, simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]
  rw [map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure
    ((simulateQ romImpl precomputedKeygen).run ∅)]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro keyResult hmem
  apply EvalDistEq.of_eq
  apply congrArg pure

  simp only [materializeCachedKeyResult,
    erasePrecomputedKeyResult, erasePrecomputation]
  change ((keyResult.1.1,
    materializePrecomputation keyResult.2 keyResult.1.2), keyResult.2) = keyResult
  rw [← precomputedKeygen_support_secretKey_uses_finalCache keyResult hmem]

end Concrete

end XmssSecurity
