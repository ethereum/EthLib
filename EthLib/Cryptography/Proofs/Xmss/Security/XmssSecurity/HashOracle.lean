module

public import EthLib.Cryptography.Proofs.Xmss.QueryBound
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.IdealStatement
public import VCVio.OracleComp.QueryTracking.CachingOracle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Proofs: the game's hash oracle

The query bound of the scheme's verifier in the game, and the cache of a logged random-oracle run.

`Ghost.IsAdvHash` marks the adversary's own hash queries, which its own-query budgets count.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- A computation of the hash, lifted to the game, keeps its bound on a class of queries. -/
theorem isQueryBoundP_liftM_hashSpec {p : OracleWorld.Domain → Prop} [DecidablePred p] {n : ℕ} :
    ∀ (oa : OracleComp HashSpec α), IsQueryBoundP oa (fun x => p (.inr x)) n →
      IsQueryBoundP (liftM oa : OracleComp OracleWorld α) p n := by
  intro oa h
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [liftM_bind]
    -- The lifted query costs one exactly in the class, and the rest is bounded by the induction.
    refine (isQueryBoundP_bind (n := if p (.inr t) then 1 else 0) ?_
      fun u _ => ih u (h.2 u)).mono ?_
    · exact (isQueryBoundP_query_iff (spec := OracleWorld) _ (.inr t) _).2 fun hp => by simp [hp]
    · split_ifs with hp
      · have := h.1.resolve_left (not_not_intro hp)
        omega
      · omega

/-- The scheme's verifier makes at most `172` queries of the game in any class. -/
theorem verify_isQueryBoundP (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature) :
    IsQueryBoundP (Concrete.scheme.verify publicKey leafIndex message signature) p 172 :=
  isQueryBoundP_liftM_hashSpec _ (EthLib.Cryptography.Xmss.isQueryBoundP_verifyWith
    (fun _ => (isQueryBoundP_map_iff _ _ _).2
      ((isQueryBoundP_query_iff (spec := HashSpec) _ _ 1).2 fun _ => Nat.one_pos)) _ _ _)

/-- A random-oracle query enters its answer into the cache. -/
theorem randomOracle_query_result_cache_eq_cacheQuery
    (input : HashInput) (initialCache middleCache : QueryCache HashSpec)
    (output : HashOutput)
    (hmem : (output, middleCache) ∈ support
      ((randomOracle (spec := HashSpec) input).run initialCache)) :
    middleCache = initialCache.cacheQuery input output := by
  cases hcached : initialCache input with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hcached, support_map,
        Set.mem_image] at hmem
      obtain ⟨sampled, _hsampled, heq⟩ := hmem
      cases heq
      rfl
  | some cached =>
      rw [QueryImpl.withCaching_run_some _ hcached, support_pure,
        Set.mem_singleton_iff] at hmem
      cases hmem
      apply QueryCache.ext
      intro candidate
      by_cases heq : candidate = input
      · subst candidate
        rw [QueryCache.cacheQuery_self, hcached]
      · rw [QueryCache.cacheQuery_of_ne _ _ heq]

/-- A logged random-oracle run ends with its log entered into its initial cache. -/
theorem withQueryLog_finalCache_eq_extendHashCacheWithLog {alpha : Type}
    (computation : OracleComp HashSpec alpha)
    (initialCache : QueryCache HashSpec)
    (result : (alpha × QueryLog HashSpec) × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ randomOracle computation.withQueryLog).run initialCache)) :
    result.2 = extendHashCacheWithLog initialCache result.1.2 := by
  induction computation using OracleComp.inductionOn generalizing
      initialCache result with
  | pure value =>
      simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hmem
      subst result
      rfl
  | query_bind input next ih =>
      change result ∈ support ((simulateQ randomOracle
        ((simulateQ loggingOracle
          (liftM (OracleSpec.query input) >>= next)).run)).run initialCache) at hmem
      rw [OracleComp.run_simulateQ_loggingOracle_query_bind,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
      rw [simulateQ_map, StateT.run_map, support_map] at hrest
      obtain ⟨continuationResult, hcontinuation, rfl⟩ := hrest
      rw [extendHashCacheWithLog]
      rw [← randomOracle_query_result_cache_eq_cacheQuery input initialCache
        middleCache output (by simpa only [simulateQ_spec_query] using hquery)]
      exact ih output middleCache continuationResult hcontinuation

end XmssSecurity

namespace XmssSecurity.Ghost

/-- A hash query of the adversary. -/
def IsAdvHash : (OracleWorld + SigningSpec).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

/-- Whether a query is a hash query of the adversary, decided classically. -/
noncomputable instance : DecidablePred IsAdvHash := Classical.decPred _

end XmssSecurity.Ghost
