module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Scheme.Lemmas
import EthLib.Cryptography.Proofs.RandomOracleWithCoins
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# The lazy random oracle

This file defines the random oracle without query costs, with free uniform sampling beside it.

A lazy run of the oracle only adds answers to its cache.

Any fixed answer function that agrees with the final cache replays the run and gives its result.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Completeness

variable [Params]

/-- Uniform sampling and the lazy random oracle, with no query cost.

It is the shared random-oracle-model handler for the hash oracle beside the uniform coins. -/
-- The ascription pins the universe of `ProbComp`; the shared handler otherwise leaves it free.
noncomputable def romImpl :
    QueryImpl OracleWorld (StateT (QueryCache HashSpec) (ProbComp : Type → Type)) :=
  OracleSpec.romImpl HashSpec

omit [Params] in
theorem simulate_lift_hash {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ romImpl (liftM oa : OracleComp OracleWorld α) = simulateQ randomOracle oa :=
  QueryImpl.simulateQ_add_liftM_right _ _ oa

omit [Params] in
theorem run_lift_prob {α : Type} (oa : ProbComp α) (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM oa : OracleComp OracleWorld α)).run cache =
      (fun x => (x, cache)) <$> oa :=
  roSim.run_liftM _ oa cache

omit [Params] in
/-- A query to the lazy oracle records its answer and keeps every earlier answer. -/
theorem query_support_cached (input : HashInput) (cache : QueryCache HashSpec)
    (answer : HashOutput) (cache' : QueryCache HashSpec)
    (hmem : (answer, cache') ∈ support ((randomOracle (spec := HashSpec) input).run cache)) :
    cache ≤ cache' ∧ cache' input = some answer := by
  have h := EthLib.Cryptography.caches_of_mem_support_randomOracle_run input cache hmem
  exact ⟨h.1, h.2.1⟩

omit [Params] in
/-- An answer function that agrees with the final cache of a lazy run replays that run. -/
theorem replay_hash_support {α : Type} (oa : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (a : α) (cache' : QueryCache HashSpec)
    (hmem : (a, cache') ∈ support ((simulateQ randomOracle oa).run cache))
    (f : QueryImpl HashSpec Id) (hf : cache'.AgreesWithFn f) :
    cache ≤ cache' ∧ evalWithAnswerFn f oa = a :=
  ⟨QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching _ oa hmem,
    QueryCache.evalWithAnswerFn_eq_of_agreesWithFn hf oa <|
      QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching _ oa hmem⟩

omit [Params] in
/-- A run that only queries the hash never deletes or changes an earlier answer. -/
theorem hash_support_cache_le {α : Type} (oa : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (a : α) (cache' : QueryCache HashSpec)
    (hmem : (a, cache') ∈ support ((simulateQ randomOracle oa).run cache)) :
    cache ≤ cache' :=
  QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching _ oa hmem

end SphincsSecurity.Completeness
