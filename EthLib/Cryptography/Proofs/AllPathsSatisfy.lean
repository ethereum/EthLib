module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial.ReplayEq
public import VCVio.OracleComp.Traversal

/-!
# Proofs: the queries that a run reaches under constrained answers, and from a known cache

A run from a cache gets the cached answer at each input that the cache holds.

The queries past any other answer at such an input are never made.

When the cache resolves a computation, every query reached this way is cached.
-/

@[expose] public section

open OracleComp OracleSpec

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι}
variable (queryPred : ι → Prop) (possible : (input : ι) → Set (spec.Range input))

/-- Every query reached by a bind satisfies the property when those of its parts do. -/
theorem allPathsSatisfy_bind {α β : Type} {first : OracleComp spec α}
    {next : α → OracleComp spec β}
    (hfirst : allPathsSatisfy queryPred (fun _ => True) possible first)
    (hnext : ∀ value, allPathsSatisfy queryPred (fun _ => True) possible (next value)) :
    allPathsSatisfy queryPred (fun _ => True) possible (first >>= next) := by
  induction first using OracleComp.inductionOn with
  | pure value => simpa only [pure_bind] using hnext value
  | query_bind input rest ih =>
      rw [bind_assoc]
      obtain ⟨hin, hrest⟩ := (allPathsSatisfy_query_bind input rest).1 hfirst
      exact (allPathsSatisfy_query_bind input _).2 ⟨hin, fun value hv => ih value (hrest value hv)⟩

/-- A run whose every query satisfies the property satisfies it on every path. -/
theorem allPathsSatisfy_of_allQueriesSatisfy {α : Type} {computation : OracleComp spec α}
    (h : computation.AllQueriesSatisfy queryPred) :
    allPathsSatisfy queryPred (fun _ => True) possible computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at h
      exact (allPathsSatisfy_query_bind input next).2 ⟨h.1, fun value _ => ih value (h.2 value)⟩

/-- A weaker property holds on every path where a stronger one does. -/
theorem allPathsSatisfy_mono {α : Type} {computation : OracleComp spec α} {weaker : ι → Prop}
    (himp : ∀ input, queryPred input → weaker input)
    (h : allPathsSatisfy queryPred (fun _ => True) possible computation) :
    allPathsSatisfy weaker (fun _ => True) possible computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      obtain ⟨hin, hrest⟩ := (allPathsSatisfy_query_bind input next).1 h
      exact (allPathsSatisfy_query_bind input next).2
        ⟨himp input hin, fun value hv => ih value (hrest value hv)⟩

end OracleComp

namespace OracleSpec.QueryCache

variable {ι : Type} {spec : OracleSpec ι}

/-- The answers that a run from `cache` can get at `input`: the cached one, or any if none is. -/
def CachedAnswer (cache : QueryCache spec) (input : ι) : Set (spec.Range input) :=
  {value | ∀ output, cache input = some output → value = output}

variable {cache : QueryCache spec}

/-- A cache resolves a query, then a continuation, exactly when it holds the answer and the rest. -/
theorem Resolves.query_bind_iff {α : Type} (input : ι)
    (next : spec.Range input → OracleComp spec α) (result : α) :
    Resolves cache (liftM (spec.query input) >>= next) result ↔
      ∃ output, cache input = some output ∧ Resolves cache (next output) result := by
  unfold QueryCache.Resolves
  rw [simulateQ_bind, simulateQ_spec_query, QueryCache.toPartialImpl_apply]
  exact Option.bind_eq_some_iff

/-- A computation that the cache resolves reaches only cached inputs under the cached answers.

Those inputs also satisfy any property of all its queries. -/
theorem Resolves.allPathsSatisfy {α : Type} {computation : OracleComp spec α} {result : α}
    (h : Resolves cache computation result) {queryPred : ι → Prop}
    (hall : computation.AllQueriesSatisfy queryPred) :
    allPathsSatisfy (fun input => queryPred input ∧ cache input ≠ none) (fun _ => True)
      (CachedAnswer cache) computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hall
      obtain ⟨output, hout, hnext⟩ := (Resolves.query_bind_iff input next result).1 h
      refine (allPathsSatisfy_query_bind input next).2
        ⟨⟨hall.1, by rw [hout]; exact Option.some_ne_none _⟩, fun value hv => ?_⟩
      rw [hv output hout]
      exact ih output hnext (hall.2 output)

end OracleSpec.QueryCache
