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

end OracleComp

namespace OracleSpec.QueryCache

variable {ι : Type} {spec : OracleSpec ι}

/-- The answers that a run from `cache` can get at `input`: the cached one, or any if none is. -/
def CachedAnswer (cache : QueryCache spec) (input : ι) : Set (spec.Range input) :=
  {value | ∀ output, cache input = some output → value = output}

variable {cache : QueryCache spec}

/-- A computation that the cache resolves reaches only cached inputs under the cached answers.

Those inputs also satisfy any property of all its queries. -/
theorem Resolves.allPathsSatisfy_of_allQueriesSatisfy {α : Type}
    {computation : OracleComp spec α} {result : α}
    (h : Resolves cache computation result) {queryPred : ι → Prop}
    (hall : computation.AllQueriesSatisfy queryPred) :
    OracleComp.allPathsSatisfy (fun input => queryPred input ∧ cache input ≠ none) (fun _ => True)
      (CachedAnswer cache) computation := by
  have both : OracleComp.allPathsSatisfy (fun t => queryPred t ∧ cache t ≠ none)
      (fun x => True ∧ x = result) (CachedAnswer cache) computation :=
    allPathsSatisfy_and.mpr
      ⟨OracleComp.allPathsSatisfy_of_allQueriesSatisfy queryPred (CachedAnswer cache) hall,
        h.allPathsSatisfy⟩
  exact allPathsSatisfy_mono (fun _ hq => hq) (fun _ _ => trivial) (fun _ => le_rfl) both

end OracleSpec.QueryCache
