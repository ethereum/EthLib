module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.MapLens
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import EthLib.Cryptography.Proofs.EvalDistEq

/-!
# Proofs: random oracles and uniform permutations read through bijections

Random oracles read through an injection of queries and bijections of answers are random oracles.

A uniform permutation conjugated by a bijection is a uniform permutation.

A transport of computations that keeps the cost of each call keeps a bound on the total cost.
-/

@[expose] public section

namespace EthLib.Cryptography

open OracleComp OracleSpec

/-! ## Random oracles -/

section RandomOracle

variable {ι ι' : Type} {hs : OracleSpec.{0, 0} ι} {hs' : OracleSpec.{0, 0} ι'}

/-- The calls to the random oracles `hs`, asked to `hs'` at `f t` and read back through `g t`. -/
def relabelLens (f : ι → ι') (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) :
    PFunctor.Lens (unifSpec + hs).toPFunctor (unifSpec + hs').toPFunctor where
  toFunA
    | .inl n => .inl n
    | .inr t => .inr (f t)
  toFunB
    | .inl _ => id
    | .inr t => g t

/-- A cache of the random oracles `hs'`, read as a cache of `hs` at `f t` and through `g t`. -/
def relabelCache (f : ι → ι') (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) (c : hs'.QueryCache) :
    hs.QueryCache :=
  QueryCache.ofFn fun t => (c (f t)).map (g t)

/-- The empty cache reads as the empty cache. -/
@[simp] theorem relabelCache_empty (f : ι → ι') (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) :
    relabelCache f g ∅ = ∅ := by
  ext t
  rfl

variable [DecidableEq ι] [DecidableEq ι'] [∀ t, SampleableType (hs.Range t)]
  [∀ t, SampleableType (hs'.Range t)]

/-- Reading caches back intertwines the random oracles `hs'` through the lens with `hs`. -/
private theorem relabelCache_intertwinesOn (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) :
    QueryImpl.IntertwinesOn (fun _ => True) (fun c => (pure (relabelCache f g c) : ProbComp _))
      (hs'.romImpl.comapLens (relabelLens f g)) hs.romImpl := by
  refine QueryImpl.IntertwinesOn.of_evalDistEq fun t c _ => ?_
  rcases t with n | t
  · simp only [QueryImpl.comapLens_apply, relabelLens, OracleSpec.romImpl,
      roSim.run_apply_inl, id_map, pure_bind, bind_pure_comp]
    exact EvalDistEq.rfl
  · have hread : ∀ u, relabelCache f g (c.cacheQuery (f t) u) =
        (relabelCache f g c).cacheQuery t (g t u) := by
      intro u
      ext t'
      by_cases ht : t' = t
      · subst ht
        simp [relabelCache]
      · simp [relabelCache, ht, hf.ne ht]
    simp only [QueryImpl.comapLens_apply, relabelLens, OracleSpec.romImpl, StateT.run_map,
      pure_bind, bind_pure_comp, QueryImpl.add_apply_inr, randomOracle.run_eq]
    have hrc : (relabelCache f g c).toFn t = (c.toFn (f t)).map (g t) := rfl
    rw [hrc]
    cases hc : c.toFn (f t) with
    | some u =>
      simp only [Option.map_some, map_pure, pure_bind]
      exact EvalDistEq.rfl
    | none =>
      have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective (g t).bijective
      simpa [hread, Functor.map_map] using
        hu.map_congr fun a => (a, (relabelCache f g c).cacheQuery t a)

/-- **Random oracles read through an injection and bijections are random oracles**, with caches.

From any cache, the run with its cache read back has the law of the run from the read cache. -/
theorem romImpl_mapLens_relabel_run_evalDistEq (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β)
    (c : hs'.QueryCache) :
    (fun z => (z.1, relabelCache f g z.2)) <$>
        (simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run c =ᵈ
      (simulateQ hs.romImpl oa).run (relabelCache f g c) := by
  let : MeasurableSpace (β × hs.QueryCache) := ⊤
  have h := (relabelCache_intertwinesOn f hf g).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) oa c trivial fun b s => (pure (b, s) : ProbComp _)
  simp only [pure_bind, map_pure, bind_pure_comp, Prod.mk.eta, bind_pure] at h
  rw [OracleComp.simulateQ_mapLens]
  exact EvalDistEq.of_evalDist_eq h

/-- Each run from a cache, its cache read back, is a run from the read cache. -/
theorem mem_support_romImpl_mapLens_relabel (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β)
    (c : hs'.QueryCache) {z : β × hs'.QueryCache}
    (hz : z ∈ support ((simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run c)) :
    (z.1, relabelCache f g z.2) ∈ support ((simulateQ hs.romImpl oa).run (relabelCache f g c)) := by
  rw [← OracleComp.support_eq_of_evalDistEq (romImpl_mapLens_relabel_run_evalDistEq f hf g oa c),
    support_map]
  exact ⟨z, hz, rfl⟩

/-- **Random oracles read through an injection and bijections are random oracles**, in law. -/
theorem romImpl_mapLens_relabel_evalDistEq (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run' ∅ =ᵈ
      (simulateQ hs.romImpl oa).run' ∅ := by
  -- From the empty cache, the read cache is empty, and both runs forget the cache.
  have h := (romImpl_mapLens_relabel_run_evalDistEq f hf g oa ∅).map_congr Prod.fst
  rw [relabelCache_empty, Functor.map_map] at h
  simpa only [StateT.run'_eq] using h

end RandomOracle

/-! ## Uniform permutations -/

/-- **A uniform permutation conjugated by a bijection is uniform.** -/
theorem uniformPerm_permCongr_bind_evalDistEq {A A' β : Type} [FinEnum A] [FinEnum A']
    (e : A ≃ A') (k : Equiv.Perm A' → ProbComp β) :
    ($ᵗ (Equiv.Perm A) >>= fun π => k (e.permCongr π)) =ᵈ ($ᵗ (Equiv.Perm A') >>= k) := by
  have hmap := SampleableType.map_uniformSample_evalDistEq_of_bijective (e.permCongr).bijective
  rw [← bind_map_left]
  exact hmap.bind_left k

/-! ## Costs -/

/-- A transport of computations that keeps the cost of each call keeps a cost bound. -/
theorem isQueryBound_mapLens_of_cost {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (l : PFunctor.Lens spec'.toPFunctor spec.toPFunctor) {cost : ι → ℕ} {cost' : ι' → ℕ}
    (hl : ∀ t, cost (l.toFunA t) = cost' t) {α : Type} {oa : OracleComp spec' α} {N : ℕ}
    (h : IsQueryBound oa N (fun t n => cost' t ≤ n) fun t n => n - cost' t) :
    IsQueryBound (oa.mapLens l) N (fun t n => cost t ≤ n) fun t n => n - cost t :=
  IsQueryBound.mapLens l (by simpa only [hl] using h)

end EthLib.Cryptography
