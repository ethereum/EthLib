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

variable [DecidableEq ι] [DecidableEq ι'] [∀ t, SampleableType (hs.Range t)]
  [∀ t, SampleableType (hs'.Range t)]

/-- **Random oracles read through an injection and bijections are random oracles**, in law. -/
theorem romImpl_mapLens_relabel_evalDistEq (f : ι → ι') (hf : Function.Injective f)
    (g : ∀ t, hs'.Range (f t) ≃ hs.Range t) {β : Type} (oa : OracleComp (unifSpec + hs) β) :
    (simulateQ hs'.romImpl (oa.mapLens (relabelLens f g))).run' ∅ =ᵈ
      (simulateQ hs.romImpl oa).run' ∅ := by
  -- A cache of `hs'` is read as a cache of `hs`.
  let read : hs'.QueryCache → hs.QueryCache := fun c => QueryCache.ofFn fun t => (c (f t)).map (g t)
  have hstep : QueryImpl.IntertwinesOn (fun _ => True) (fun c => (pure (read c) : ProbComp _))
      (hs'.romImpl.comapLens (relabelLens f g)) hs.romImpl := by
    refine QueryImpl.IntertwinesOn.of_evalDistEq fun t c _ => ?_
    rcases t with n | t
    · simp only [QueryImpl.comapLens_apply, relabelLens, OracleSpec.romImpl,
        roSim.run_apply_inl, id_map, pure_bind, bind_pure_comp]
      exact EvalDistEq.rfl
    · have hread : ∀ u, read (c.cacheQuery (f t) u) = (read c).cacheQuery t (g t u) := by
        intro u
        ext t'
        by_cases ht : t' = t
        · subst ht
          simp [read]
        · simp [read, ht, hf.ne ht]
      simp only [QueryImpl.comapLens_apply, relabelLens, OracleSpec.romImpl, StateT.run_map,
        pure_bind, bind_pure_comp, QueryImpl.add_apply_inr, randomOracle.run_eq]
      have hrc : (read c).toFn t = (c.toFn (f t)).map (g t) := rfl
      rw [hrc]
      cases hc : c.toFn (f t) with
      | some u =>
        simp only [Option.map_some, map_pure, pure_bind]
        exact EvalDistEq.rfl
      | none =>
        have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective (g t).bijective
        simpa [hread, Functor.map_map] using hu.map_congr fun a => (a, (read c).cacheQuery t a)
  let : MeasurableSpace β := ⊤
  have h := hstep.evalDist_simulateQ_run (fun _ _ _ _ _ => trivial) oa ∅ trivial
    (fun b _ => (pure b : ProbComp β))
  have hempty : read ∅ = ∅ := by
    ext t
    rfl
  simp only [pure_bind, map_pure, bind_pure_comp, hempty, ← StateT.run'_eq] at h
  rw [OracleComp.simulateQ_mapLens]
  exact EvalDistEq.of_evalDist_eq h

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
