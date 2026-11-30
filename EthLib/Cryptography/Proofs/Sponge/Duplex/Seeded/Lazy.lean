module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Basic
public import EthLib.Cryptography.Proofs.ProjectionInLaw

/-!
# Proofs: with lazy challenges, the simulator is the random function

A programmed answer uses a challenge that no earlier answer used, so that challenge is fresh.

A fresh challenge and a uniform rest make a uniform state.

So the simulator, with the challenges drawn lazily, answers as the random function does.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge.SeededDuplex

open OracleComp OracleSpec

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-- The cache of the duplexing calls that a simulator state shows: its recorded answers. -/
def SeedState.callCache (s : SeedState Dg St Root n) : (St →ₒ St).QueryCache :=
  QueryCache.ofFn s.answer

/-- The cache of both random oracles that the lazy world shows. -/
def lazyView (z : SeedState Dg St Root n × SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z) :
    (DuplexOracleSpec Msg Dg St).QueryCache :=
  QueryCache.addEquiv _ _ (z.2.1, z.1.callCache)

/-- The lazy world: the simulator, with the hash and the challenges both drawn lazily. -/
noncomputable def lazyImpl :
    QueryImpl (DuplexRomSpec Msg Dg St)
      (StateT (SeedState Dg St Root n × SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z)
        ProbComp) :=
  ((SecretEncoding.idealImpl (Msg →ₒ Dg) (Root × Fin n) Z).mapStateTBase D.seedSim).flattenStateT

/-- Every challenge drawn so far is programmed into an answer. -/
def DrawnUsed
    (z : SeedState Dg St Root n × SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z) : Prop :=
  ∀ rj, z.2.2 rj ≠ none → rj ∈ z.1.used

/-- The recorded answers after a fresh answer: the old ones and the new one. -/
theorem callCache_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).callCache = s.callCache.cacheQuery x y := by
  refine QueryCache.ext fun x' => ?_
  by_cases h : x' = x
  · subst h
    simp [SeedState.callCache, SeedState.answer, SeedState.record]
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    simp only [SeedState.callCache, SeedState.answer, SeedState.record, QueryCache.ofFn_apply]
    rw [List.find?_cons_of_neg (by simpa [eq_comm] using h)]

/-- The challenges programmed after a fresh answer: the new one, then the old ones. -/
@[simp]
theorem used_record (s : SeedState Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).used = lbl.toList ++ s.used := by
  cases lbl <;> simp [SeedState.used, SeedState.record]

/-- A uniform challenge and a uniform rest make a uniform state. -/
theorem uniform_build :
    (do let z ← ($ᵗ Z : ProbComp Z); let w ← ($ᵗ W : ProbComp W); pure (D.build (z, w))) =ᵈ
      ($ᵗ St : ProbComp St) :=
  SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := fun z w => D.build (z, w))
    (by simpa [Function.uncurry_def] using D.build.bijective)

/-- When every drawn challenge is programmed, a fresh answer is uniform and keeps the hash cache. -/
theorem freshAnswer_run (s : SeedState Dg St Root n) (x : St)
    (C : (Msg →ₒ Dg).QueryCache) (T : (Root × Fin n →ₒ Z).QueryCache)
    (hT : ∀ rj, T rj ≠ none → rj ∈ s.used) :
    (fun z => (z.1.1, z.2.1)) <$>
        (simulateQ (SecretEncoding.idealImpl (Msg →ₒ Dg) (Root × Fin n) Z)
          (D.freshAnswer s x)).run (C, T) =ᵈ
      (fun y => (y, C)) <$> ($ᵗ St : ProbComp St) := by
  unfold freshAnswer
  split
  · next _ r j _ =>
    split_ifs with hu
    · simp [simulateQ_map, SecretEncoding.run_simulateQ_idealImpl_liftM, Functor.map_map]
    · have hc : T (r, j) = none := by
        by_contra h
        exact hu (hT _ h)
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        SecretEncoding.run_simulateQ_idealImpl_liftM]
      rw [challengeQuery, simulateQ_spec_query, SecretEncoding.idealImpl_run_derive_none hc]
      simp only [map_bind, bind_map_left, map_pure]
      have := (uniform_build D).map (fun y => (y, C))
      simpa [map_bind] using this
  · simp [simulateQ_map, SecretEncoding.run_simulateQ_idealImpl_liftM, Functor.map_map]

/-- A fresh answer in the lazy world draws at most the challenge it programs. -/
theorem freshAnswer_drawn (s : SeedState Dg St Root n) (x : St)
    (C : (Msg →ₒ Dg).QueryCache) (T : (Root × Fin n →ₒ Z).QueryCache) {z}
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (Msg →ₒ Dg) (Root × Fin n) Z)
      (D.freshAnswer s x)).run (C, T))) (rj : Root × Fin n) (h : z.2.2 rj ≠ none) :
    T rj ≠ none ∨ z.1.2 = some rj := by
  unfold freshAnswer at hz
  split at hz
  · next _ r j _ =>
    split_ifs at hz
    · simp [simulateQ_map, SecretEncoding.run_simulateQ_idealImpl_liftM] at hz
      obtain ⟨y, rfl⟩ := hz
      exact Or.inl h
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        SecretEncoding.run_simulateQ_idealImpl_liftM, mem_support_bind_iff, support_map,
        Set.mem_image, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, hv, _, ⟨w, -, rfl⟩, rfl⟩ := hz
      rw [challengeQuery, simulateQ_spec_query] at hv
      by_cases he : rj = (r, j)
      · exact Or.inr (by simp [he])
      · left
        rcases hT : T (r, j) with _ | u
        · rw [SecretEncoding.idealImpl_run_derive_none hT] at hv
          simp only [support_map, Set.mem_image] at hv
          obtain ⟨u, -, rfl⟩ := hv
          simpa [QueryCache.cacheQuery_of_ne _ _ he] using h
        · rw [SecretEncoding.idealImpl_run_derive_some hT] at hv
          simp only [support_pure, Set.mem_singleton_iff] at hv
          subst hv
          exact h
  · simp [simulateQ_map, SecretEncoding.run_simulateQ_idealImpl_liftM] at hz
    obtain ⟨y, rfl⟩ := hz
    exact Or.inl h

/-- A step of the lazy world keeps every drawn challenge programmed. -/
theorem drawnUsed_step (t : (DuplexRomSpec Msg Dg St).Domain)
    (z : SeedState Dg St Root n × SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z)
    (h : DrawnUsed z) : ∀ w ∈ support ((D.lazyImpl t).run z), DrawnUsed w.2 := by
  obtain ⟨s, C, T⟩ := z
  intro w hw rj hrj
  rw [lazyImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  rcases t with k | m | x
  · simp [seedSim, SecretEncoding.run_simulateQ_idealImpl_liftM] at hv
    obtain ⟨y, rfl⟩ := hv
    exact h rj hrj
  · simp only [seedSim, StateT.run_mk, simulateQ_bind, simulateQ_pure, hashQuery,
      simulateQ_spec_query, StateT.run_bind, StateT.run_pure, SecretEncoding.idealImpl,
      support_bind, support_map, Set.mem_iUnion, Set.mem_image, support_pure,
      Set.mem_singleton_iff] at hv
    obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := hv
    split_ifs <;> exact h rj hrj
  · rcases ha : s.answer x with _ | y
    · simp only [seedSim, StateT.run_mk, ha, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨a, ha', rfl⟩ := hv
      simp only [used_record]
      rcases D.freshAnswer_drawn s x C T ha' rj hrj with h1 | h1
      · exact List.mem_append_right _ (h rj h1)
      · simp [h1]
    · simp only [seedSim, StateT.run_mk, ha, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hv
      subst hv
      exact h rj hrj

/-- With every drawn challenge programmed, a lazy step has the law of both random oracles. -/
theorem lazyView_step (t : (DuplexRomSpec Msg Dg St).Domain)
    (z : SeedState Dg St Root n × SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z)
    (h : DrawnUsed z) :
    Prod.map id lazyView <$> (D.lazyImpl t).run z =ᵈ
      ((DuplexOracleSpec Msg Dg St).romImpl t).run (lazyView z) := by
  obtain ⟨s, C, T⟩ := z
  rw [lazyImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map]
  rcases t with k | m | x
  · simp [seedSim, SecretEncoding.run_simulateQ_idealImpl_liftM, unifFwdImpl, Functor.map_map]
  · simp only [seedSim, StateT.run_mk, simulateQ_bind, simulateQ_pure, hashQuery,
      simulateQ_spec_query, StateT.run_bind, StateT.run_pure, SecretEncoding.idealImpl,
      romImpl_apply_inr, randomOracle.run_eq]
    rcases hC : C m with _ | d
    · simp only [hC, lazyView, QueryCache.addEquiv_apply_inl, map_bind, map_pure, bind_assoc,
        pure_bind]
      refine EvalDistEq.of_eq (bind_congr fun u => ?_)
      rw [← QueryCache.addEquiv_cacheQuery_inl]
      split_ifs <;> rfl
    · simp only [hC, lazyView, QueryCache.addEquiv_apply_inl, map_pure]
      split_ifs <;> rfl
  · have hx : (QueryCache.addEquiv _ _ (C, s.callCache) : (DuplexOracleSpec Msg Dg St).QueryCache)
        (.inr x) = s.answer x := rfl
    simp only [seedSim, StateT.run_mk, romImpl_apply_inr, randomOracle.run_eq]
    rcases ha : s.answer x with _ | y
    · simp only [lazyView, hx, ha, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, map_bind, map_pure, Prod.map_apply, id_eq, callCache_record,
        ← QueryCache.addEquiv_cacheQuery_inr]
      have key := (D.freshAnswer_run s x C T h).map
        fun p => (p.1, QueryCache.addEquiv (Msg →ₒ Dg) (St →ₒ St)
          (p.2, s.callCache.cacheQuery x p.1))
      simp only [Functor.map_map] at key
      rw [← bind_pure_comp] at key
      simpa [map_eq_bind_pure_comp] using key
    · simp [lazyView, hx, ha]

/-- **The simulator with lazy challenges is the random function.**

Answer the duplexing calls by the simulator, and draw the challenges lazily.

The run then has the law of the run with both random oracles. -/
theorem run'_seedSim_evalDistEq {α : Type} (X : OracleComp (DuplexRomSpec Msg Dg St) α) :
    (simulateQ (SecretEncoding.idealImpl (Msg →ₒ Dg) (Root × Fin n) Z)
        ((simulateQ D.seedSim X).run' SeedState.init)).run' (∅, ∅) =ᵈ duplexRomRun X := by
  have h0 : lazyView ((SeedState.init : SeedState Dg St Root n),
      ((∅, ∅) : SecretEncoding.SplitCache (Msg →ₒ Dg) (Root × Fin n) Z)) = ∅ := by
    refine QueryCache.ext fun t => ?_
    rcases t with m | x <;> rfl
  refine (EvalDistEq.of_eq ?_).trans (h0 ▸ run'_simulateQ_evalDistEq_of_inv D.lazyImpl _
    DrawnUsed lazyView D.drawnUsed_step D.lazyView_step X _ fun _ h => absurd rfl h)
  rw [lazyImpl, simulateQ_flattenStateT_run', QueryImpl.simulateQ_mapStateTBase_run']
  rfl

end EthLib.Cryptography.Sponge.SeededDuplex
