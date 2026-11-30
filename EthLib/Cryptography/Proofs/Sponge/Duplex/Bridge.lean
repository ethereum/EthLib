module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic
public import EthLib.Cryptography.Proofs.Sponge.Indifferentiability

/-!
# Proofs: duplexing calls as permutation queries, and a simulator that draws from their oracle

A duplexing call of a game is a forward query of the permutation, so the sponge worlds apply.

In the ideal world, the simulator may draw its new answers from the oracle of duplexing calls.

That oracle is asked only at new states, so the two simulators have one law.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Duplex

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

variable {Dg E C Msg : Type}

/-! ## Duplexing calls as forward queries -/

/-- A duplexing call as a forward query of the permutation, and every other call as itself. -/
def toOne {A : Type} : QueryImpl (DuplexGameSpec A Msg Dg) (OracleComp (GameSpec A Msg Dg))
  | .inl t => liftM ((GameSpec A Msg Dg).query t)
  | .inr x => liftM ((GameSpec A Msg Dg).query (.inl (.inr (.inl x))))

/-- The real world answers a duplexing call as the forward query. -/
theorem realImpl_comp_toOne {A : Type} (H : (A → A) → Msg → Dg) (π : Equiv.Perm A) :
    realImpl H π ∘ₛ (toOne (Msg := Msg) (Dg := Dg)) = duplexRealImpl H π := by
  funext t
  rcases t with t | x
  · simp [toOne, duplexRealImpl]
    rfl
  · simp [toOne, duplexRealImpl, realImpl]
    rfl

/-- The real world with duplexing calls is the real world of the sponge, on forward queries. -/
theorem duplexRealRun_eq {A : Type} [FinEnum A] (H : (A → A) → Msg → Dg) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) :
    duplexRealRun H game =
      ($ᵗ (Equiv.Perm A) >>= fun π => simulateQ (realImpl H π) (simulateQ toOne game)) := by
  simp only [duplexRealRun, ← QueryImpl.simulateQ_compose, realImpl_comp_toOne]

/-- The chance of an event in the real world with duplexing calls, on forward queries. -/
theorem prEvent_duplexRealRun_eq {A : Type} [FinEnum A] (H : (A → A) → Msg → Dg) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) (p : α → Prop) :
    Pr{let a ← duplexRealRun H game}[p a] =
      Pr{let π ← $ᵗ (Equiv.Perm A)
         let a ← simulateQ (realImpl H π) (simulateQ toOne game)}[p a] := by
  rw [duplexRealRun_eq, prEvent_bind_assoc]

/-- The cost of a game with duplexing calls is the cost of its forward queries. -/
theorem withinCost_toOne {A : Type} (hashCost : Msg → ℕ) {α : Type}
    {game : OracleComp (DuplexGameSpec A Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost hashCost game N) : WithinCost hashCost (simulateQ toOne game) N := by
  induction game using OracleComp.inductionOn generalizing N with
  | pure x => trivial
  | query_bind t k ih =>
    rw [WithinDuplexCost, isQueryBound_query_bind_iff] at hN
    obtain ⟨hle, hk⟩ := hN
    rw [simulateQ_query_bind]
    rcases t with t | x
    · exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨hle, fun u => ih u (hk u)⟩
    · exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨hle, fun u => ih u (hk u)⟩

/-! ## The ideal worlds, folded -/

/-- The cache of the two random oracles. -/
abbrev HCache (Msg Dg A : Type) := (DuplexOracleSpec Msg Dg A).QueryCache

/-- An oracle of the ideal world, with its two random oracles folded into the state. -/
noncomputable abbrev foldRom {A σ : Type} [DecidableEq Msg] [DecidableEq A] [SampleableType Dg]
    [SampleableType A]
    (impl : QueryImpl (DuplexGameSpec A Msg Dg) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (DuplexGameSpec A Msg Dg) (StateT (σ × HCache Msg Dg A) ProbComp) :=
  ((DuplexOracleSpec Msg Dg A).romImpl.mapStateTBase impl).flattenStateT

section Simulator

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] (P : Padding Msg (Dg × E))

/-- A query of the hash, in the folded ideal world. -/
theorem duplexHashQuery_run (m : Msg) (c : HCache Msg Dg (SpongeState Dg E C)) :
    (simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      (duplexHashQuery (A := SpongeState Dg E C) m)).run c =
      ((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inl m)).run c := by
  simp [duplexHashQuery]

/-- A duplexing call, in the folded ideal world. -/
theorem duplexCallQuery_run (x : SpongeState Dg E C) (c : HCache Msg Dg (SpongeState Dg E C)) :
    (simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      (duplexCallQuery (Msg := Msg) x)).run c =
      ((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inr x)).run c := by
  simp [duplexCallQuery]

variable [XorOp Dg] [XorOp E]

/-- The state of a folded ideal world: the simulator state and the cache of both oracles. -/
abbrev FState (Msg Dg E C : Type) := SimState Dg E C × HCache Msg Dg (SpongeState Dg E C)

/-- A duplexing call: it asks its random oracle, and records the pair as the simulator would. -/
noncomputable def fStep (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpongeState Dg E C × FState Msg Dg E C) :=
  (fun w => (w.1, (s.1.recordFwd x w.1, w.2))) <$>
    ((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inr x)).run s.2

/-- A forward query of the simulator, with the random oracles folded into the state. -/
noncomputable def fwdStep (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpongeState Dg E C × FState Msg Dg E C) :=
  match s.1.edges.lookup x with
  | some y => pure (y, s)
  | none =>
    match chainOf s.1.chains x with
    | some (r, β) =>
      match P.unpad (β ++ [blockTo r x]) with
      | some m =>
        ((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inl m)).run s.2 >>= fun w =>
          ($ᵗ (E × C)) >>= fun ec => pure (((w.1, ec.1), ec.2),
            (s.1.recordRooted x ((w.1, ec.1), ec.2) (β ++ [blockTo r x]), w.2))
      | none => fStep x s
    | none => fStep x s

/-- An inverse query of the simulator, with the random oracles folded into the state. -/
noncomputable def invStep (y : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ProbComp (SpongeState Dg E C × FState Msg Dg E C) :=
  match (s.1.edges.map Prod.swap).lookup y with
  | some x => pure (x, s)
  | none => (fun x => (x, (s.1.recordInv x y, s.2))) <$> ($ᵗ (SpongeState Dg E C))

/-- A forward query of the simulator under the random oracles. -/
theorem duplexSimulator_fwd_run (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((duplexSimulator P (.inl x)).run s.1)).run s.2 = fwdStep P x s := by
  obtain ⟨σ, c⟩ := s
  simp only [duplexSimulator, simulatorWith, StateT.run_mk, fwdStep, fStep]
  rcases hy : σ.edges.lookup x with _ | y
  · rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
    · simp [SimState.recordFwd, hy, hch]
    · rcases hm : P.unpad (β ++ [blockTo r x]) with _ | m
      · simp [rootedAnswerWith_of_none P _ _ hm, SimState.recordFwd, hy, hch, hm]
      · simp [rootedAnswerWith_run_some P _ _ hm, SimState.recordFwd, hy, hch, hm]
  · simp

/-- An inverse query of the simulator under the random oracles. -/
theorem duplexSimulator_inv_run (y : SpongeState Dg E C) (s : FState Msg Dg E C) :
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((duplexSimulator P (.inr y)).run s.1)).run s.2 = invStep y s := by
  obtain ⟨σ, c⟩ := s
  simp only [duplexSimulator, simulatorWith, StateT.run_mk, invStep]
  rcases hx : (σ.edges.map Prod.swap).lookup y with _ | x
  · simp [simulateQ_romImpl_liftM_run, Functor.map_map]
  · simp

end Simulator

/-! ## The ideal world in which the simulator answers the duplexing calls -/

section Worlds

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E] (P : Padding Msg (Dg × E))

/-- The ideal world in which the simulator answers each duplexing call as a forward query. -/
noncomputable def simImpl :
    QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (SimState Dg E C) (OracleComp (DuplexRomSpec Msg Dg (SpongeState Dg E C))))
  | .inl t => duplexIdealImpl (duplexSimulator P) (.inl t)
  | .inr x => duplexSimulator P (.inl x)

/-- A coin, in a folded ideal world. -/
theorem foldRom_coin_run (n : ℕ) (s : FState Msg Dg E C) :
    ((foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inl n)))).run s =
      (fun u => (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [duplexIdealImpl, unifFwdImpl, Functor.map_map]

/-- A hash query, in a folded ideal world. -/
theorem foldRom_hash_run (m : Msg) (s : FState Msg Dg E C) :
    ((foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inr m))).run s =
      (fun w => (w.1, (s.1, w.2))) <$>
        ((DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (.inl m)).run s.2 := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [duplexIdealImpl, Functor.map_map]

/-- A forward query, in a folded ideal world. -/
theorem foldRom_fwd_run (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ((foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inr (.inl x))))).run s =
      fwdStep P x s :=
  duplexSimulator_fwd_run P x s

/-- An inverse query, in a folded ideal world. -/
theorem foldRom_inv_run (y : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ((foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inr (.inr y))))).run s =
      invStep y s :=
  duplexSimulator_inv_run P y s

/-- A duplexing call, when the simulator answers it. -/
theorem foldRom_simImpl_call_run (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ((foldRom (simImpl P)) (.inr x)).run s = fwdStep P x s :=
  duplexSimulator_fwd_run P x s

/-! ## The oracle of duplexing calls is asked at recorded states only -/

/-- The oracle of duplexing calls has answered only at states the simulator recorded. -/
def FDom (s : FState Msg Dg E C) : Prop :=
  ∀ x, s.2 (.inr x) ≠ none → x ∈ s.1.edges.map Prod.fst

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- A recorded pair stays recorded. -/
theorem mem_recordFwd_edges {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    {e : SpongeState Dg E C × SpongeState Dg E C} (he : e ∈ σ.edges) :
    e ∈ (σ.recordFwd x y).edges := by
  unfold SimState.recordFwd
  split
  · exact he
  · split <;> exact List.mem_cons_of_mem _ he

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- A forward query is recorded. -/
theorem fst_mem_recordFwd (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    x ∈ (σ.recordFwd x y).edges.map Prod.fst := by
  unfold SimState.recordFwd
  split
  · next y' hy => exact List.mem_map.mpr ⟨_, mem_of_lookup_eq_some hy, rfl⟩
  · split <;> simp

/-- A duplexing call keeps the oracle of duplexing calls at recorded states. -/
theorem fDom_fStep {x : SpongeState Dg E C} {s : FState Msg Dg E C} (hF : FDom s) {z}
    (hz : z ∈ support (fStep x s)) : FDom z.2 := by
  simp only [fStep, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨-, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
  intro x' hx'
  by_cases h : x' = x
  · subst h
    exact fst_mem_recordFwd _ _ _
  · rw [hother _ (by simpa using h)] at hx'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hF x' hx')
    exact List.mem_map.mpr ⟨e, mem_recordFwd_edges he, rfl⟩

/-- A forward query keeps the oracle of duplexing calls at recorded states. -/
theorem fDom_fwdStep {x : SpongeState Dg E C} {s : FState Msg Dg E C} (hF : FDom s) {z}
    (hz : z ∈ support (fwdStep P x s)) : FDom z.2 := by
  unfold fwdStep at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hF
  · split at hz
    · split at hz
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨w, hw, ec, -, rfl⟩ := hz
        obtain ⟨-, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
        intro x' hx'
        rw [hother (.inr x') (by simp)] at hx'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hF x' hx')
        exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      · exact fDom_fStep hF hz
    · exact fDom_fStep hF hz

omit [DecidableEq Msg] [XorOp Dg] [XorOp E] in
/-- An inverse query keeps the oracle of duplexing calls at recorded states. -/
theorem fDom_invStep {y : SpongeState Dg E C} {s : FState Msg Dg E C} (hF : FDom s) {z}
    (hz : z ∈ support (invStep y s)) : FDom z.2 := by
  unfold invStep at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hF
  · next hy =>
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨x, -, rfl⟩ := hz
    rw [SimState.recordInv_of_lookup_eq_none hy]
    intro x' hx'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hF x' hx')
    exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- Every step of the world in which the simulator answers the duplexing calls keeps the domain. -/
theorem fDom_simImpl (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : FState Msg Dg E C) (hF : FDom s) {z} (hz : z ∈ support (((foldRom (simImpl P)) t).run s)) :
    FDom z.2 := by
  rcases t with ((n | x | y) | m) | x
  · rw [show (foldRom (simImpl P)) (.inl (.inl (.inl n))) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inl n))) from rfl,
      foldRom_coin_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hF
  · exact fDom_fwdStep P hF (by rwa [← foldRom_fwd_run P])
  · exact fDom_invStep hF (by rwa [← foldRom_inv_run P])
  · rw [show (foldRom (simImpl P)) (.inl (.inr m)) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inr m)) from rfl,
      foldRom_hash_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨-, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
    intro x' hx'
    exact hF x' (by rwa [← hother (.inr x') (by simp)])
  · exact fDom_fwdStep P hF (by rwa [← foldRom_simImpl_call_run P])

/-! ## The world of the sponge, with duplexing calls as forward queries -/

/-- The ideal world of the sponge, with its random oracle folded, on duplexing calls. -/
noncomputable abbrev foldOne :
    QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (SimState Dg E C × (Msg →ₒ Dg).QueryCache) ProbComp) :=
  ((Msg →ₒ Dg).romImpl.mapStateTBase (idealImpl (simulator P) ∘ₛ toOne)).flattenStateT

/-- The state of the folded world, with the oracle of duplexing calls forgotten. -/
def projF (s : FState Msg Dg E C) : SimState Dg E C × (Msg →ₒ Dg).QueryCache := (s.1, s.2.fst)

/-- A forward query of the simulator of the sponge, folded. -/
theorem foldOne_fwd_run (x : SpongeState Dg E C) (s : SimState Dg E C × (Msg →ₒ Dg).QueryCache) :
    ((foldOne P) (.inl (.inl (.inr (.inl x))))).run s =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ (Msg →ₒ Dg).romImpl ((simulator P (.inl x)).run s.1)).run s.2 := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [toOne, idealImpl]

/-- An inverse query of the simulator of the sponge, folded. -/
theorem foldOne_inv_run (y : SpongeState Dg E C) (s : SimState Dg E C × (Msg →ₒ Dg).QueryCache) :
    ((foldOne P) (.inl (.inl (.inr (.inr y))))).run s =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ (Msg →ₒ Dg).romImpl ((simulator P (.inr y)).run s.1)).run s.2 := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [toOne, idealImpl]

/-- A hash query of the ideal world of the sponge, folded. -/
theorem foldOne_hash_run (m : Msg) (s : SimState Dg E C × (Msg →ₒ Dg).QueryCache) :
    ((foldOne P) (.inl (.inr m))).run s =
      (fun w => (w.1, (s.1, w.2))) <$> ((Msg →ₒ Dg).randomOracle m).run s.2 := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [toOne, idealImpl, Functor.map_map]

/-- A duplexing call, as a forward query of the simulator of the sponge, folded. -/
theorem foldOne_call_run (x : SpongeState Dg E C) (s : SimState Dg E C × (Msg →ₒ Dg).QueryCache) :
    ((foldOne P) (.inr x)).run s =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ (Msg →ₒ Dg).romImpl ((simulator P (.inl x)).run s.1)).run s.2 := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [toOne, idealImpl]

/-- **A forward query of the two simulators has one law**, without the duplexing oracle. -/
theorem fwdStep_evalDistEq (x : SpongeState Dg E C) (s : FState Msg Dg E C) (hF : FDom s) :
    Prod.map id projF <$> fwdStep P x s =ᵈ
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ (Msg →ₒ Dg).romImpl ((simulator P (.inl x)).run s.1)).run s.2.fst := by
  obtain ⟨σ, c⟩ := s
  simp only [fwdStep, simulator, simulatorWith, StateT.run_mk]
  rcases hy : σ.edges.lookup x with _ | y
  · -- A new state: the oracle of duplexing calls has not answered there.
    have hfresh : c (.inr x) = none := by
      by_contra h
      exact notMem_map_fst_of_lookup_eq_none hy (hF x h)
    rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
    · simp [fStep, hfresh, SimState.recordFwd, hy, hch, simulateQ_romImpl_liftM_run,
        Functor.map_map, projF, QueryCache.fst_cacheQuery_inr]
    · rcases hm : P.unpad (β ++ [blockTo r x]) with _ | m
      · simp [fStep, hfresh, SimState.recordFwd, hy, hch, hm,
          rootedAnswer_run_none P hm, Functor.map_map, projF, QueryCache.fst_cacheQuery_inr]
      · simp only [hm, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        rw [rootedAnswer_run_some P hm, ← fst_randomOracle_inl]
        simp [Functor.map_map, map_bind, projF, SimState.recordFwd, hy, hch]
  · simp [projF]

/-- **One step of the two worlds has one law**, with the duplexing oracle forgotten. -/
theorem simImpl_step_evalDistEq (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : FState Msg Dg E C) (hF : FDom s) :
    Prod.map id projF <$> ((foldRom (simImpl P)) t).run s =ᵈ ((foldOne P) t).run (projF s) := by
  rcases t with ((n | x | y) | m) | x
  · rw [show (foldRom (simImpl P)) (.inl (.inl (.inl n))) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inl n))) from rfl,
      foldRom_coin_run, QueryImpl.flattenStateT_mapStateTBase_apply_run]
    simp [toOne, idealImpl, unifFwdImpl, Functor.map_map, projF]
  · rw [show (foldRom (simImpl P)) (.inl (.inl (.inr (.inl x)))) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inr (.inl x)))) from rfl,
      foldRom_fwd_run, foldOne_fwd_run]
    exact fwdStep_evalDistEq P x s hF
  · rw [show (foldRom (simImpl P)) (.inl (.inl (.inr (.inr y)))) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inl (.inr (.inr y)))) from rfl,
      foldRom_inv_run, foldOne_inv_run]
    obtain ⟨σ, c⟩ := s
    simp only [invStep, simulator, simulatorWith, StateT.run_mk, projF]
    rcases hx : (σ.edges.map Prod.swap).lookup y with _ | x
    · simp [simulateQ_romImpl_liftM_run, Functor.map_map, projF]
    · simp [projF]
  · rw [show (foldRom (simImpl P)) (.inl (.inr m)) =
      (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl (.inr m)) from rfl,
      foldRom_hash_run, foldOne_hash_run, projF, ← fst_randomOracle_inl]
    simp [Functor.map_map, projF]
  · rw [foldRom_simImpl_call_run, foldOne_call_run]
    exact fwdStep_evalDistEq P x s hF

/-- **The ideal world of the sponge is the world in which the simulator draws from the oracle.** -/
theorem foldOne_evalDistEq_simImpl (iv : SpongeState Dg E C) {α : Type}
    (game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α) :
    (simulateQ (foldRom (simImpl P)) game).run' (SimState.init iv, ∅) =ᵈ
      (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) (simulateQ toOne game)).run'
          (SimState.init iv))).run' ∅ := by
  have h := run'_simulateQ_evalDistEq_of_inv (foldRom (simImpl P)) (foldOne P) FDom projF
    (fun t s hs _ hz => fDom_simImpl P t s hs hz) (fun t s hs => simImpl_step_evalDistEq P t s hs)
    game (SimState.init iv, ∅) (fun x hx => absurd rfl hx)
  have h0 : projF ((SimState.init iv : SimState Dg E C), (∅ : HCache Msg Dg (SpongeState Dg E C))) =
      (SimState.init iv, ∅) := by
    simp only [projF, Prod.mk.injEq, true_and]
    exact QueryCache.ext fun m => rfl
  rw [h0] at h
  refine h.trans (EvalDistEq.of_eq ?_)
  simp only [StateT.run'_eq, ← QueryImpl.simulateQ_compose, simulateQ_map, StateT.run_map,
    Functor.map_map, simulateQ_mapStateTBase_run_eq_map_flattenStateT]

end Worlds

end EthLib.Cryptography.Sponge.Duplex
