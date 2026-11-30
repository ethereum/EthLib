module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Transfer
public import EthLib.Cryptography.Proofs.Sponge.Replay
public import EthLib.Cryptography.Proofs.LoggedUntilBad
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Proofs: the hashes that a transcript of the permutation holds

Replaying the adversary's transcript of the permutation gives the state of the simulator.

Each hash on the paths it roots is the random oracle's answer.

When the adversary asks no hash itself, the run adds no other hash answer.

Each duplexing answer that the run adds is the transcript's first forward answer at its input.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability Duplex

variable {Dg E C Msg : Type}

/-! ## The adversary with its transcript -/

section Log

variable {A σ : Type}

/-- The simulator `S`, which also appends each query and its answer to a transcript. -/
def logSim (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (PermSpec A) (StateT (σ × List (PermEntry A)) (OracleComp (DuplexRomSpec Msg Dg A)))
  | .inl x => StateT.mk fun s =>
    (fun z => (z.1, (z.2, s.2 ++ [(.inl x, z.1)]))) <$> (S (.inl x)).run s.1
  | .inr y => StateT.mk fun s =>
    (fun z => (z.1, (z.2, s.2 ++ [(.inr y, z.1)]))) <$> (S (.inr y)).run s.1

/-- The oracles of the adversary in the ideal world, which also log its transcript. -/
def duplexAdvImplLog
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (GameSpec A Msg Dg)
      (StateT (σ × List (PermEntry A)) (OracleComp (DuplexRomSpec Msg Dg A))) :=
  duplexAdvImpl (logSim S)

/-- The log changes no outcome of the adversary, nor the state of the simulator. -/
theorem run_duplexAdvImplLog
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) {γ : Type}
    (adv : OracleComp (GameSpec A Msg Dg) γ) (s : σ) (log : List (PermEntry A)) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (duplexAdvImplLog S) adv).run (s, log) =
      (simulateQ (duplexAdvImpl S) adv).run s := by
  induction adv using OracleComp.inductionOn generalizing s log with
  | pure a => simp
  | query_bind t k ih =>
    have ih' := fun u s log => by
      simpa only [map_eq_bind_pure_comp, duplexAdvImplLog] using ih u s log
    rcases t with (n | x | y) | m <;>
      simp [duplexAdvImplLog, logSim, duplexAdvImpl, duplexIdealImpl, map_eq_bind_pure_comp, ih']

/-- The run of the adversary with the simulator is its logged run, with the transcript dropped. -/
theorem duplexAdversary_eq_log
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {γ : Type} (adv : OracleComp (GameSpec A Msg Dg) γ) :
    duplexAdversary S s₀ adv = (simulateQ (duplexAdvImplLog S) adv).run' (s₀, []) := by
  rw [duplexAdversary, StateT.run'_eq, StateT.run'_eq, ← run_duplexAdvImplLog S adv s₀ [],
    Functor.map_map]

/-- The oracles of the adversary, which also log each query of the permutation with its answer. -/
def logAdv :
    QueryImpl (GameSpec A Msg Dg) (StateT (List (PermEntry A)) (OracleComp (GameSpec A Msg Dg))) :=
  fun t => logReplyState (fun t => liftM ((GameSpec A Msg Dg).query t))
    (fun t a => match t, a with
      | .inl (.inr (.inl x)), a => [(.inl x, a)]
      | .inl (.inr (.inr y)), a => [(.inr y, a)]
      | _, _ => [])
    (fun _ a => a) t

/-- The adversary that also returns its transcript of the permutation, the oldest entry first. -/
def duplexLoggedAdversary {γ : Type} (adv : OracleComp (GameSpec A Msg Dg) γ) :
    OracleComp (GameSpec A Msg Dg) (γ × List (PermEntry A)) :=
  (simulateQ logAdv adv).run []

/-- Logging the transcript adds no query. -/
theorem isQueryBound_duplexLoggedAdversary {γ B : Type} (adv : OracleComp (GameSpec A Msg Dg) γ)
    {N : B} {canQuery : (GameSpec A Msg Dg).Domain → B → Prop}
    {cost : (GameSpec A Msg Dg).Domain → B → B} (h : IsQueryBound adv N canQuery cost) :
    IsQueryBound (duplexLoggedAdversary adv) N canQuery cost := by
  suffices ∀ log, IsQueryBound ((simulateQ logAdv adv).run log) N canQuery cost from this []
  induction adv using OracleComp.inductionOn generalizing N with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at h
    intro log
    simpa [logAdv, logReplyState, h.1] using fun u => ih u (h.2 u) _

/-- The adversary that logs its transcript, run with `S`, is the run that logs it beside `S`. -/
private theorem run_duplexAdvImpl_logAdv
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) {γ : Type}
    (adv : OracleComp (GameSpec A Msg Dg) γ) (s : σ) (log : List (PermEntry A)) :
    (simulateQ (duplexAdvImpl S) ((simulateQ logAdv adv).run log)).run s =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> (simulateQ (duplexAdvImplLog S) adv).run (s, log) := by
  induction adv using OracleComp.inductionOn generalizing s log with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with (n | x | y) | m <;>
      simp [logAdv, logReplyState, duplexAdvImplLog, logSim, duplexAdvImpl, duplexIdealImpl,
        map_eq_bind_pure_comp, ih]

/-- **The adversary that returns its transcript**, in the random-oracle model.

It is the adversary run with the log, which keeps the transcript and forgets the simulator. -/
theorem duplexAdversary_logged
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {γ : Type} (adv : OracleComp (GameSpec A Msg Dg) γ) :
    duplexAdversary S s₀ (duplexLoggedAdversary adv) =
      (fun z => (z.1, z.2.2)) <$> (simulateQ (duplexAdvImplLog S) adv).run (s₀, []) := by
  rw [duplexAdversary, duplexLoggedAdversary, StateT.run'_eq, run_duplexAdvImpl_logAdv,
    Functor.map_map]

/-- A forward query of the adversary with its transcript. -/
private theorem run_duplexAdvImplLog_fwd
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (x : A)
    (s : σ × List (PermEntry A)) : (duplexAdvImplLog S (.inl (.inr (.inl x)))).run s =
      (fun z => (z.1, (z.2, s.2 ++ [(.inl x, z.1)]))) <$> (S (.inl x)).run s.1 :=
  rfl

/-- An inverse query of the adversary with its transcript. -/
private theorem run_duplexAdvImplLog_inv
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (y : A)
    (s : σ × List (PermEntry A)) : (duplexAdvImplLog S (.inl (.inr (.inr y)))).run s =
      (fun z => (z.1, (z.2, s.2 ++ [(.inr y, z.1)]))) <$> (S (.inr y)).run s.1 :=
  rfl

/-- A hash query of the adversary goes to the random oracle and keeps the simulator's state. -/
private theorem run_duplexAdvImpl_hash
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (m : Msg)
    (s : σ) : (duplexAdvImpl S (.inr m)).run s =
      (·, s) <$> (liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inl m))) :
        OracleComp (DuplexRomSpec Msg Dg A) Dg) := by
  simp [duplexAdvImpl, duplexIdealImpl]

/-- A coin query of the adversary flips coins and keeps the simulator's state. -/
private theorem run_duplexAdvImpl_coins
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (n : ℕ)
    (s : σ) : (duplexAdvImpl S (.inl (.inl n))).run s =
      (·, s) <$> (liftM ((DuplexRomSpec Msg Dg A).query (.inl n)) :
        OracleComp (DuplexRomSpec Msg Dg A) (Fin (n + 1))) := by
  simp [duplexAdvImpl, duplexIdealImpl]

end Log

/-! ## The simulator's state is the replay -/

section Replay

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- One query of the adversary with the simulator keeps its state the replay of its transcript. -/
theorem snd_fst_eq_replay_of_mem_support_run (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : SimState Dg E C × List (PermEntry (SpongeState Dg E C)))
    (hs : s.1 = SimState.replay iv s.2) {w}
    (hw : w ∈ support ((duplexAdvImplLog (duplexSimulator P) t).run s)) :
    w.2.1 = SimState.replay iv w.2.2 := by
  rcases t with (n | x | y) | m
  · -- A coin query keeps the state and the transcript.
    rw [duplexAdvImplLog, run_duplexAdvImpl_coins, support_map] at hw
    obtain ⟨_, -, rfl⟩ := hw
    exact hs
  · -- A forward query moves the state as one more step of the replay.
    rw [run_duplexAdvImplLog_fwd, support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [replay_append, ← hs]
    exact snd_eq_step_of_mem_support_simulatorWith_inl _ _ x s.1 hv
  · -- An inverse query moves the state as one more step of the replay.
    rw [run_duplexAdvImplLog_inv, support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [replay_append, ← hs]
    exact snd_eq_step_of_mem_support_simulatorWith_inr _ _ y s.1 hv
  · -- A hash query keeps the state and the transcript.
    rw [duplexAdvImplLog, run_duplexAdvImpl_hash, support_map] at hw
    obtain ⟨_, -, rfl⟩ := hw
    exact hs

/-- **The state of the simulator is the replay of the transcript**, on every run from `iv`. -/
theorem snd_fst_eq_replay_of_mem_support (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    {γ : Type} (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ) {z}
    (hz : z ∈ support
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))) :
    z.2.1 = SimState.replay iv z.2.2 :=
  simulateQ_run_preserves_inv_of_query _ (fun s => s.1 = SimState.replay iv s.2)
    (fun t s hs _ hw => snd_fst_eq_replay_of_mem_support_run P iv t s hs hw) adv _ rfl z hz

end Replay

/-! ## The hashes of the transcript are the random oracle's -/

/-- The joint invariant of a run of the adversary with the simulator, over the random oracles.

The simulator starts at `iv`, and the cache `c₀` holds the answers at the start. -/
private structure RunInv [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
    (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C) (c₀ : HCache Msg Dg (SpongeState Dg E C))
    (s : SimState Dg E C × List (PermEntry (SpongeState Dg E C)))
    (q : HCache Msg Dg (SpongeState Dg E C)) : Prop where
  /-- Each rooted hash is the random oracle's answer. -/
  hash : ∀ md ∈ s.1.paths P, q (.inl md.1) = some md.2
  /-- The state of the simulator is the replay of the transcript. -/
  replay : s.1 = SimState.replay iv s.2
  /-- Each duplexing answer was there at the start, or is a first forward answer. -/
  call : ∀ x y, q (.inr x) = some y → c₀ (.inr x) = some y ∨ firstForward s.2 x = some y

/-- Each hash answer was there at the start, or is a rooted hash. -/
private def HashInv (P : Padding Msg (Dg × E)) (c₀ : HCache Msg Dg (SpongeState Dg E C))
    (σ : SimState Dg E C) (q : HCache Msg Dg (SpongeState Dg E C)) : Prop :=
  ∀ m d, q (.inl m) = some d → c₀ (.inl m) = some d ∨ (m, d) ∈ σ.paths P

/-- A joint invariant of two nested runs holds at the end, when each allowed step keeps it.

The inner computation makes no query outside the allowed ones. -/
theorem simulateQ_run_simulateQ_run_preservesInv_of_isQueryBoundP {ι₀ ι₁ ι₂ : Type}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ α : Type}
    (outer : QueryImpl spec₁ (StateT τ (OracleComp spec₂)))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁))) (Inv : σ → τ → Prop)
    (p : ι₀ → Prop) [DecidablePred p]
    (hstep : ∀ t, ¬ p t → ∀ s q, Inv s q →
      ∀ z ∈ support ((simulateQ outer ((inner t).run s)).run q), Inv z.1.2 z.2)
    (oa : OracleComp spec₀ α) (hoa : IsQueryBoundP oa p 0) (s : σ) (q : τ) (h : Inv s q)
    {z : (α × σ) × τ} (hz : z ∈ support ((simulateQ outer ((simulateQ inner oa).run s)).run q)) :
    Inv z.1.2 z.2 := by
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬ p t := hoa.1.resolve_right (lt_irrefl 0)
    rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1.1 (by simpa [ht] using hoa.2 y.1.1) y.1.2 y.2 (hstep t ht s q h y hy) hz

section Cache

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Msg]

/-- A duplexing call at a fresh input whose pair roots no new hash.

It says how the paths and the cache move. -/
private theorem fStep_facts (P : Padding Msg (Dg × E)) (σ : SimState Dg E C)
    (q : HCache Msg Dg (SpongeState Dg E C)) (x : SpongeState Dg E C)
    (hx : σ.edges.lookup x = none) (hp : ∀ y, (σ.recordFwd x y).paths P = σ.paths P) {z}
    (hz : z ∈ support (fStep x (σ, q))) :
    (∀ md ∈ z.2.1.paths P, md ∈ σ.paths P ∨ z.2.2 (.inl md.1) = some md.2) ∧
      (∀ m d, z.2.2 (.inl m) = some d → q (.inl m) = some d ∨ (m, d) ∈ z.2.1.paths P) ∧
      (∀ x' y', z.2.2 (.inr x') = some y' →
        q (.inr x') = some y' ∨ (x' = x ∧ y' = z.1 ∧ σ.edges.lookup x = none)) ∧
      (∀ md ∈ σ.paths P, md ∈ z.2.1.paths P) := by
  simp only [fStep, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨-, hwx, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hw
  dsimp only
  rw [hp]
  refine ⟨fun md h => Or.inl h, fun m d h => Or.inl ?_, fun x' y' h => ?_, fun md h => h⟩
  · rwa [hother _ (by simp)] at h
  · by_cases hx' : x' = x
    · subst hx'
      rw [hwx] at h
      exact Or.inr ⟨rfl, (Option.some.inj h).symm, hx⟩
    · rw [hother _ (by simpa using hx')] at h
      exact Or.inl h

/-- At a forward query under the random oracles, how the rooted hashes and the cache move.

A new rooted hash is cached, and a new hash answer is a rooted hash.

A new duplexing answer is the answer at a fresh query. -/
private theorem fwdStep_facts (P : Padding Msg (Dg × E)) (σ : SimState Dg E C)
    (q : HCache Msg Dg (SpongeState Dg E C)) (x : SpongeState Dg E C) {z}
    (hz : z ∈ support (fwdStep P x (σ, q))) :
    (∀ md ∈ z.2.1.paths P, md ∈ σ.paths P ∨ z.2.2 (.inl md.1) = some md.2) ∧
      (∀ m d, z.2.2 (.inl m) = some d → q (.inl m) = some d ∨ (m, d) ∈ z.2.1.paths P) ∧
      (∀ x' y', z.2.2 (.inr x') = some y' →
        q (.inr x') = some y' ∨ (x' = x ∧ y' = z.1 ∧ σ.edges.lookup x = none)) ∧
      (∀ md ∈ σ.paths P, md ∈ z.2.1.paths P) := by
  unfold fwdStep at hz
  split at hz
  · -- A recorded input: the state and the cache stay.
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun md h => Or.inl h, fun m d h => Or.inl h, fun x' y' h => Or.inl h, fun md h => h⟩
  · next hx =>
    split at hz
    · next r β hc =>
      split at hz
      · next m hm =>
        -- A new rooted hash: the random oracle answers at its message.
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨u, hu, ec, -, rfl⟩ := hz
        obtain ⟨-, hum, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hu
        have hp : (σ.recordRooted x ((u.1, ec.1), ec.2) (β ++ [blockTo r x])).paths P =
            (m, u.1) :: σ.paths P := by
          simp [SimState.paths, SimState.pathsWith, hm]
        dsimp only
        rw [hp]
        refine ⟨fun md h => ?_, fun m' d h => ?_, fun x' y' h => Or.inl ?_,
          fun md h => List.mem_cons_of_mem _ h⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr hum
          · exact Or.inl h
        · by_cases hm' : m' = m
          · subst hm'
            rw [hum] at h
            cases h
            exact Or.inr List.mem_cons_self
          · rw [hother _ (by simpa using hm')] at h
            exact Or.inl h
        · rwa [hother _ (by simp)] at h
      · next hm =>
        -- A rooted path that pads no message: a duplexing call.
        exact fStep_facts P σ q x hx (fun y => by
          simp [SimState.recordFwd, hx, hc, SimState.paths, SimState.pathsWith, hm]) hz
    · next hc =>
      -- An unrooted input: a duplexing call.
      exact fStep_facts P σ q x hx (fun y => by
        simp [SimState.recordFwd, hx, hc, SimState.paths, SimState.pathsWith]) hz

omit [XorOp Dg] [XorOp E] [DecidableEq Msg] in
/-- At an inverse query under the random oracles, the cache and the rooted states stay. -/
private theorem invStep_facts (σ : SimState Dg E C) (q : HCache Msg Dg (SpongeState Dg E C))
    (y : SpongeState Dg E C) {z} (hz : z ∈ support (invStep y (σ, q))) :
    z.2.2 = q ∧ z.2.1.chains = σ.chains := by
  unfold invStep at hz
  split at hz
  · -- A recorded answer: the state and the cache stay.
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  · -- A new answer: one more pair, with the same rooted states.
    next hy =>
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨x, -, rfl⟩ := hz
    rw [SimState.recordInv_of_lookup_eq_none hy]
    exact ⟨rfl, rfl⟩

/-- Each query of the adversary keeps the joint invariant.

A query other than the hash also keeps every hash answer explained. -/
private theorem runInv_step (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (c₀ : HCache Msg Dg (SpongeState Dg E C))
    (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (s : SimState Dg E C × List (PermEntry (SpongeState Dg E C)))
    (q : HCache Msg Dg (SpongeState Dg E C)) (hI : RunInv P iv c₀ s q) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((duplexAdvImplLog (duplexSimulator P) t).run s)).run q)) :
    RunInv P iv c₀ z.1.2 z.2 ∧
      (HashInv P c₀ s.1 q → t.isRight = false → HashInv P c₀ z.1.2.1 z.2) := by
  have hrep := snd_fst_eq_replay_of_mem_support_run P iv t s hI.replay
    (fst_mem_support_of_mem_support_run_romImpl hz)
  rcases t with (n | x | y) | m
  · -- A coin query keeps the state, the transcript and the cache.
    rw [duplexAdvImplLog, run_duplexAdvImpl_coins, simulateQ_map, StateT.run_map,
      support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map] at hu
    have hq : u.2 = q := unifFwdImpl.snd_eq_of_mem_support_run _ _ hu
    dsimp only
    rw [hq]
    exact ⟨hI, fun h _ => h⟩
  · -- A forward query: one step of the simulator, logged at the end of the transcript.
    rw [run_duplexAdvImplLog_fwd, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    have hv' : (v.1.1, (v.1.2, v.2)) ∈ support (fwdStep P x (s.1, q)) := by
      rw [← duplexSimulator_fwd_run P x (s.1, q), support_map]
      exact ⟨v, hv, rfl⟩
    obtain ⟨hH, hD, hE, hM⟩ := fwdStep_facts P s.1 q x hv'
    have hle : q ≤ v.2 :=
      le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl _ hv
    have hold := firstForward_append_of_eq_some s.2 (.inl x, v.1.1)
    dsimp only
    refine ⟨⟨fun md h => ?_, ?_, fun x' y' h => ?_⟩, fun hH0 _ m d h => ?_⟩
    · rcases hH md h with h | h
      · exact hle (hI.hash md h)
      · exact h
    · exact hrep
    · rcases hE x' y' h with h | ⟨rfl, rfl, hx⟩
      · exact (hI.call _ y' h).imp_right (hold _ y')
      · right
        rw [firstForward_append,
          firstForward_eq_none_of_lookup_replay_eq_none iv s.2 (hI.replay ▸ hx)]
        simp
    · rcases hD m d h with h | h
      · exact (hH0 m d h).imp_right (hM _)
      · exact Or.inr h
  · -- An inverse query: the cache and the rooted states stay, and no forward entry is added.
    rw [run_duplexAdvImplLog_inv, simulateQ_map, StateT.run_map, support_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    have hv' : (v.1.1, (v.1.2, v.2)) ∈ support (invStep y (s.1, q)) := by
      rw [← duplexSimulator_inv_run P y (s.1, q), support_map]
      exact ⟨v, hv, rfl⟩
    obtain ⟨hq, hch⟩ := invStep_facts s.1 q y hv'
    dsimp only at hq hch
    have hp : v.1.2.paths P = s.1.paths P := by
      simp only [SimState.paths, SimState.pathsWith, hch]
    have hff : ∀ x', firstForward (s.2 ++ [(.inr y, v.1.1)]) x' = firstForward s.2 x' :=
      fun x' => by simp [firstForward_append]
    dsimp only
    rw [hq]
    refine ⟨⟨fun md h => hI.hash md (hp ▸ h), ?_, fun x' y' h => ?_⟩,
      fun h _ m d hmd => hp ▸ h m d hmd⟩
    · exact hrep
    · rw [hff]
      exact hI.call x' y' h
  · -- A hash query caches its answer, and keeps the state and the transcript.
    rw [duplexAdvImplLog, run_duplexAdvImpl_hash, simulateQ_map, StateT.run_map,
      support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      OracleSpec.romImpl_apply_inr] at hu
    obtain ⟨hle, -, hother⟩ := caches_of_mem_support_randomOracle_run _ _ hu
    dsimp only
    refine ⟨⟨fun md h => hle (hI.hash md h), hI.replay, fun x y h => hI.call x y ?_⟩,
      fun _ h => by simp at h⟩
    rwa [hother _ (by simp)] at h

omit [SampleableType Dg] [SampleableType E] [SampleableType C] [DecidableEq Msg] in
/-- The joint invariant holds at the start of a run. -/
private theorem runInv_init (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    (c : HCache Msg Dg (SpongeState Dg E C)) :
    RunInv P iv c (SimState.init iv, []) c ∧ HashInv P c (SimState.init iv) c := by
  have hp : (SimState.init iv).paths P = [] := by
    simp [SimState.paths, SimState.pathsWith, SimState.init, P.unpad_nil]
  refine ⟨⟨?_, rfl, fun _ _ h => Or.inl h⟩, fun _ _ h => Or.inl h⟩
  rw [hp]
  exact fun _ h => absurd h List.not_mem_nil

/-- The joint invariant holds at the end of every run from `iv`. -/
private theorem runInv_of_mem_support (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    {γ : Type} (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (c : HCache Msg Dg (SpongeState Dg E C)) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run c)) :
    RunInv P iv c z.1.2 z.2 :=
  simulateQ_run_simulateQ_run_preservesInv _ _ (RunInv P iv c)
    (fun t s q h _ hz => (runInv_step P iv c t s q h hz).1) adv _ c (runInv_init P iv c).1 hz

/-- The paths of the simulator at the end of every run from `iv` are those of the transcript. -/
private theorem paths_eq_transcriptPaths (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)
    {γ : Type} (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (c : HCache Msg Dg (SpongeState Dg E C)) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run c)) :
    z.1.2.1.paths P = transcriptPaths P iv z.1.2.2 := by
  rw [transcriptPaths, transcriptPathsWith, ← (runInv_of_mem_support P iv adv c hz).replay]
  rfl

/-- **Each hash of the transcript is the random oracle's answer**, at the end of every run.

The adversary starts with the simulator at `iv`, and the random oracles with any answers. -/
theorem cache_eq_of_mem_transcriptPaths (P : Padding Msg (Dg × E))
    (iv : SpongeState Dg E C) {γ : Type}
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (c : (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).QueryCache) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run c))
    {m : Msg} {d : Dg} (hmd : (m, d) ∈ transcriptPaths P iv z.1.2.2) :
    z.2 (.inl m) = some d := by
  rw [← paths_eq_transcriptPaths P iv adv c hz] at hmd
  exact (runInv_of_mem_support P iv adv c hz).hash _ hmd

/-- **Each hash answer that the run adds is a hash of the transcript.**

The adversary asks no hash itself.

Every other hash answer was there at the start. -/
theorem cache_or_mem_transcriptPaths_of_cache_eq (P : Padding Msg (Dg × E))
    (iv : SpongeState Dg E C) {γ : Type}
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (hadv : IsQueryBoundP adv (fun t => t.isRight = true) 0)
    (c : (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).QueryCache) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run c))
    {m : Msg} {d : Dg} (hmd : z.2 (.inl m) = some d) :
    c (.inl m) = some d ∨ (m, d) ∈ transcriptPaths P iv z.1.2.2 := by
  have h := simulateQ_run_simulateQ_run_preservesInv_of_isQueryBoundP _ _
    (fun s q => RunInv P iv c s q ∧ HashInv P c s.1 q) (fun t => t.isRight = true)
    (fun t ht s q h _ hz =>
      have hs := runInv_step P iv c t s q h.1 hz
      ⟨hs.1, hs.2 h.2 (by simpa using ht)⟩)
    adv hadv _ c (runInv_init P iv c) hz
  rw [← paths_eq_transcriptPaths P iv adv c hz]
  exact h.2 m d hmd

/-- **The hashes of the transcript are the hash answers of the run.**

The adversary asks no hash itself, and the random oracles start with no answer.

It needs an empty cache at the start, so a game whose first part hashes uses the one-way form. -/
theorem cache_eq_iff_mem_transcriptPaths (P : Padding Msg (Dg × E))
    (iv : SpongeState Dg E C) {γ : Type}
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (hadv : IsQueryBoundP adv (fun t => t.isRight = true) 0) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run ∅))
    {m : Msg} {d : Dg} : z.2 (.inl m) = some d ↔ (m, d) ∈ transcriptPaths P iv z.1.2.2 :=
  ⟨fun h => (cache_or_mem_transcriptPaths_of_cache_eq P iv adv hadv ∅ hz h).resolve_left (by simp),
    cache_eq_of_mem_transcriptPaths P iv adv ∅ hz⟩

/-- **After a first part that hashes and the adversary, each hash of the transcript is cached.** -/
theorem cache_eq_of_mem_transcriptPaths_duplexGame (P : Padding Msg (Dg × E))
    (iv : SpongeState Dg E C) {β γ : Type} (pre : OracleComp (RomSpec Msg Dg) β)
    (adv : β → OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl (do
      let x ← simulateQ romToDuplexRom pre
      let a ← duplexAdversary (duplexSimulator P) (SimState.init iv) (duplexLoggedAdversary (adv x))
      pure (x, a))).run ∅))
    {m : Msg} {d : Dg} (hmd : (m, d) ∈ transcriptPaths P iv z.1.2.2) : z.2 (.inl m) = some d := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, -, hz⟩ := hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rw [duplexAdversary_logged, simulateQ_map, StateT.run_map, support_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  exact cache_eq_of_mem_transcriptPaths P iv (adv w.1) w.2 hu hmd

/-- **Each duplexing answer that the run adds is a forward answer of the transcript.**

It is the answer of the first forward query at its input.

Every other duplexing answer was there at the start. -/
theorem cache_or_firstForward_of_cache_eq (P : Padding Msg (Dg × E))
    (iv : SpongeState Dg E C) {γ : Type}
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (c : (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).QueryCache) {z}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      ((simulateQ (duplexAdvImplLog (duplexSimulator P)) adv).run (SimState.init iv, []))).run c))
    {x y : SpongeState Dg E C} (hxy : z.2 (.inr x) = some y) :
    c (.inr x) = some y ∨ firstForward z.1.2.2 x = some y :=
  (runInv_of_mem_support P iv adv c hz).call x y hxy

end Cache

/-! ## The cost of a game whose adversary returns its transcript -/

/-- A bind meets a budget when it does with every member of a family that bounds its rest. -/
private theorem isQueryBound_bind_of_forall {ι : Type} {spec : OracleSpec ι} {β δ L B : Type}
    [Nonempty L] {canQuery : ι → B → Prop} {cost : ι → B → B} (Y : OracleComp spec β)
    (g : L → β → OracleComp spec δ) (g' : β → OracleComp spec δ)
    (hg : ∀ x M, (∀ l, IsQueryBound (g l x) M canQuery cost) → IsQueryBound (g' x) M canQuery cost)
    {N : B} (h : ∀ l, IsQueryBound (Y >>= g l) N canQuery cost) :
    IsQueryBound (Y >>= g') N canQuery cost := by
  induction Y using OracleComp.inductionOn generalizing N with
  | pure x => simpa using hg x N fun l => by simpa using h l
  | query_bind t k ih =>
    simp only [bind_assoc, isQueryBound_query_bind_iff] at h ⊢
    exact ⟨(h (Classical.arbitrary L)).1, fun u => ih u fun l => (h l).2 u⟩

/-- Logging the transcript keeps the cost, when the rest meets it after any transcript. -/
private theorem withinDuplexCost_logAdv {A : Type} (hashCost : Msg → ℕ) {γ δ : Type}
    (X : OracleComp (GameSpec A Msg Dg) γ) (l₀ : List (PermEntry A))
    (f : γ × List (PermEntry A) → OracleComp (DuplexGameSpec A Msg Dg) δ) {N : ℕ}
    (h : ∀ l, WithinDuplexCost hashCost (simulateQ advToGame X >>= fun a => f (a, l)) N) :
    WithinDuplexCost hashCost (simulateQ advToGame ((simulateQ logAdv X).run l₀) >>= f) N := by
  induction X using OracleComp.inductionOn generalizing l₀ N with
  | pure a => simpa using h l₀
  | query_bind t k ih =>
    simp only [WithinDuplexCost] at ih
    simp [WithinDuplexCost, logAdv, logReplyState, advToGame, isQueryBound_query_bind_iff] at h ⊢
    exact ⟨(h []).1, fun u => ih u _ fun l => (h l).2 u⟩

/-- **Returning the transcript keeps the cost of a game**, bounded for every transcript. -/
theorem withinDuplexCost_duplexGame_logged {A : Type} (hashCost : Msg → ℕ) {β γ δ : Type}
    (pre : OracleComp (RomSpec Msg Dg) β) (adv : β → OracleComp (GameSpec A Msg Dg) γ)
    (post : β → γ × List (PermEntry A) → OracleComp (DuplexRomSpec Msg Dg A) δ) {N : ℕ}
    (hN : ∀ l, WithinDuplexCost hashCost (duplexGame pre adv fun x a => post x (a, l)) N) :
    WithinDuplexCost hashCost (duplexGame pre (fun x => duplexLoggedAdversary (adv x)) post) N :=
  isQueryBound_bind_of_forall _ _ _ (fun _ _ h => withinDuplexCost_logAdv hashCost _ [] _ h) hN

end EthLib.Cryptography.Sponge
