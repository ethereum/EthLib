module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Steps

/-!
# Fresh leanXMSS proof, slice 1: deferring the hidden values (L5)

At fixed remaining cells, `G2` averaged over the hidden cells has the law of `G3`.

The route is the blueprint's: test to record at a fixed table, V1, then V2's projection.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## Reinterpreting the oracle-form queries -/

/-- The plain oracle of hidden cells. -/
abbrev PlainHid : OracleSpec HidDom := OracleSpec.ofFn fun _ : HidDom => Digest

/-- Fix the remaining cells at `gR` and drop the annotations of hidden reads. -/
noncomputable def restFixPlain (gR : RestTable) :
    QueryImpl QSpec (OracleComp (unifSpec + PlainHid))
  | .inl n => liftM ((unifSpec + PlainHid).query (.inl n))
  | .inr (.inl y) => liftM ((unifSpec + PlainHid).query (.inr y.1))
  | .inr (.inr r) => pure (gR r)

/-- Drop the annotations of hidden reads. -/
noncomputable def forgetHid : QueryImpl (unifSpec + HidSpec) (OracleComp (unifSpec + PlainHid))
  | .inl n => liftM ((unifSpec + PlainHid).query (.inl n))
  | .inr y => liftM ((unifSpec + PlainHid).query (.inr y.1))

/-- Forgetting the annotations after fixing the remaining cells fixes them without annotations. -/
theorem simulateQ_forgetHid_restFix {α : Type} (gR : RestTable) (X : OracleComp QSpec α) :
    simulateQ forgetHid (simulateQ (restFix gR) X) = simulateQ (restFixPlain gR) X := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) X
  rcases t with n | y | r <;> simp [restFix, restFixPlain, forgetHid]

/-- A hidden table answering the plain reads, after fixing the remaining cells, is the full table. -/
theorem simulateQ_answer_restFixPlain {α : Type} (gH : HidTable) (gR : RestTable)
    (X : OracleComp QSpec α) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn gH)) (simulateQ (restFixPlain gR) X) =
      simulateQ (tableAnswer (joinTable gH gR)) X := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) X
  rcases t with n | y | r <;> simp [restFixPlain, tableAnswer, unifFwdAnswerImpl, joinTable]
  rfl

/-- V2's base handler is the random oracle on the forgotten queries. -/
theorem simulateQ_annotatedBase {α : Type} (X : OracleComp (unifSpec + HidSpec) α) :
    simulateQ (annotatedBase fun _ : HidDom => Digest) X =
      simulateQ PlainHid.romImpl (simulateQ forgetHid X) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) X).symm
  rcases t with n | y <;> simp [forgetHid] <;> rfl

/-! ## Test to record, at a fixed table -/

/-- The run of `A'` through the oracle-form handler, as a program on table queries. -/
noncomputable def prog (test : Bool) (A : Adversary) (gR : RestTable) :
    OracleComp QSpec ((Forgery × Bool) × RunState) :=
  (simulateQ (implO test true) (advPrime A (publicKeyOfRest gR))).run RunState.init

/-- The recording handler at a fixed table. -/
noncomputable def implRec (g : Table) :
    QueryImpl (OracleWorld + SigningSpec) (StateT RunState ProbComp) :=
  (tableAnswer g).mapStateTBase (implO false true)

/-- The invariant of a recording run: a cached input at a hidden chain slot has its payload
recorded, and reveals only move forward (`RevealMono`). -/
def RecInv (g : Table) (s : RunState) : Prop :=
  (∀ x u, s.cache x = some u → ∀ h v,
    chainSlot (readParameter (M := Id) g) x = some (h, v) → s.hidden h = true → v ∈ s.recorded h) ∧
  RevealMono g s

/-- Some recorded payload is the hidden value of its cell. -/
noncomputable def recordedHit (gH : HidTable) (Y : HidDom → Finset Digest) : Bool :=
  @decide (∃ h, gH h ∈ Y h) (Classical.propDecidable _)

/-- A recording state seen as a testing state: `bad` is a recorded payload that hits. -/
noncomputable def recProj (g : Table) (s : RunState) : RunState :=
  { s with bad := recordedHit g.hid s.recorded, recorded := fun _ => ∅ }

/-! ### Steps at a fixed table -/

/-- The table's answers to the free table queries. -/
noncomputable def tabAnswer (g : Table) : QueryImpl TabSpec ProbComp := fun d => pure (g d)

theorem simulateQ_tableAnswer_qread_inr (g : Table) (s : RunState) (r : RestCell) :
    simulateQ (tableAnswer g) (qread s (.inr r)) = pure (g (.inr r)) := by
  change simulateQ (tableAnswer g) (liftM (QSpec.query (.inr (.inr r)))) = _
  rw [simulateQ_spec_query]
  rfl

theorem simulateQ_tableAnswer_qread' (g : Table) (s : RunState) (d : TabDom) :
    simulateQ (tableAnswer g) (qread s d) = pure (g d) := by
  rcases d with h | r
  · change simulateQ (tableAnswer g) (liftM (QSpec.query (.inr (.inl ⟨h, s.recorded h⟩)))) = _
    rw [simulateQ_spec_query]
    rfl
  · exact simulateQ_tableAnswer_qread_inr g s r

/-- At a fixed table the annotations of a step's reads do not matter. -/
theorem simulateQ_tableAnswer_qread_prog {α : Type} (g : Table) (s : RunState)
    (X : OracleComp TabSpec α) :
    simulateQ (tableAnswer g) (simulateQ (qread s) X) = simulateQ (tabAnswer g) X :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun d => simulateQ_tableAnswer_qread' g s d) X

theorem simulateQ_tableAnswer_sampleIn (g : Table) (α : Type) [SampleableType α] :
    simulateQ (tableAnswer g) (sampleIn α) = $ᵗ α := by
  rw [sampleIn, tableAnswer]
  erw [QueryImpl.simulateQ_add_liftComp_left]
  simp

/-- `RecInv` survives a step that keeps `c_A`, the reveals, the selections and the snapshots, and
grows the records. -/
theorem RecInv.mono {g : Table} {s s' : RunState} (h : RecInv g s)
    (hcache : s'.cache = s.cache) (hsig : s'.signedAt = s.signedAt)
    (htop : s'.topRevealed = s.topRevealed) (hsel : s'.sel = s.sel) (hsnap : s'.snap = s.snap)
    (hrec : ∀ h, s.recorded h ⊆ s'.recorded h) : RecInv g s' := by
  obtain ⟨c, d1, d2, d3⟩ := h
  have hid : ∀ h, s'.hidden h = s.hidden h := fun h => by
    unfold RunState.hidden RunState.reveal
    rw [hsig, htop]
  exact ⟨fun x u hx h v hv hh => hrec h (c x u (hcache ▸ hx) h v hv (hid h ▸ hh)),
    fun e he => hsnap ▸ d1 e (hsig ▸ he), fun e he => hsnap ▸ d2 e (hsel ▸ he),
    fun b xt hb => d3 b xt (htop ▸ hb)⟩

/-- `RecInv` survives writing a fresh answer whose input, if a hidden probe, is recorded. -/
theorem RecInv.cacheQuery {g : Table} {s : RunState} (h : RecInv g s) (x : HashInput)
    (u : HashOutput)
    (hx : ∀ h v, chainSlot (readParameter (M := Id) g) x = some (h, v) → s.hidden h = true →
      v ∈ s.recorded h) :
    RecInv g { s with cache := s.cache.cacheQuery x u } := by
  obtain ⟨c, d⟩ := h
  refine ⟨fun x' u' hx' h v hv hh => ?_, d⟩
  by_cases same : x' = x
  · subst same
    exact hx h v hv hh
  · rw [QueryCache.cacheQuery_of_ne _ _ same] at hx'
    exact c x' u' hx' h v hv hh

theorem tableAnswer_rest (g : Table) (r : RestCell) :
    tableAnswer g (.inr (.inr r)) = pure (g (.inr r)) := rfl

/-- One recording step keeps the invariant.

The reveal part is `revealMono_step`; the hidden set only shrinks by
`RevealMono.hidden_of_step`, so an entry recorded while hidden stays covered. -/
theorem recordStep_inv (g : Table) :
    ∀ t s, RecInv g s → ∀ y ∈ support (((implRec g) t).run s), RecInv g y.2 := by
  intro t s hs y hy
  change y ∈ support (simulateQ (tableAnswer g) ((implO false true t).run s)) at hy
  have mono := revealMono_step g (tableAnswer g) (tableAnswer_rest g) false true t s hs.2 y hy
  rcases t with (n | x) | req
  · -- A coin query changes no state.
    simp [implO] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact hs
  · -- A hash query.
    simp only [implO, hashStep, StateT.run, StateT.mk, simulateQ_bind] at hy
    erw [simulateQ_tableAnswer_qread_inr, pure_bind] at hy
    rcases hc : s.cache x with _ | u <;>
      rcases hp : Option.filter (fun hv => s.hidden hv.1)
        (chainSlot (g (Sum.inr RestCell.parameter)) x) with _ | ⟨h, v⟩
    · -- Cold and not a probe: keygen's answer, or a fresh write at an unhidden slot.
      simp [hc, hp] at hy
      obtain ⟨o, -, hy⟩ := hy
      have hs' : RecInv g { s with bad := s.bad || false } := hs.mono rfl rfl rfl rfl rfl
        fun _ => subset_rfl
      cases o with
      | some u =>
        simp at hy
        subst hy
        exact hs'
      | none =>
        simp [simulateQ_tableAnswer_sampleIn] at hy
        obtain ⟨u, -, rfl⟩ := hy
        refine hs'.cacheQuery x u fun h v hv hh => ?_
        have : Option.filter (fun hv => s.hidden hv.1) (chainSlot (g (Sum.inr RestCell.parameter)) x)
            = some (h, v) := by
          change chainSlot (readParameter (M := Id) g) x = some (h, v) at hv
          simp [readParameter] at hv
          simp [hv, show s.hidden h = true from hh]
        rw [hp] at this
        cases this
    · -- A cold probe: its payload is recorded where its fresh answer is written.
      simp [hc, hp] at hy
      obtain ⟨u, -, rfl⟩ := hy
      have hs' : RecInv g { s with
          probes := s.probes + 1
          recorded := Function.update s.recorded h (insert v (s.recorded h))
          bad := s.bad || false } :=
        hs.mono rfl rfl rfl rfl rfl fun h' => by
          by_cases e : h' = h
          · subst e
            simp [Finset.subset_insert]
          · simp [Function.update_of_ne e]
      refine hs'.cacheQuery x u fun h' v' hv hh => ?_
      have hfilt := hp
      rw [Option.filter_eq_some_iff] at hfilt
      change chainSlot (readParameter (M := Id) g) x = some (h', v') at hv
      simp only [readParameter] at hv
      rw [hv] at hfilt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfilt.1)
      simp
    · -- A cache hit that is not a probe changes nothing.
      simp [hc, hp] at hy
      subst hy
      exact hs
    · -- A cache hit that is a probe records its payload again.
      simp [hc, hp] at hy
      subst hy
      exact hs.mono rfl rfl rfl rfl rfl fun h' => by
        by_cases e : h' = h
        · subst e
          simp [Finset.subset_insert]
        · simp [Function.update_of_ne e]
  · -- A signing request.
    obtain ⟨-, hrec, -, -, hsig, -, htop, hcache⟩ :=
      signStep_support g (tableAnswer g) (tableAnswer_rest g) req s y hy
    refine ⟨fun x u hx h v hv hh => ?_, mono⟩
    by_cases same : y.2.cache x = s.cache x
    · rw [hrec]
      exact hs.1 x u (same ▸ hx) h v hv (hs.2.hidden_of_step (fun e he => (hsig e he).1) htop h hh)
    · obtain ⟨-, w, rfl⟩ := hcache x same
      change chainSlot (g (Sum.inr RestCell.parameter)) _ = some (h, v) at hv
      rw [chainSlot_encodingInput] at hv
      cases hv

/-- One recording step, seen through `recProj`, is one testing step. -/
theorem recordStep_proj (g : Table) :
    ∀ t s, RecInv g s →
      Prod.map id (recProj g) <$> ((implRec g) t).run s = ((implAt true g) t).run (recProj g s) := by
  sorry

theorem recProj_init (g : Table) : recProj g RunState.init = RunState.init := by
  simp [recProj, recordedHit, RunState.init]

/-- Test to record: the testing run is the recording run seen through `recProj`. -/
theorem record_lockstep {α : Type} (g : Table) (oa : OracleComp (OracleWorld + SigningSpec) α) :
    Prod.map id (recProj g) <$> (simulateQ (implRec g) oa).run RunState.init =
      (simulateQ (implAt true g) oa).run RunState.init := by
  have h := map_run_simulateQ_eq_of_query_map_eq_inv' (implRec g) (implAt true g) (RecInv g)
    (recProj g) (recordStep_inv g) (recordStep_proj g) oa RunState.init
    ⟨fun x u hx => by simp [RunState.init] at hx, RevealMono.init g⟩
  rwa [recProj_init] at h

/-! ## `finalize` at a fixed table -/

theorem simulateQ_tableAnswer_qread (g : Table) (s : RunState) (h : HidDom) :
    simulateQ (tableAnswer g) (qread s (.inl h)) = pure (g.hid h) := by
  change simulateQ (tableAnswer g) (liftM (QSpec.query (.inr (.inl ⟨h, s.recorded h⟩)))) = _
  rw [simulateQ_spec_query]
  rfl

theorem simulateQ_tableAnswer_mapM (g : Table) (s : RunState) (l : List HidDom) :
    simulateQ (tableAnswer g) (l.mapM fun h =>
        (fun v => (h, v)) <$> (qread s (.inl h) : OracleComp QSpec Digest)) =
      pure (l.map fun h => (h, g.hid h)) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_map, ih, List.map_cons, pure_bind,
      simulateQ_pure]
    rw [simulateQ_tableAnswer_qread]
    simp

theorem simulateQ_tableAnswer_finalize {α : Type} (g : Table) (z : α × RunState) :
    simulateQ (tableAnswer g) (finalize z) = pure (z, allHid.map fun h => (h, g.hid h)) := by
  simp only [finalize, simulateQ_bind, simulateQ_pure, simulateQ_tableAnswer_mapM, pure_bind]

/-- The observation of L5: `A'`'s output, a recorded payload that hits, and the probes. -/
noncomputable def obsOf {α : Type} (w : (α × RunState) × List (HidDom × Digest)) :
    α × Bool × Nat :=
  (w.1.1, @decide (∃ p ∈ w.2, p.2 ∈ w.1.2.recorded p.1) (Classical.propDecidable _), w.1.2.probes)

theorem obsOf_table {α : Type} (gH : HidTable) (z : α × RunState) :
    obsOf (z, allHid.map fun h => (h, gH h)) =
      (z.1, recordedHit gH z.2.recorded, z.2.probes) := by
  simp only [obsOf, recordedHit, Prod.mk.injEq, true_and, and_true]
  exact decide_eq_decide.mpr (by simp [allHid])

/-! ## The flag of `G3` -/

/-- L5 step 4b-(b): at the end of `G3`, V2's flag is a recorded payload that hits.

This is the frozen-`Y` invariant: a hidden cell is read only once exposed, and `Y_h` grows only
while `h` is hidden. -/
theorem G3_flag_eq (A : Adversary) (gR : RestTable) :
    ∀ w ∈ support (G3 A gR), w.2.2.1 = (obsOf w.1).2.1 := by
  sorry

/-! ## L5 -/

/-- L5: at fixed remaining cells, `G2` averaged over the hidden cells is `G3`.

The observations are `A'`'s output, `bad` (`G3`'s flag) and the number of probes. -/
theorem G2_eq_G3 (A : Adversary) (gR : RestTable) :
    ∀ y, Pr{let u ← (fun z : (Forgery × Bool) × RunState => (z.1, z.2.bad, z.2.probes)) <$>
      ($ᵗ HidTable >>= fun gH =>
        (simulateQ (implAt true (joinTable gH gR)) (advPrime A (publicKeyOfRest gR))).run
          RunState.init)}[u = y] =
    Pr{let u ← (fun w => (w.1.1.1, w.2.2.1, w.1.1.2.probes)) <$> G3 A gR}[u = y] := by
  classical
  let _ : MeasurableSpace ((Forgery × Bool) × Bool × Nat) := ⊤
  have hdisc : DiscreteMeasurableSpace ((Forgery × Bool) × Bool × Nat) := ⟨fun _ => trivial⟩
  set oa := advPrime A (publicKeyOfRest gR)
  set impl := (restFixPlain gR).mapStateTBase (implO false true)
  set post : ((Forgery × Bool) × RunState) → OracleComp (unifSpec + PlainHid) _ :=
    fun z => obsOf <$> simulateQ (restFixPlain gR) (finalize z)
  -- V1 on the recording program, with `finalize` as the observation.
  have v1 := lazyTable_run_eq_average (R := fun _ : HidDom => Digest) impl post oa RunState.init
  -- The left side: test to record, then evaluate `finalize` at the table.
  have left : (fun z : (Forgery × Bool) × RunState => (z.1, z.2.bad, z.2.probes)) <$>
      ($ᵗ HidTable >>= fun gH =>
        (simulateQ (implAt true (joinTable gH gR)) oa).run RunState.init) =
      $ᵗ HidTable >>= fun gH => (simulateQ (atTable impl gH) oa).run RunState.init >>=
        fun x => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn gH)) (post x) := by
    rw [map_bind]
    refine bind_congr fun gH => ?_
    rw [← record_lockstep, Functor.map_map]
    simp only [implRec, atTable, impl, post, ← QueryImpl.simulateQ_mapStateTBase_run,
      simulateQ_answer_restFixPlain, simulateQ_map, simulateQ_tableAnswer_finalize, map_pure,
      obsOf_table]
    simp only [map_eq_bind_pure_comp]
    refine bind_congr fun z => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, recProj]
  -- The right side: the flag is the observation, then V2's projection and forgetting.
  have right : (fun w => (w.1.1.1, w.2.2.1, w.1.1.2.probes)) <$> G3 A gR =
      (simulateQ PlainHid.romImpl ((simulateQ impl oa).run RunState.init >>= post)).run' ∅ := by
    have flag : (fun w => (w.1.1.1, w.2.2.1, w.1.1.2.probes)) <$> G3 A gR =
        (fun w => obsOf w.1) <$> G3 A gR := by
      simp only [map_eq_bind_pure_comp]
      refine bind_congr_of_forall_mem_support _ fun w hw => ?_
      simp only [Function.comp_apply, G3_flag_eq A gR w hw, obsOf]
    rw [flag, G3]
    have proj := annotated_run_proj (fun _ : HidDom => Digest)
      (simulateQ (restFix gR) (prog false A gR >>= finalize)) ∅ (false, 0)
    calc _ = (fun w => obsOf w.1) <$> (Prod.map id Prod.fst <$>
          (simulateQ (annotated fun _ : HidDom => Digest)
            (simulateQ (restFix gR) (prog false A gR >>= finalize))).run (∅, (false, 0))) := by
          simp only [Functor.map_map, Prod.map_fst, id_eq, prog]
      _ = _ := by
          rw [proj, simulateQ_annotatedBase, simulateQ_forgetHid_restFix]
          have hX : (simulateQ impl oa).run RunState.init =
              simulateQ (restFixPlain gR) (prog false A gR) :=
            (QueryImpl.simulateQ_mapStateTBase_run _ _ _ _).symm
          have hpost : simulateQ (restFixPlain gR) (prog false A gR) >>= post =
              obsOf <$> simulateQ (restFixPlain gR) (prog false A gR >>= finalize) := by
            simp only [post, simulateQ_bind, map_bind]
          rw [hX, hpost, simulateQ_map]
          simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  intro y
  rw [left, right]
  exact (EvalDistEq.of_evalDist_eq v1).symm.prEvent_eq (· = y)

end XmssSecurity.Fresh
