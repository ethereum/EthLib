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

theorem recordedHit_insert (gH : HidTable) (Y : HidDom → Finset Digest) (h : HidDom) (v : Digest) :
    recordedHit gH (Function.update Y h (insert v (Y h))) = (recordedHit gH Y || decide (gH h = v)) := by
  unfold recordedHit
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨h', hh'⟩
    by_cases e : h' = h
    · subst e
      simp only [Function.update_self, Finset.mem_insert] at hh'
      rcases hh' with hv | hv
      · exact Or.inr hv
      · exact Or.inl ⟨h', hv⟩
    · simp only [Function.update_of_ne e] at hh'
      exact Or.inl ⟨h', hh'⟩
  · rintro (⟨h', hh'⟩ | hv)
    · refine ⟨h', ?_⟩
      by_cases e : h' = h
      · subst e; simp [hh']
      · simpa [Function.update_of_ne e] using hh'
    · exact ⟨h, by simp [hv]⟩

theorem recordedHit_insert_of_mem (gH : HidTable) (Y : HidDom → Finset Digest) (h : HidDom)
    (v : Digest) (hv : v ∈ Y h) :
    recordedHit gH (Function.update Y h (insert v (Y h))) = recordedHit gH Y := by
  rw [Finset.insert_eq_of_mem hv, Function.update_eq_self]

/-- The scan touches only `c_A`, so it commutes with `recProj`. -/
theorem scanTrials_recProj (g : Table) (P : PublicParameter) (a : LeafIndex) (m : Message)
    (base : Randomness) : ∀ fuel t s,
      (scanTrials P a m base fuel t).run (recProj g s) =
        Prod.map id (recProj g) <$> (scanTrials P a m base fuel t).run s
  | 0, t, s => by simp [scanTrials]
  | fuel + 1, t, s => by
    simp only [scanTrials, StateT.run_bind, map_bind]
    set x0 := encodingInput P a (m, base + BitVec.ofNat randomnessBits t)
    have hco : (cacheOrFresh x0).run (recProj g s) = Prod.map id (recProj g) <$> (cacheOrFresh x0).run s := by
      change (match (recProj g s).cache x0 with
        | some u => pure (u, recProj g s)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, { recProj g s with cache := (recProj g s).cache.cacheQuery x0 u })) =
        Prod.map id (recProj g) <$> (match s.cache x0 with
        | some u => pure (u, s)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, { s with cache := s.cache.cacheQuery x0 u }))
      cases hc : s.cache x0 with
      | some u => simp [recProj, hc]
      | none => simp [recProj, hc]
    rw [hco, bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨u, s'⟩ := z
    simp only [Prod.map, id]
    cases hd : TargetSum.decodeDigest (truncateHash u) with
    | some x => simp
    | none => exact scanTrials_recProj g P a m base fuel (t + 1) s'

/-- The scan reads and writes neither the flag nor the records. -/
theorem scanTrials_frame (P : PublicParameter) (a : LeafIndex) (m : Message) (base : Randomness) :
    ∀ fuel t c l sn se sa tr bd pr rc bd' rc',
      (scanTrials P a m base fuel t).run (RunState.mk c l sn se sa tr bd' pr rc') =
        Prod.map id (fun z : RunState => { z with bad := bd', recorded := rc' }) <$>
          (scanTrials P a m base fuel t).run (RunState.mk c l sn se sa tr bd pr rc)
  | 0, t, c, l, sn, se, sa, tr, bd, pr, rc, bd', rc' => by simp [scanTrials]
  | fuel + 1, t, c, l, sn, se, sa, tr, bd, pr, rc, bd', rc' => by
    simp only [scanTrials, StateT.run_bind, map_bind]
    set x0 := encodingInput P a (m, base + BitVec.ofNat randomnessBits t)
    have hco : (cacheOrFresh x0).run (RunState.mk c l sn se sa tr bd' pr rc') =
        Prod.map id (fun z : RunState => { z with bad := bd', recorded := rc' }) <$>
          (cacheOrFresh x0).run (RunState.mk c l sn se sa tr bd pr rc) := by
      change (match c x0 with
        | some u => pure (u, RunState.mk c l sn se sa tr bd' pr rc')
        | none => do
          let u ← sampleIn HashOutput
          pure (u, RunState.mk (c.cacheQuery x0 u) l sn se sa tr bd' pr rc')) =
        Prod.map id (fun z : RunState => { z with bad := bd', recorded := rc' }) <$> (match c x0 with
        | some u => pure (u, RunState.mk c l sn se sa tr bd pr rc)
        | none => do
          let u ← sampleIn HashOutput
          pure (u, RunState.mk (c.cacheQuery x0 u) l sn se sa tr bd pr rc))
      cases c x0 <;> simp
    rw [hco, bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨u, ⟨c', l', sn', se', sa', tr', bd'', pr', rc''⟩⟩ := z
    simp only [Prod.map, id]
    cases hd : TargetSum.decodeDigest (truncateHash u) with
    | some x => simp
    | none =>
      have := scanTrials_frame P a m base fuel (t + 1) c' l' sn' se' sa' tr' bd'' pr' rc'' bd' rc'
      simpa using this

theorem scanTrials_frame' (P : PublicParameter) (a : LeafIndex) (m : Message) (base : Randomness)
    (fuel t : Nat) (c : QueryCache HashSpec) l sn se sa tr bd pr rc bd' rc' :
    scanTrials P a m base fuel t (RunState.mk c l sn se sa tr bd' pr rc') =
      Prod.map id (fun z : RunState => { z with bad := bd', recorded := rc' }) <$>
        scanTrials P a m base fuel t (RunState.mk c l sn se sa tr bd pr rc) :=
  scanTrials_frame P a m base fuel t c l sn se sa tr bd pr rc bd' rc'

/-- At a fixed table a signing step neither reads nor writes the flag or the records, so it
commutes with `recProj`. -/
theorem signStep_recProj (g : Table) (req : SignRequest) (s : RunState) :
    simulateQ (tableAnswer g) ((signStep req).run (recProj g s)) =
      Prod.map id (recProj g) <$> simulateQ (tableAnswer g) ((signStep req).run s) := by
  simp only [signStep, StateT.run, StateT.mk]
  have h' : ((recProj g s).snap req.leafIndex).isSome = (s.snap req.leafIndex).isSome := rfl
  by_cases hsa : (s.snap req.leafIndex).isSome
  · simp only [h', hsa, ite_true, simulateQ_pure, map_pure]
    rfl
  · simp only [h', hsa, Bool.false_eq_true, ite_false, simulateQ_bind, map_bind]
    erw [simulateQ_tableAnswer_qread_inr]
    simp only [pure_bind]
    refine bind_congr fun base => ?_
    simp only [recProj]
    rw [scanTrials_frame' _ _ _ _ _ _ _ _ _ _ _ _ s.bad _ s.recorded, simulateQ_map, bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun z hz => ?_
    obtain ⟨hz1, -, -⟩ := scanTrials_fields _ _ _ _ _ _ _ _ (support_simulateQ_subset _ _ hz)
    have hrec : z.2.recorded = s.recorded := by rw [hz1]
    obtain ⟨found, s2⟩ := z
    simp only [Prod.map, id] at hrec ⊢
    rw [simulateQ_tableAnswer_qread_prog, simulateQ_tableAnswer_qread_prog]
    refine bind_congr fun tops => ?_
    rcases found with _ | ⟨ρ, D, x⟩ <;> rcases tops with _ | ⟨ρt, xt⟩ <;>
      simp [recProj, hrec, simulateQ_tableAnswer_qread_prog]

/-- A recording hash step, seen through `recProj`, is a testing hash step. -/
theorem hashStep_recProj (g : Table) (x : HashInput) (s : RunState) (hs : RecInv g s) :
    Prod.map id (recProj g) <$> simulateQ (tableAnswer g) ((hashStep false true x).run s) =
      simulateQ (tableAnswer g) ((hashStep true true x).run (recProj g s)) := by
  have hh : (recProj g s).hidden = s.hidden := rfl
  have hc' : (recProj g s).cache = s.cache := rfl
  simp only [hashStep, StateT.run, StateT.mk, simulateQ_bind, hh, hc']
  erw [simulateQ_tableAnswer_qread_inr]
  simp only [pure_bind]
  rcases hc : s.cache x with _ | u <;>
    rcases hp : Option.filter (fun hv => s.hidden hv.1)
      (chainSlot (g (Sum.inr RestCell.parameter)) x) with _ | ⟨h, v⟩
  · -- Cold and not a probe: both decide `KI` from the table and write the same fresh answer.
    simp [hp, simulateQ_tableAnswer_qread_prog, map_bind]
    refine bind_congr fun o => ?_
    cases o <;> simp [recProj, simulateQ_tableAnswer_sampleIn]
  · -- A cold probe: recording its payload is testing it against the hidden value.
    simp [hp, simulateQ_tableAnswer_sampleIn]
    erw [simulateQ_tableAnswer_qread']
    simp only [pure_bind]
    congr 1
    funext a
    simp [recProj, recordedHit_insert, Table.hid]
    exact congrArg _ (decide_eq_decide.mpr Iff.rfl)
  · simp [hp, recProj]
  · -- A warm probe: its payload was recorded at its cold write.
    obtain ⟨hslot, hhid⟩ := Option.filter_eq_some_iff.mp hp
    have hmem : v ∈ s.recorded h := hs.1 x u hc h v hslot hhid
    simp [hp, recProj, recordedHit_insert_of_mem _ _ _ _ hmem]

/-- One recording step, seen through `recProj`, is one testing step. -/
theorem recordStep_proj (g : Table) :
    ∀ t s, RecInv g s →
      Prod.map id (recProj g) <$> ((implRec g) t).run s = ((implAt true g) t).run (recProj g s) := by
  intro t s hs
  change Prod.map id (recProj g) <$> simulateQ (tableAnswer g) ((implO false true t).run s) =
    simulateQ (tableAnswer g) ((implO true true t).run (recProj g s))
  rcases t with (n | x) | req
  · simp [implO]
  · exact hashStep_recProj g x s hs
  · exact (signStep_recProj g req s).symm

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

/-- V2's state in `G3`: the lazy cache of hidden values, the flag and the charge. -/
abbrev AnnState := PlainHid.QueryCache × (Bool × ℝ≥0∞)

/-- Some cached hidden value lies in its record. -/
noncomputable def cachedHit (Y : HidDom → Finset Digest) (c : PlainHid.QueryCache) : Bool :=
  @decide (∃ h v, c h = some v ∧ v ∈ Y h) (Classical.propDecidable _)

/-- V2's state at fixed records `Y`: cached cells satisfy `E`, and the flag is `cachedHit`. -/
def FlagInv (Y : HidDom → Finset Digest) (E : HidDom → Prop) (q : AnnState) : Prop :=
  (∀ h, (q.1 h).isSome → E h) ∧ q.2.1 = cachedHit Y q.1

/-- A query that keeps `FlagInv Y E`: a coin, or a hidden read of a cell in `E` annotated by
its record. -/
def Allowed (Y : HidDom → Finset Digest) (E : HidDom → Prop) :
    (unifSpec + HidSpec).Domain → Prop
  | .inl _ => True
  | .inr y => y.2 = Y y.1 ∧ E y.1

theorem cachedHit_cacheQuery (Y : HidDom → Finset Digest) (c : PlainHid.QueryCache) (h : HidDom)
    (u : Digest) (hc : c h = none) :
    cachedHit Y (c.cacheQuery h u) = (cachedHit Y c || decide (u ∈ Y h)) := by
  unfold cachedHit
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨h', v, hv, hY⟩
    by_cases e : h' = h
    · subst e
      rw [QueryCache.cacheQuery_self] at hv
      cases hv
      exact Or.inr hY
    · rw [QueryCache.cacheQuery_of_ne _ _ e] at hv
      exact Or.inl ⟨h', v, hv, hY⟩
  · rintro (⟨h', v, hv, hY⟩ | hY)
    · have e : h' ≠ h := by rintro rfl; rw [hc] at hv; cases hv
      exact ⟨h', v, by rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hv, hY⟩
    · exact ⟨h, u, QueryCache.cacheQuery_self _ _ _, hY⟩

/-- One step of V2's handler keeps `FlagInv` at an allowed query. -/
theorem flagInv_annotated (Y : HidDom → Finset Digest) (E : HidDom → Prop) :
    ∀ t, Allowed Y E t → ∀ q, FlagInv Y E q →
      ∀ z ∈ support (((annotated fun _ : HidDom => Digest) t).run q), FlagInv Y E z.2 := by
  intro t ht q hq z hz
  rw [annotated, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, hq'⟩ := hz
  rcases t with n | ⟨h, Y'⟩
  · change (z.1, z.2.1) ∈ support ((unifFwdImpl PlainHid n).run q.1) at hz
    simp [unifFwdImpl] at hz
    obtain ⟨z1, c, f, p⟩ := z
    simp only at hz hq' ⊢
    subst hz
    simp only [annotatedUpdate] at hq'
    rw [hq']
    exact hq
  · change (z.1, z.2.1) ∈ support ((PlainHid.randomOracle h).run q.1) at hz
    rw [randomOracle.run_eq] at hz
    obtain ⟨hY, hE⟩ := ht
    simp only at hY hE
    subst hY
    obtain ⟨z1, c, f, p⟩ := z
    obtain ⟨c0, f0, p0⟩ := q
    obtain ⟨hq1, hq2⟩ := hq
    simp only at hz hq' hq1 hq2 ⊢
    cases hc : c0 h with
    | some u =>
      rw [hc] at hz
      simp at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [annotatedUpdate, hc] at hq'
      obtain ⟨rfl, -⟩ := hq'
      exact ⟨hq1, hq2⟩
    | none =>
      rw [hc] at hz
      simp at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [annotatedUpdate, hc] at hq'
      obtain ⟨rfl, -⟩ := hq'
      refine ⟨fun h' hh' => ?_, ?_⟩
      · by_cases e : h' = h
        · subst e; exact hE
        · rw [QueryCache.cacheQuery_of_ne _ _ e] at hh'
          exact hq1 h' hh'
      · simp only
        rw [cachedHit_cacheQuery _ _ _ _ hc, hq2]

/-- `FlagInv` over a run whose queries are all allowed. -/
theorem flagInv_run (Y : HidDom → Finset Digest) (E : HidDom → Prop) {α : Type}
    {W : OracleComp (unifSpec + HidSpec) α} (hW : AllQueriesSatisfy W (Allowed Y E)) {q : AnnState}
    (hq : FlagInv Y E q) {z : α × AnnState}
    (hz : z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) W).run q)) :
    FlagInv Y E z.2 :=
  hW.holds_of_mem_support_run_simulateQ (FlagInv Y E) (flagInv_annotated Y E) hq hz

theorem FlagInv.mono {Y : HidDom → Finset Digest} {E E' : HidDom → Prop} {q : AnnState}
    (hq : FlagInv Y E q) (hE : ∀ h, E h → E' h) : FlagInv Y E' q :=
  ⟨fun h hh => hE h (hq.1 h hh), hq.2⟩

/-- Recording at a cell outside `E`, hence uncached, keeps the flag. -/
theorem FlagInv.record {Y : HidDom → Finset Digest} {E : HidDom → Prop} {q : AnnState}
    (hq : FlagInv Y E q) (h : HidDom) (v : Digest) (hh : ¬E h) :
    FlagInv (Function.update Y h (insert v (Y h))) E q := by
  refine ⟨hq.1, hq.2.trans ?_⟩
  have hc : q.1 h = none := by
    cases hc : q.1 h with
    | none => rfl
    | some w => exact (hh (hq.1 h (by simp [hc]))).elim
  unfold cachedHit
  refine decide_eq_decide.mpr ⟨fun ⟨h', w, hw, hY⟩ => ⟨h', w, hw, ?_⟩, fun ⟨h', w, hw, hY⟩ => ⟨h', w, hw, ?_⟩⟩
  · by_cases e : h' = h
    · subst e; simp [hY]
    · simpa [Function.update_of_ne e] using hY
  · by_cases e : h' = h
    · subst e; rw [hc] at hw; cases hw
    · simpa [Function.update_of_ne e] using hY

/-- Allowed queries of the oracle form, before the remaining cells are fixed. -/
def AllowedQ (Y : HidDom → Finset Digest) (E : HidDom → Prop) : QSpec.Domain → Prop
  | .inl _ => True
  | .inr (.inl y) => y.2 = Y y.1 ∧ E y.1
  | .inr (.inr _) => True

theorem AllQueriesSatisfy.restFix {α : Type} (gR : RestTable) {Y : HidDom → Finset Digest}
    {E : HidDom → Prop} {Z : OracleComp QSpec α} (hZ : AllQueriesSatisfy Z (AllowedQ Y E)) :
    AllQueriesSatisfy (simulateQ (restFix gR) Z) (Allowed Y E) :=
  hZ.simulateQ fun t ht => by
    rcases t with n | y | r
    · exact (allQueriesSatisfy_query_iff (spec := unifSpec + HidSpec) (.inl n) _).2 trivial
    · exact (allQueriesSatisfy_query_iff (spec := unifSpec + HidSpec) (.inr y) _).2 ht
    · exact allQueriesSatisfy_pure _ _

/-- Hidden reads annotated by the records `Y`. -/
noncomputable def annotY (Y : HidDom → Finset Digest) :
    QueryImpl (HidDom →ₒ Digest) (OracleComp (unifSpec + HidSpec)) :=
  fun h => liftM ((unifSpec + HidSpec).query (.inr ⟨h, Y h⟩))

/-- Fixing the remaining cells of a program on table reads is reading them from `gR`, then
annotating the hidden reads. -/
theorem restFix_qread {α : Type} (gR : RestTable) (s : RunState) (K : OracleComp TabSpec α) :
    simulateQ (restFix gR) (simulateQ (qread s) K) =
      simulateQ (annotY s.recorded) (simulateQ (restRead gR) K) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext d
  rcases d with h | r
  · simp [QueryImpl.apply_compose, qread, restRead, restFix, annotY]
  · simp [QueryImpl.apply_compose, qread, restRead, restFix]

theorem AllQueriesSatisfy.annotY {α : Type} (Y : HidDom → Finset Digest) {E : HidDom → Prop}
    {V : OracleComp (HidDom →ₒ Digest) α} (hV : AllQueriesSatisfy V E) :
    AllQueriesSatisfy (simulateQ (annotY Y) V) (Allowed Y E) :=
  hV.simulateQ fun h hh =>
    (allQueriesSatisfy_query_iff (spec := unifSpec + HidSpec) (.inr ⟨h, Y h⟩) _).2 ⟨rfl, hh⟩

theorem allQueriesSatisfy_sequenceFin {ι : Type} {spec : OracleSpec ι} {α : Type} {P : ι → Prop} :
    ∀ {n : Nat} (f : Fin n → OracleComp spec α), (∀ i, AllQueriesSatisfy (f i) P) →
      AllQueriesSatisfy (EthLib.Cryptography.HashSig.sequenceFin f) P
  | 0, f, _ => allQueriesSatisfy_pure _ _
  | n + 1, f, hf => by
    unfold EthLib.Cryptography.HashSig.sequenceFin
    exact allQueriesSatisfy_bind (hf 0) fun _ =>
      allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun i => hf i.succ) fun _ =>
        allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_tabQuery (P : TabDom → Prop) (d : TabDom) (hd : P d) :
    AllQueriesSatisfy (tabQuery d) P :=
  (allQueriesSatisfy_query_iff (spec := TabSpec) d P).2 hd

theorem allQueriesSatisfy_nodeValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (n : Nat)
    (j : MerkleNode) : AllQueriesSatisfy (nodeValue tabQuery n j) P := by
  rcases n with _ | n
  · simp only [nodeValue, readCell, map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
      allQueriesSatisfy_pure _ _
  · simp only [nodeValue, readCell, map_eq_bind_pure_comp]
    split
    · exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
        allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_topNodeValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (n : Nat)
    (j : TopNode) : AllQueriesSatisfy (topNodeValue tabQuery n j) P := by
  rcases n with _ | n
  · simp only [topNodeValue, readCell, map_eq_bind_pure_comp]
    exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
      allQueriesSatisfy_pure _ _
  · simp only [topNodeValue, readCell, map_eq_bind_pure_comp]
    split
    · exact allQueriesSatisfy_bind (allQueriesSatisfy_tabQuery P _ (hP _)) fun _ =>
        allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_chainValue (P : TabDom → Prop) (hP : ∀ r, P (.inr r)) (c : ChainId)
    (μ : Digit) (hμ : ∀ h : μ.val < chainLength - 1, P (.inl (c, ⟨μ.val, h⟩))) :
    AllQueriesSatisfy (chainValue tabQuery c μ) P := by
  unfold chainValue readHid
  split
  · exact allQueriesSatisfy_tabQuery P _ (hμ ‹_›)
  · exact allQueriesSatisfy_tabQuery P _ (hP _)

/-- The hidden cells a signature reads: chain `i` of leaf `a` at step `x i`, and of its top key
at step `xt i`. -/
def SigReads (a : LeafIndex) (x xt : Encoding) : TabDom → Prop
  | .inl h => (∃ i, h.1 = .inl (a, i) ∧ h.2.val = (x i).val) ∨
      (∃ i, h.1 = .inr (topKeyOf a, i) ∧ h.2.val = (xt i).val)
  | .inr _ => True

theorem allQueriesSatisfy_buildSig (a : LeafIndex) (ρ : Randomness) (x : Encoding)
    (ρt : Randomness) (xt : Encoding) :
    AllQueriesSatisfy (buildSig tabQuery a ρ x ρt xt) (SigReads a x xt) := by
  have hR : ∀ r, SigReads a x xt (.inr r) := fun _ => trivial
  unfold buildSig
  refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun i =>
    allQueriesSatisfy_chainValue _ hR _ _ fun _ => Or.inl ⟨i, rfl, rfl⟩) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
    allQueriesSatisfy_nodeValue _ hR _ _) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun i =>
    allQueriesSatisfy_chainValue _ hR _ _ fun _ => Or.inr ⟨i, rfl, rfl⟩) fun _ => ?_
  refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ fun _ =>
    allQueriesSatisfy_topNodeValue _ hR _ _) fun _ => ?_
  exact allQueriesSatisfy_pure _ _

/-- Read at a state, a program's table reads are allowed if its hidden reads are in `E`. -/
theorem AllQueriesSatisfy.qread {α : Type} (s : RunState) {E : HidDom → Prop} {P : TabDom → Prop}
    (hPE : ∀ h, P (.inl h) → E h) {K : OracleComp TabSpec α} (hK : AllQueriesSatisfy K P) :
    AllQueriesSatisfy (simulateQ (qread s) K) (AllowedQ s.recorded E) :=
  hK.simulateQ fun d hd => by
    rcases d with h | r
    · exact (allQueriesSatisfy_query_iff (spec := QSpec) (.inr (.inl ⟨h, s.recorded h⟩)) _).2
        ⟨rfl, hPE h hd⟩
    · exact (allQueriesSatisfy_query_iff (spec := QSpec) (.inr (.inr r)) _).2 trivial

theorem allQueriesSatisfy_sampleIn (P : QSpec.Domain → Prop) (hP : ∀ n, P (.inl n)) (α : Type)
    [SampleableType α] : AllQueriesSatisfy (sampleIn α) P := by
  unfold sampleIn liftComp
  exact (allQueriesSatisfy_of_forall (fun _ => trivial) _).simulateQ fun n _ =>
    (allQueriesSatisfy_query_iff (spec := QSpec) (.inl n) P).2 (hP n)

theorem allQueriesSatisfy_scanTrials (P : QSpec.Domain → Prop) (hP : ∀ n, P (.inl n))
    (Pp : PublicParameter) (a : LeafIndex) (m : Message) (base : Randomness) :
    ∀ fuel t s, AllQueriesSatisfy ((scanTrials Pp a m base fuel t).run s) P
  | 0, t, s => by simp [scanTrials]
  | fuel + 1, t, s => by
    simp only [scanTrials, StateT.run_bind]
    refine allQueriesSatisfy_bind ?_ fun z => ?_
    · unfold cacheOrFresh
      rw [StateT.run_mk]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (allQueriesSatisfy_sampleIn P hP _) fun _ =>
          allQueriesSatisfy_pure _ _
    · split
      · exact allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_scanTrials P hP Pp a m base fuel (t + 1) z.2

theorem restFix_qread_inr (gR : RestTable) (s : RunState) (r : RestCell) :
    simulateQ (restFix gR) (qread s (.inr r)) = pure (gR r) := by
  rw [simulateQ_qread_inr]
  rfl

theorem mem_support_annotated_bind {α β : Type} (W : OracleComp (unifSpec + HidSpec) α)
    (k : α → OracleComp (unifSpec + HidSpec) β) (q : AnnState) (z : β × AnnState) :
    z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) (W >>= k)).run q) ↔
      ∃ y ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) W).run q),
        z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) (k y.1)).run y.2) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]

theorem mem_support_annotated_pure {α : Type} (a : α) (q : AnnState) (z : α × AnnState) :
    z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) (pure a)).run q) ↔ z = (a, q) := by
  simp

/-- The joint invariant of `G3`'s two states. -/
def JInv (gR : RestTable) (s : RunState) (q : AnnState) : Prop :=
  FlagInv s.recorded (fun h => s.hidden h = false) q ∧ RevealMono (joinTable (fun _ => 0) gR) s

theorem hashStep_jinv (gR : RestTable) (x : HashInput) (s : RunState) (q : AnnState)
    (hs : JInv gR s q) :
    ∀ z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest)
      (simulateQ (restFix gR) ((hashStep false true x).run s))).run q),
      FlagInv z.1.2.recorded (fun h => z.1.2.hidden h = false) z.2 := by
  intro z hz
  have coin : ∀ {Y E}, AllQueriesSatisfy (simulateQ (restFix gR) (sampleIn HashOutput))
      (Allowed Y E) :=
    AllQueriesSatisfy.restFix gR (allQueriesSatisfy_sampleIn (AllowedQ _ _) (fun _ => trivial) _)
  simp only [hashStep, StateT.run_mk, simulateQ_bind] at hz
  erw [restFix_qread_inr] at hz
  simp only [simulateQ_pure, pure_bind] at hz
  rcases hc : (s.cache x : Option HashOutput) with _ | u <;>
    rcases hp : Option.filter (fun hv => s.hidden hv.1) (chainSlot (gR RestCell.parameter) x)
      with _ | ⟨h, v⟩
  all_goals simp only [hc, hp, Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ite_false, ite_true, Bool.or_false, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
  · -- Cold and not a probe: keygen's decision reads only exposed cells.
    obtain ⟨y, hy, hz⟩ := hz
    rw [restFix_qread] at hy
    have hy' := flagInv_run s.recorded (fun h => s.hidden h = false)
      (AllQueriesSatisfy.annotY s.recorded (keygenAnswer_hidReads_exposed gR s x hp)) hs.1 hy
    rcases y with ⟨_ | u, q'⟩
    · simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact flagInv_run _ _ coin hy' hw
    · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      subst hz
      exact hy'
  · -- A cold probe: a coin, and the payload is recorded at a hidden, hence uncached, cell.
    obtain ⟨w, hw, rfl⟩ := hz
    have hh : s.hidden h = true := (Option.filter_eq_some_iff.mp hp).2
    exact (flagInv_run _ _ coin hs.1 hw).record h v (by simp [hh])
  · subst hz
    exact hs.1
  · subst hz
    have hh : s.hidden h = true := (Option.filter_eq_some_iff.mp hp).2
    exact hs.1.record h v (by simp [hh])

theorem restFix_qread_topSigned (gR : RestTable) (s : RunState) (b : TopIndex) :
    simulateQ (restFix gR) (simulateQ (qread s) (topSigned tabQuery b)) =
      pure (Id.run (topSigned (M := Id) (joinTable (fun _ => 0) gR) b)) := by
  rw [← QueryImpl.simulateQ_compose]
  exact simulateQ_topSigned_of_rest _ _ (fun r => by
    rw [QueryImpl.apply_compose]; exact restFix_qread_inr gR s r) b

theorem signStep_flagInv (gR : RestTable) (req : SignRequest) (s : RunState) (q : AnnState)
    (hs : JInv gR s q) :
    ∀ z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest)
      (simulateQ (restFix gR) ((signStep req).run s))).run q),
      FlagInv z.1.2.recorded (fun h => z.1.2.hidden h = false) z.2 := by
  intro z hz
  have coin : ∀ {Y E}, AllQueriesSatisfy (simulateQ (restFix gR) (sampleIn Randomness))
      (Allowed Y E) :=
    AllQueriesSatisfy.restFix gR (allQueriesSatisfy_sampleIn (AllowedQ _ _) (fun _ => trivial) _)
  obtain ⟨-, hrec, -, -, hsig, -, htop, -⟩ := signStep_support (joinTable (fun _ => 0) gR)
    (restFix gR) (fun _ => rfl) req s z.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  have h0 : FlagInv z.1.2.recorded (fun h => z.1.2.hidden h = false) q := by
    rw [hrec]
    refine hs.1.mono fun h hh => ?_
    by_contra hc
    have := hs.2.hidden_of_step (fun e he => (hsig e he).1) htop h (by simpa using hc)
    simp [this] at hh
  clear hrec hsig htop
  simp only [signStep, StateT.run_mk] at hz
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact h0
  simp only [simulateQ_bind] at hz
  erw [restFix_qread_inr] at hz
  simp only [simulateQ_pure, pure_bind, StateT.run_bind, mem_support_bind_iff,
    restFix_qread_topSigned] at hz
  obtain ⟨y1, hy1, ⟨⟨found, s2⟩, q2⟩, hy2, hz⟩ := hz
  have hq1 := flagInv_run _ _ coin h0 hy1
  have hq2 := flagInv_run _ _ (AllQueriesSatisfy.restFix gR
    (allQueriesSatisfy_scanTrials (AllowedQ _ _) (fun _ => trivial) _ _ _ _ _ _ _)) hq1 hy2
  rcases found with _ | ⟨ρ, D, x⟩ <;>
    rcases hts : Id.run (topSigned (M := Id) (joinTable (fun _ => 0) gR) (topKeyOf req.leafIndex))
      with _ | ⟨ρt, xt⟩
  rotate_left 3
  · simp only [hts, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine flagInv_run _ _ (AllQueriesSatisfy.restFix gR (AllQueriesSatisfy.qread _ ?_
      (allQueriesSatisfy_buildSig req.leafIndex ρ x ρt xt))) hq2 hw
    rintro ⟨c, μ⟩ (⟨i, hc, hμ⟩ | ⟨i, hc, hμ⟩) <;> simp only at hc hμ <;> subst hc <;>
      simp [RunState.hidden, RunState.reveal, hμ]
  all_goals
    simp only [hts, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact hq2

/-- `G3`'s two answer layers as one handler: fix the remaining cells, then V2. -/
noncomputable abbrev g3Answer (gR : RestTable) : QueryImpl QSpec (StateT AnnState ProbComp) :=
  (annotated fun _ : HidDom => Digest) ∘ₛ restFix gR

/-- Every step of `G3`'s run keeps the joint invariant. -/
theorem g3Step_jinv (gR : RestTable) :
    ∀ t s q, JInv gR s q → ∀ z ∈ support ((simulateQ (g3Answer gR) ((implO false true t).run s)).run q),
      JInv gR z.1.2 z.2 := by
  intro t s q hs z hz
  rw [QueryImpl.simulateQ_compose] at hz
  refine ⟨?_, revealMono_step _ (restFix gR) (fun _ => rfl) false true t s hs.2 z.1
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)⟩
  rcases t with (n | x) | req
  · have hz1 := support_simulateQ_subset _ _ (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
    simp [implO] at hz1
    obtain ⟨_, hz1⟩ := hz1
    have hW : AllQueriesSatisfy (simulateQ (restFix gR) ((implO false true (.inl (.inl n))).run s))
        (Allowed s.recorded fun h => s.hidden h = false) := by
      refine AllQueriesSatisfy.restFix gR ?_
      simp only [implO, StateT.run_monadLift]
      exact allQueriesSatisfy_bind
        ((allQueriesSatisfy_query_iff (spec := QSpec) (.inl n) _).2 trivial) fun _ =>
          allQueriesSatisfy_pure _ _
    have := flagInv_run _ _ hW hs.1 hz
    rw [← hz1]
    exact this
  · exact hashStep_jinv gR x s q hs z hz
  · exact signStep_flagInv gR req s q hs z hz

/-- A hidden read of V2: its answer is cached at its cell, and older entries stay. -/
theorem annotated_read (y : (_ : HidDom) × Finset Digest) (q : AnnState) :
    ∀ z ∈ support (((annotated fun _ : HidDom => Digest) (.inr y)).run q),
      z.2.1 y.1 = some z.1 ∧ ∀ h v, q.1 h = some v → z.2.1 h = some v := by
  intro z hz
  rw [annotated, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, -⟩ := hz
  change (z.1, z.2.1) ∈ support ((PlainHid.randomOracle y.1).run q.1) at hz
  rw [randomOracle.run_eq] at hz
  obtain ⟨z1, c, fp⟩ := z
  cases hc : q.1 y.1 with
  | some u =>
    rw [hc] at hz
    simp at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨hc, fun _ _ hv => hv⟩
  | none =>
    rw [hc] at hz
    simp at hz
    obtain ⟨rfl, rfl⟩ := hz
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun h v hv => ?_⟩
    by_cases e : h = y.1
    · subst e; rw [hc] at hv; cases hv
    · rw [QueryCache.cacheQuery_of_ne _ _ e]; exact hv

theorem g3Answer_read (gR : RestTable) (s : RunState) (h : HidDom) :
    simulateQ (g3Answer gR) (qread s (.inl h)) =
      (annotated fun _ : HidDom => Digest) (.inr ⟨h, s.recorded h⟩) := by
  change simulateQ (g3Answer gR) (liftM (QSpec.query (.inr (.inl ⟨h, s.recorded h⟩)))) = _
  rw [simulateQ_spec_query]
  unfold g3Answer
  rw [QueryImpl.apply_compose]
  change simulateQ _ (liftM ((unifSpec + HidSpec).query (.inr ⟨h, s.recorded h⟩))) = _
  rw [simulateQ_spec_query]

/-- `finalize`'s reads: each value is cached at its cell, and the flag stays `cachedHit`. -/
theorem finalize_reads (gR : RestTable) (s : RunState) :
    ∀ (l : List HidDom) (q : AnnState), q.2.1 = cachedHit s.recorded q.1 →
      ∀ w ∈ support ((simulateQ (g3Answer gR) (l.mapM fun h =>
          (fun v => (h, v)) <$> (qread s (.inl h) : OracleComp QSpec Digest))).run q),
        w.2.2.1 = cachedHit s.recorded w.2.1 ∧ w.1.map Prod.fst = l ∧
          (∀ p ∈ w.1, w.2.1 p.1 = some p.2) ∧ ∀ h v, q.1 h = some v → w.2.1 h = some v
  | [], q, hq, w, hw => by
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw
    subst hw
    exact ⟨hq, rfl, by simp, fun _ _ hv => hv⟩
  | h :: l, q, hq, w, hw => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_map] at hw
    erw [g3Answer_read] at hw
    simp only [simulateQ_pure, StateT.run_bind, StateT.run_map, StateT.run_pure, mem_support_bind_iff, support_map,
      Set.mem_image, mem_support_pure_iff] at hw
    obtain ⟨y, ⟨y', hy', rfl⟩, w', hw', rfl⟩ := hw
    obtain ⟨hy1, hy2⟩ := annotated_read _ q y' hy'
    have hf := flagInv_annotated s.recorded (fun _ => True) (.inr ⟨h, s.recorded h⟩) ⟨rfl, trivial⟩
      q ⟨fun _ _ => trivial, hq⟩ y' hy'
    obtain ⟨ih1, ih2, ih3, ih4⟩ := finalize_reads gR s l y'.2 hf.2 w' hw'
    refine ⟨ih1, by simp [ih2], ?_, fun h' v hv => ih4 h' v (hy2 h' v hv)⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨ih4 _ _ hy1, ih3⟩

theorem JInv.init (gR : RestTable) : JInv gR RunState.init (∅, (false, 0)) :=
  ⟨⟨fun h hh => by simp [QueryCache.empty_apply] at hh, by simp [cachedHit, QueryCache.empty_apply]⟩,
    RevealMono.init _⟩


/-- L5 step 4b-(b): at the end of `G3`, V2's flag is a recorded payload that hits.

This is the frozen-`Y` invariant: a hidden cell is read only once exposed, and `Y_h` grows only
while `h` is hidden. -/
theorem G3_flag_eq (A : Adversary) (gR : RestTable) :
    ∀ w ∈ support (G3 A gR), w.2.2.1 = (obsOf w.1).2.1 := by
  intro w hw
  rw [G3, ← QueryImpl.simulateQ_compose, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hw
  obtain ⟨y, hy, hw⟩ := hw
  have hJ := simulateQ_run_simulateQ_run_preservesInv (g3Answer gR) (implO false true) (JInv gR)
    (g3Step_jinv gR) _ RunState.init (∅, (false, 0)) (JInv.init gR) hy
  simp only [finalize, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨h1, h2, h3, -⟩ := finalize_reads gR y.1.2 allHid y.2 hJ.1.2 v hv
  simp only [obsOf]
  rw [h1]
  unfold cachedHit
  refine decide_eq_decide.mpr ⟨fun ⟨h, u, hc, hY⟩ => ?_, fun ⟨p, hp, hY⟩ => ⟨p.1, p.2, h3 p hp, hY⟩⟩
  have hh : h ∈ v.1.map Prod.fst := by
    rw [h2]
    simp only [allHid, Finset.mem_toList, Finset.mem_univ]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hh
  have := (h3 p hp).symm.trans hc
  cases this
  exact ⟨p, hp, hY⟩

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
