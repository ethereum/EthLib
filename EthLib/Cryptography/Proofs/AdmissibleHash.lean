module

public import EthLib.Cryptography.Proofs.AdmissibleEncoding
public import EthLib.Cryptography.Proofs.Indifferentiability
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Proofs: hashing through an admissible encoding

A hash onto a finite set `R` can be built as `F (h m)`, from a random oracle `h` onto `S`.

When the encoding `F : S → R` is generalized admissible, that hash is indifferentiable.

This is Lemma 11 of [Brier et al., CRYPTO 2010][bcimrt], the form of their Theorem 1 that composes.

[RFC 9380 §10.1][rfc9380-10] cites it, among others, for the hash to a curve.

Running times are not modelled: the simulator is bounded only in its calls to the random oracle.

[bcimrt]: https://eprint.iacr.org/2009/340
[rfc9380-10]: https://www.rfc-editor.org/rfc/rfc9380#section-10.1
-/

@[expose] public section

namespace EthLib.Cryptography.AdmissibleEncoding

open OracleComp OracleSpec ENNReal Indifferentiability

variable {S R Msg : Type}

/-- The oracles of a game: coins, a random oracle onto `S`, and the hash onto `R`. -/
abbrev RoGameSpec (Msg S R : Type) := PrimGameSpec (Msg →ₒ S) Msg R

/-- A call to the random oracle or to the hash: every call but a coin. -/
def isCall : (ℕ ⊕ Msg) ⊕ Msg → Bool
  | .inl (.inl _) => false
  | _ => true

/-- The real world: the random oracle `h` onto `S`, and the hash `F (h m)`. -/
def realImplRo (F : S → R) : QueryImpl (RoGameSpec Msg S R) (OracleComp (RomSpec Msg S))
  | .inl (.inl n) =>
    (liftM ((RomSpec Msg S).query (.inl n)) : OracleComp (RomSpec Msg S) (Fin (n + 1)))
  | .inl (.inr m) => (liftM ((RomSpec Msg S).query (.inr m)) : OracleComp (RomSpec Msg S) S)
  -- The hash asks the same random oracle, so it agrees with the primitive on every message.
  | .inr m => F <$> (liftM ((RomSpec Msg S).query (.inr m)) : OracleComp (RomSpec Msg S) S)

/-- The chance that a game returns `true` in the real world.

The random oracle onto `S` starts with no answer. -/
noncomputable def realProbRo [DecidableEq Msg] [SampleableType S] (F : S → R)
    (game : OracleComp (RoGameSpec Msg S R) Bool) : ℝ≥0∞ :=
  romProb (simulateQ (realImplRo F) game)

/-- **The simulator of Brier et al.**, proof of Theorem 1.

It keeps the answers given so far.

On a new message `m` it asks the random oracle onto `R` for `r`, and returns a preimage from `I r`.

When the sampler fails, a case the paper leaves open, it returns a uniform element. -/
noncomputable def simulator [DecidableEq Msg] [SampleableType S] (I : R → ProbComp (Option S)) :
    QueryImpl (Msg →ₒ S) (StateT (Msg →ₒ S).QueryCache (OracleComp (RomSpec Msg R))) :=
  fun m => do
    match (← get) m with
    | some s => pure s
    | none =>
      let r ← (liftM ((RomSpec Msg R).query (.inr m)) : OracleComp (RomSpec Msg R) R)
      let o ← (liftM (I r) : OracleComp (RomSpec Msg R) (Option S))
      let s ← match o with
        | some s => (pure s : OracleComp (RomSpec Msg R) S)
        | none => (liftM ($ᵗ S) : OracleComp (RomSpec Msg R) S)
      modify fun c => c.cacheQuery m s
      pure s

/-- The simulator asks the random oracle at most once per call. -/
theorem asksOnce_simulator [DecidableEq Msg] [SampleableType S] (I : R → ProbComp (Option S)) :
    AsksOnce (simulator (Msg := Msg) I) := by
  intro m c
  simp only [simulator, StateT.run_bind, StateT.run_get, pure_bind]
  cases c.toFn m with
  | some s => exact isQueryBoundP_pure _ _ _
  | none =>
    simp only [StateT.run_bind, OracleComp.liftM_run_StateT, bind_assoc, pure_bind]
    -- The one call to the random oracle, then only coins.
    refine isQueryBoundP_bind (n := 1) (m := 0) ?_ fun r _ => ?_
    · exact (isQueryBoundP_query_iff _ _ _).2 (by simp)
    · refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight _) fun o => ?_
      cases o with
      | some s =>
        simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify,
          StateT.run_pure, pure_bind]
        exact isQueryBoundP_pure _ _ _
      | none =>
        simp only [StateT.run_bind, OracleComp.liftM_run_StateT, StateT.run_modify,
          StateT.run_pure, bind_assoc, pure_bind]
        exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_isRight _) fun _ =>
          isQueryBoundP_pure _ _ _

/-- **Indifferentiability from a random oracle onto `R`, with bound `ε` on the calls.**

One simulator, which asks the random oracle onto `R` at most once per call, serves every game.

A game with at most `q` calls tells the two worlds apart with chance at most `ε q`.

Running times are not modelled, as in the indifferentiability of the permutation framework. -/
def IndifferentiableRo (Msg : Type) [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (F : S → R) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ (σ : Type) (s₀ : σ) (Sim : QueryImpl (Msg →ₒ S) (StateT σ (OracleComp (RomSpec Msg R)))),
    AsksOnce Sim ∧
    ∀ (game : OracleComp (RoGameSpec Msg S R) Bool) (q : ℕ),
      IsQueryBoundP game (isCall · = true) q →
      realProbRo F game ≤ romProb (romGame Sim s₀ game) + ε q ∧
        romProb (romGame Sim s₀ game) ≤ realProbRo F game + ε q

/-! ## The law of one message

On a new message the real world draws `s` and reveals `(s, F s)`; the ideal world reveals `(s, r)`.
-/

/-- The simulator's answer for a point `r` of `R`: a sampled preimage, or a uniform element. -/
private noncomputable def condDraw [SampleableType S] (I : R → ProbComp (Option S)) (r : R) :
    ProbComp S := do
  match ← I r with
  | some s => pure s
  | none => $ᵗ S

/-- The ideal pair of a message: a uniform `r`, then the simulator's answer for it. -/
private noncomputable def idealPair [SampleableType S] [SampleableType R]
    (I : R → ProbComp (Option S)) : ProbComp (S × R) := do
  let r ← $ᵗ R
  let s ← condDraw I r
  pure (s, r)

/-- The real pair of a message: a uniform `s` and its image. -/
private noncomputable def realPair [SampleableType S] (F : S → R) : ProbComp (S × R) :=
  (fun s => (s, F s)) <$> ($ᵗ S)

/-- The real and the ideal pairs of a message are within `ε` in total variation. -/
private theorem measureETVDist_realPair_idealPair_le [SampleableType S] [SampleableType R]
    [Fintype S] [DecidableEq R] {F : S → R} {I : R → ProbComp (Option S)} {ε : ℝ}
    (h : IsGenAdmissible F I ε) :
    letI : MeasurableSpace (S × R) := ⊤
    measureETVDist (realPair F) (idealPair I) ≤ ENNReal.ofReal ε := by
  let : MeasurableSpace (S × R) := ⊤
  refine iSup_le fun A => ?_
  have hP : ∀ mx : ProbComp (S × R), 𝒟[mx] A.1 = Pr{let x ← mx}[x ∈ A.1] := fun mx =>
    (prEvent_eq_evalDist mx (· ∈ A.1) measurable_from_top).symm
  rw [hP, hP]
  -- The event on the sampler's outputs that matches the event on pairs.
  let B : Option S → Prop := fun o => ∃ s, o = some s ∧ (s, F s) ∈ A.1
  -- A returned preimage `s` of `r` gives the pair `(s, F s)`, so the event is at least `B`.
  have hlow : Pr{let o ← $ᵗ R >>= I}[B o] ≤ Pr{let x ← idealPair I}[x ∈ A.1] := by
    simp only [idealPair, condDraw, map_bind, bind_assoc]
    refine prEvent_bind_mono_of_support (spec := unifSpec) _ _ _ fun r _ => ?_
    rw [map_eq_bind_pure_comp]
    refine prEvent_bind_mono_of_support (spec := unifSpec) _ _ _ fun o ho => ?_
    cases o with
    | none => simp [B]
    | some s => simp [B, h.preimage r s ho]
  -- A failure of the sampler can land anywhere, so the event is at most `B` or a failure.
  have hup : Pr{let x ← idealPair I}[x ∈ A.1] ≤ Pr{let o ← $ᵗ R >>= I}[B o ∨ o = none] := by
    simp only [idealPair, condDraw, map_bind, bind_assoc]
    refine prEvent_bind_mono_of_support (spec := unifSpec) _ _ _ fun r _ => ?_
    rw [map_eq_bind_pure_comp]
    refine prEvent_bind_mono_of_support (spec := unifSpec) _ _ _ fun o ho => ?_
    cases o with
    | none => simp [B]
    | some s => simp [B, h.preimage r s ho]
  have hreal : Pr{let x ← realPair F}[x ∈ A.1] = Pr{let o ← some <$> ($ᵗ S)}[B o] := by
    simp [realPair, B]
  -- A uniform element never fails.
  have hreal' : Pr{let o ← some <$> ($ᵗ S)}[B o ∨ o = none] =
      Pr{let o ← some <$> ($ᵗ S)}[B o] := by
    simp [B]
  have hc := h.close
  rw [discreteTVDist.comm] at hc
  refine ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · rw [hreal]
    exact (prEvent_le_of_discreteTVDist_le _ _ B le_rfl le_rfl).trans
      (add_le_add hlow (ENNReal.ofReal_le_ofReal hc))
  · rw [hreal, ← hreal']
    exact hup.trans (prEvent_le_of_discreteTVDist_le _ _ _ h.close le_rfl)

/-! ## The eager worlds

Both worlds draw the whole pair of a message the first time a game touches it.
-/

/-- The pair of a message: the stored one, or a new draw that is then stored. -/
private noncomputable def eagerLook [DecidableEq Msg] (pair : ProbComp (S × R)) (m : Msg)
    (e : Msg → Option (S × R)) : ProbComp ((S × R) × (Msg → Option (S × R))) :=
  match e m with
  | some p => pure (p, e)
  | none => (fun p => (p, Function.update e m (some p))) <$> pair

/-- The world that draws each message's pair from `pair` on first touch. -/
private noncomputable def eagerImpl [DecidableEq Msg] (pair : ProbComp (S × R)) :
    QueryImpl (RoGameSpec Msg S R) (StateT (Msg → Option (S × R)) ProbComp)
  | .inl (.inl n) => StateT.mk fun e =>
    (·, e) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr m) => StateT.mk fun e => (fun z => (z.1.1, z.2)) <$> eagerLook pair m e
  | .inr m => StateT.mk fun e => (fun z => (z.1.2, z.2)) <$> eagerLook pair m e

/-- A look at one message moves no further apart than the two laws of pairs. -/
private theorem measureETVDist_eagerLook_le [DecidableEq Msg] (pair₁ pair₂ : ProbComp (S × R))
    {δ : ℝ≥0∞} (hδ : letI : MeasurableSpace (S × R) := ⊤; measureETVDist pair₁ pair₂ ≤ δ)
    (m : Msg) (e : Msg → Option (S × R)) :
    letI : MeasurableSpace ((S × R) × (Msg → Option (S × R))) := ⊤
    measureETVDist (eagerLook pair₁ m e) (eagerLook pair₂ m e) ≤ δ := by
  let : MeasurableSpace ((S × R) × (Msg → Option (S × R))) := ⊤
  let : MeasurableSpace (S × R) := ⊤
  unfold eagerLook
  cases e m with
  | some p => simp
  | none => exact (measureETVDist_map_le _ _ _ measurable_from_top).trans hδ

/-- A look keeps the state, or stores one pair drawn from the law. -/
private theorem mem_support_eagerLook [DecidableEq Msg] {pair : ProbComp (S × R)} {m : Msg}
    {e : Msg → Option (S × R)} {z : (S × R) × (Msg → Option (S × R))}
    (hz : z ∈ support (eagerLook pair m e)) :
    z.2 = e ∨ (z.1 ∈ support pair ∧ z.2 = Function.update e m (some z.1)) := by
  unfold eagerLook at hz
  cases hm : e m with
  | some p =>
    simp only [hm, support_pure, Set.mem_singleton_iff] at hz
    exact Or.inl (by rw [hz])
  | none =>
    simp only [hm, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact Or.inr ⟨hp, rfl⟩

/-- Two eager worlds stay within `q δ` on a game with `q` calls, for pair laws `δ` apart. -/
private theorem measureETVDist_eagerImpl_run_le [DecidableEq Msg] (pair₁ pair₂ : ProbComp (S × R))
    {δ : ℝ≥0∞} (hδ : letI : MeasurableSpace (S × R) := ⊤; measureETVDist pair₁ pair₂ ≤ δ)
    (game : OracleComp (RoGameSpec Msg S R) Bool) {q : ℕ}
    (hq : IsQueryBoundP game (isCall · = true) q) (e : Msg → Option (S × R)) :
    letI : MeasurableSpace (Bool × (Msg → Option (S × R))) := ⊤
    measureETVDist ((simulateQ (eagerImpl pair₁) game).run e)
      ((simulateQ (eagerImpl pair₂) game).run e) ≤ q * δ := by
  let : MeasurableSpace (Bool × (Msg → Option (S × R))) := ⊤
  refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ _ (fun t ht e => ?_) (fun t ht e => ?_) game hq e
  -- Each call costs at most `δ`: a stored pair costs nothing, a new one the distance of the laws.
  · let : MeasurableSpace ((S × R) × (Msg → Option (S × R))) := ⊤
    rcases t with (n | m) | m
    · simp [isCall] at ht
    · let : MeasurableSpace
          ((RoGameSpec Msg S R).Range (.inl (.inr m)) × (Msg → Option (S × R))) := ⊤
      exact (measureETVDist_map_le _ _ _ measurable_from_top).trans
        (measureETVDist_eagerLook_le pair₁ pair₂ hδ m e)
    · let : MeasurableSpace ((RoGameSpec Msg S R).Range (.inr m) × (Msg → Option (S × R))) := ⊤
      exact (measureETVDist_map_le _ _ _ measurable_from_top).trans
        (measureETVDist_eagerLook_le pair₁ pair₂ hδ m e)
  -- Coins are the same in both worlds.
  · rcases t with (n | m) | m
    · rfl
    · simp [isCall] at ht
    · simp [isCall] at ht

/-! ## The real world is the eager world of real pairs -/

/-- The cache of the random oracle onto `S` that the stored pairs give. -/
private def toCacheS [DecidableEq Msg] (e : Msg → Option (S × R)) : (Msg →ₒ S).QueryCache :=
  QueryCache.ofFn fun m => (e m).map Prod.fst

/-- The cache entry of a message is the first part of its pair. -/
private theorem toCacheS_apply [DecidableEq Msg] (e : Msg → Option (S × R)) (m : Msg) :
    (toCacheS e).toFn m = (e m).map Prod.fst := rfl

/-- Storing a pair caches its first part. -/
private theorem toCacheS_update [DecidableEq Msg] (e : Msg → Option (S × R)) (m : Msg)
    (p : S × R) : toCacheS (Function.update e m (some p)) = (toCacheS e).cacheQuery m p.1 := by
  refine QueryCache.ext fun m' => ?_
  by_cases h : m' = m
  · subst h
    simp [toCacheS]
  · simp [toCacheS, h]

/-- On stored pairs of the form `(s, F s)`, a real eager step is a step of the real world. -/
private theorem run_eagerImpl_realPair [DecidableEq Msg] [SampleableType S] (F : S → R)
    (t : (RoGameSpec Msg S R).Domain) (e : Msg → Option (S × R))
    (he : ∀ m p, e m = some p → p.2 = F p.1) :
    (fun z => (z.1, toCacheS z.2)) <$> (eagerImpl (realPair F) t).run e =
      (((Msg →ₒ S).romImpl ∘ₛ realImplRo F) t).run (toCacheS e) := by
  rcases t with (n | m) | m
  · simp [eagerImpl, realImplRo]
    rfl
  · simp [eagerImpl, realImplRo]
    cases hm : e m with
    | none => simp [toCacheS_apply, hm, eagerLook, realPair, toCacheS_update]
    | some p => simp [toCacheS_apply, hm, eagerLook]
  · simp [eagerImpl, realImplRo]
    cases hm : e m with
    | none => simp [toCacheS_apply, hm, eagerLook, realPair, toCacheS_update]
    | some p => simp [toCacheS_apply, hm, eagerLook, he m p hm]

/-- The real world wins as often as the eager world of real pairs. -/
private theorem realProbRo_eq_eager [DecidableEq Msg] [SampleableType S] (F : S → R)
    (game : OracleComp (RoGameSpec Msg S R) Bool) :
    realProbRo F game =
      Pr{let b ← (simulateQ (eagerImpl (realPair F)) game).run' (fun _ => none)}[b = true] := by
  let inv : (Msg → Option (S × R)) → Prop := fun e => ∀ m p, e m = some p → p.2 = F p.1
  have hinv : QueryImpl.PreservesInv (eagerImpl (realPair F)) inv := by
    intro t e he z hz
    -- A step keeps the state, or adds one pair drawn from the real law.
    have key : z.2 = e ∨ ∃ m p, p ∈ support (realPair F) ∧
        z.2 = Function.update e m (some p) := by
      rcases t with (n | m) | m
      · simp only [eagerImpl, StateT.run_mk, support_map, Set.mem_image] at hz
        obtain ⟨u, -, rfl⟩ := hz
        exact Or.inl rfl
      · simp only [eagerImpl, StateT.run_mk, support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact (mem_support_eagerLook hw).imp id fun h => ⟨m, w.1, h⟩
      · simp only [eagerImpl, StateT.run_mk, support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact (mem_support_eagerLook hw).imp id fun h => ⟨m, w.1, h⟩
    rcases key with h | ⟨m, p, hp, h⟩
    · rw [h]
      exact he
    · intro m' p' hm'
      rw [h] at hm'
      by_cases hmm : m' = m
      · subst hmm
        simp only [Function.update_self, Option.some.injEq] at hm'
        subst hm'
        simp only [realPair, support_map, Set.mem_image] at hp
        obtain ⟨s, -, rfl⟩ := hp
        rfl
      · rw [Function.update_of_ne hmm] at hm'
        exact he m' p' hm'
  have hint : QueryImpl.IntertwinesOn inv (fun e => (pure (toCacheS e) : ProbComp _))
      (eagerImpl (realPair F)) ((Msg →ₒ S).romImpl ∘ₛ realImplRo F) :=
    QueryImpl.IntertwinesOn.of_evalDistEq fun t e he => by
      simp only [pure_bind]
      rw [← run_eagerImpl_realPair F t e he, map_eq_bind_pure_comp]
      rfl
  have key := hint.evalDist_simulateQ_run hinv game (fun _ => none) (by simp [inv])
    (fun b _ => (pure (b = true) : ProbComp Prop))
  unfold realProbRo romProb
  rw [← QueryImpl.simulateQ_compose]
  have h0 : toCacheS (fun _ => none : Msg → Option (S × R)) = ∅ := rfl
  simp only [h0, pure_bind] at key
  change 𝒟[_] {True} = 𝒟[_] {True}
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [key]

/-! ## The ideal world

A lazy world keeps, for each touched message, its `r` and maybe its `s`, in a list.

It maps to the ideal world by a map of states, and to the eager world by drawing the missing `s`.
-/

/-- The entry of the first occurrence of a message in the list. -/
private def lazyFind [DecidableEq Msg] (m : Msg) :
    List (Msg × R × Option S) → Option (R × Option S)
  | [] => none
  | (k, v) :: L => if k = m then some v else lazyFind m L

/-- The list with the entry of the first occurrence of a message replaced. -/
private def lazySet [DecidableEq Msg] (m : Msg) (v : R × Option S) :
    List (Msg × R × Option S) → List (Msg × R × Option S)
  | [] => []
  | (k, w) :: L => if k = m then (k, v) :: L else (k, w) :: lazySet m v L

/-- The ideal world on a list: `r` on first touch, and `s` on the first call to the primitive. -/
private noncomputable def lazyImpl [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (I : R → ProbComp (Option S)) :
    QueryImpl (RoGameSpec Msg S R) (StateT (List (Msg × R × Option S)) ProbComp)
  | .inl (.inl n) => StateT.mk fun L =>
    (·, L) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr m) => StateT.mk fun L =>
    match lazyFind m L with
    | some (_, some s) => pure (s, L)
    | some (r, none) => (fun s => (s, lazySet m (r, some s) L)) <$> condDraw I r
    | none => do
      let r ← $ᵗ R
      let s ← condDraw I r
      pure (s, (m, r, some s) :: L)
  | .inr m => StateT.mk fun L =>
    match lazyFind m L with
    | some (r, _) => pure (r, L)
    | none => (fun r => (r, (m, r, none) :: L)) <$> ($ᵗ R)

/-- The ideal world as one handler on the pair of caches. -/
private noncomputable def flatImpl [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (I : R → ProbComp (Option S)) :
    QueryImpl (RoGameSpec Msg S R)
      (StateT ((Msg →ₒ R).QueryCache × (Msg →ₒ S).QueryCache) ProbComp) :=
  fun t => StateT.mk fun qs => (fun z => (z.1.1, (z.2, z.1.2))) <$>
    (simulateQ (Msg →ₒ R).romImpl ((idealImpl (simulator I) t).run qs.2)).run qs.1

/-- The cache of the random oracle onto `R` and the simulator's cache that a list gives. -/
private def lazyCaches [DecidableEq Msg] (L : List (Msg × R × Option S)) :
    (Msg →ₒ R).QueryCache × (Msg →ₒ S).QueryCache :=
  (QueryCache.ofFn fun m => (lazyFind m L).map Prod.fst,
    QueryCache.ofFn fun m => (lazyFind m L).bind Prod.snd)

/-- The random oracle's cache entry of a message is its `r`. -/
private theorem lazyCaches_fst_apply [DecidableEq Msg] (L : List (Msg × R × Option S))
    (m : Msg) : (lazyCaches L).1.toFn m = (lazyFind m L).map Prod.fst := rfl

/-- The simulator's cache entry of a message is its `s`, if any. -/
private theorem lazyCaches_snd_apply [DecidableEq Msg] (L : List (Msg × R × Option S))
    (m : Msg) : (lazyCaches L).2.toFn m = (lazyFind m L).bind Prod.snd := rfl

/-- The search looks at the head first. -/
private theorem lazyFind_cons [DecidableEq Msg] (m k : Msg) (v : R × Option S)
    (L : List (Msg × R × Option S)) :
    lazyFind m ((k, v) :: L) = if k = m then some v else lazyFind m L := rfl

/-- A new message with only its `r` caches `r` in the random oracle alone. -/
private theorem lazyCaches_cons_none [DecidableEq Msg] {m : Msg} {L : List (Msg × R × Option S)}
    (hL : lazyFind m L = none) (r : R) :
    lazyCaches ((m, r, none) :: L) = ((lazyCaches L).1.cacheQuery m r, (lazyCaches L).2) := by
  refine Prod.ext (QueryCache.ext fun m' => ?_) (QueryCache.ext fun m' => ?_)
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_fst_apply, lazyFind_cons]
    · simp [lazyCaches_fst_apply, lazyFind_cons, h, Ne.symm h]
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_snd_apply, lazyFind_cons, hL]
    · simp [lazyCaches_snd_apply, lazyFind_cons, Ne.symm h]

/-- A message at the head with both parts caches them in both caches. -/
private theorem lazyCaches_cons_some [DecidableEq Msg] (m : Msg) (L : List (Msg × R × Option S))
    (r : R) (s : S) :
    lazyCaches ((m, r, some s) :: L) =
      ((lazyCaches L).1.cacheQuery m r, (lazyCaches L).2.cacheQuery m s) := by
  refine Prod.ext (QueryCache.ext fun m' => ?_) (QueryCache.ext fun m' => ?_)
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_fst_apply, lazyFind_cons]
    · simp [lazyCaches_fst_apply, lazyFind_cons, h, Ne.symm h]
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_snd_apply, lazyFind_cons]
    · simp [lazyCaches_snd_apply, lazyFind_cons, h, Ne.symm h]

/-- Replacing the entry of a listed message changes the search at that message only. -/
private theorem lazyFind_lazySet [DecidableEq Msg] (m m' : Msg) (v : R × Option S)
    (L : List (Msg × R × Option S)) (hL : (lazyFind m L).isSome) :
    lazyFind m' (lazySet m v L) = if m' = m then some v else lazyFind m' L := by
  induction L with
  | nil => simp [lazyFind] at hL
  | cons x L ih =>
    obtain ⟨k, w⟩ := x
    by_cases hk : k = m
    · subst hk
      by_cases h : m' = k
      · subst h
        simp [lazySet, lazyFind]
      · simp [lazySet, lazyFind, h, Ne.symm h]
    · simp only [lazyFind_cons, hk, ite_false] at hL
      simp only [lazySet, hk, ite_false, lazyFind_cons, ih hL]
      by_cases h : m' = m
      · subst h
        simp [hk]
      · simp [h]

/-- Giving a hashed message its `s` caches `s` in the simulator alone. -/
private theorem lazyCaches_lazySet [DecidableEq Msg] {m : Msg} {L : List (Msg × R × Option S)}
    {r : R} (hL : lazyFind m L = some (r, none)) (s : S) :
    lazyCaches (lazySet m (r, some s) L) =
      ((lazyCaches L).1, (lazyCaches L).2.cacheQuery m s) := by
  have hs : (lazyFind m L).isSome := by simp [hL]
  refine Prod.ext (QueryCache.ext fun m' => ?_) (QueryCache.ext fun m' => ?_)
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_fst_apply, lazyFind_lazySet _ _ _ _ hs, hL]
    · simp [lazyCaches_fst_apply, lazyFind_lazySet _ _ _ _ hs, h]
  · by_cases h : m' = m
    · subst h
      simp [lazyCaches_snd_apply, lazyFind_lazySet _ _ _ _ hs]
    · simp [lazyCaches_snd_apply, lazyFind_lazySet _ _ _ _ hs, h]

/-- A lazy step, with the caches of its list, is a step of the ideal world. -/
private theorem run_lazyImpl_lazyCaches [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (I : R → ProbComp (Option S)) (t : (RoGameSpec Msg S R).Domain)
    (L : List (Msg × R × Option S)) :
    (fun z => (z.1, lazyCaches z.2)) <$> (lazyImpl I t).run L =
      (flatImpl I t).run (lazyCaches L) := by
  rcases t with (n | m) | m
  · simp [lazyImpl, flatImpl, idealImpl]
    rfl
  · simp [lazyImpl, flatImpl, idealImpl, simulator]
    cases hf : lazyFind m L with
    | none =>
      simp [lazyCaches_snd_apply, lazyCaches_fst_apply, hf, StateT.run_bind,
        OracleSpec.simulateQ_romImpl_liftM_run, condDraw, map_bind]
      refine bind_congr fun r => bind_congr fun o => ?_
      cases o with
      | some s => simp [lazyCaches_cons_some]
      | none =>
        simp [lazyCaches_cons_some, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run]
    | some v =>
      obtain ⟨r, o⟩ := v
      cases o with
      | some s => simp [lazyCaches_snd_apply, hf]
      | none =>
        simp [lazyCaches_snd_apply, lazyCaches_fst_apply, hf, StateT.run_bind,
          OracleSpec.simulateQ_romImpl_liftM_run, condDraw, map_bind]
        refine bind_congr fun o => ?_
        cases o with
        | some s => simp [lazyCaches_lazySet hf]
        | none =>
          simp [lazyCaches_lazySet hf, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run]
  · simp [lazyImpl, flatImpl, idealImpl]
    cases hf : lazyFind m L with
    | none => simp [lazyCaches_fst_apply, hf, lazyCaches_cons_none hf]
    | some v => simp [lazyCaches_fst_apply, hf]

/-- The `s` of an entry: the stored one, or a draw from the simulator's answer for `r`. -/
private noncomputable def fillDraw [SampleableType S] (I : R → ProbComp (Option S)) (r : R) :
    Option S → ProbComp S
  | some s => pure s
  | none => condDraw I r

/-- The eager state of a list: each missing `s` drawn, from the head of the list down. -/
private noncomputable def lazyFill [DecidableEq Msg] [SampleableType S]
    (I : R → ProbComp (Option S)) : List (Msg × R × Option S) → ProbComp (Msg → Option (S × R))
  | [] => pure fun _ => none
  | (m, r, o) :: L => do
    let s ← fillDraw I r o
    let e ← lazyFill I L
    pure (Function.update e m (some (s, r)))

/-- A message off the list has no pair. -/
private theorem lazyFill_eq_none [DecidableEq Msg] [SampleableType S]
    (I : R → ProbComp (Option S)) {m : Msg} {L : List (Msg × R × Option S)}
    (hL : lazyFind m L = none) {e : Msg → Option (S × R)} (he : e ∈ support (lazyFill I L)) :
    e m = none := by
  induction L generalizing e with
  | nil =>
    simp only [lazyFill, support_pure, Set.mem_singleton_iff] at he
    rw [he]
  | cons x L ih =>
    obtain ⟨k, r, o⟩ := x
    by_cases hk : k = m
    · simp [lazyFind_cons, hk] at hL
    · simp only [lazyFind_cons, hk, ite_false] at hL
      simp only [lazyFill, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at he
      obtain ⟨s, -, e', he', rfl⟩ := he
      rw [Function.update_of_ne (Ne.symm hk)]
      exact ih hL he'

/-- A listed message gets its `r`, and its stored `s` if it has one. -/
private theorem lazyFill_eq_some [DecidableEq Msg] [SampleableType S]
    (I : R → ProbComp (Option S)) {m : Msg} {L : List (Msg × R × Option S)} {r : R}
    {o : Option S} (hL : lazyFind m L = some (r, o)) {e : Msg → Option (S × R)}
    (he : e ∈ support (lazyFill I L)) :
    ∃ s, e m = some (s, r) ∧ ∀ s', o = some s' → s = s' := by
  induction L generalizing e with
  | nil => simp [lazyFind] at hL
  | cons x L ih =>
    obtain ⟨k, r', o'⟩ := x
    simp only [lazyFill, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at he
    obtain ⟨s, hs, e', he', rfl⟩ := he
    by_cases hk : k = m
    · subst hk
      simp only [lazyFind_cons, ite_true, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      refine ⟨s, by simp, fun s' hs' => ?_⟩
      subst hs'
      simpa [fillDraw] using hs
    · simp only [lazyFind_cons, hk, ite_false] at hL
      rw [Function.update_of_ne (Ne.symm hk)]
      exact ih hL he'

/-- The missing `s` of one listed message may be drawn first. -/
private theorem lazyFill_evalDistEq_lazySet [DecidableEq Msg] [SampleableType S]
    (I : R → ProbComp (Option S)) {m : Msg} {L : List (Msg × R × Option S)} {r : R}
    (hL : lazyFind m L = some (r, none)) :
    lazyFill I L =ᵈ (condDraw I r >>= fun s => lazyFill I (lazySet m (r, some s) L)) := by
  induction L with
  | nil => simp [lazyFind] at hL
  | cons x L ih =>
    obtain ⟨k, r', o'⟩ := x
    by_cases hk : k = m
    · subst hk
      simp only [lazyFind_cons, ite_true, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      simp only [lazySet, ite_true, lazyFill, fillDraw, pure_bind]
      exact EvalDistEq.rfl
    · simp only [lazyFind_cons, hk, ite_false] at hL
      simp only [lazySet, hk, ite_false, lazyFill]
      refine (EvalDistEq.bind_right _ fun x => (ih hL).bind_left _).trans ?_
      simp only [bind_assoc]
      -- Independent draws commute.
      exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- A lazy step and then the draws of the missing `s` is the draws and then an eager step. -/
private theorem run_lazyImpl_bind_lazyFill [DecidableEq Msg] [SampleableType S]
    [SampleableType R] (I : R → ProbComp (Option S)) (t : (RoGameSpec Msg S R).Domain)
    (L : List (Msg × R × Option S)) :
    ((lazyImpl I t).run L >>= fun z => lazyFill I z.2 >>= fun e => pure (z.1, e)) =ᵈ
      (lazyFill I L >>= fun e => (eagerImpl (idealPair I) t).run e) := by
  rcases t with (n | m) | m
  · simp only [lazyImpl, eagerImpl, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_apply, pure_bind]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · cases hf : lazyFind m L with
    | none =>
      -- A new message: its pair is drawn before or after the other draws.
      have h1 : (lazyFill I L >>= fun e => (eagerImpl (idealPair I) (.inl (.inr m))).run e) =ᵈ
          (lazyFill I L >>= fun e => idealPair I >>= fun p =>
            pure (p.1, Function.update e m (some p))) :=
        OracleComp.EvalDistEq.bind_congr_of_support _ fun e he => by
          simp [eagerImpl, eagerLook, lazyFill_eq_none I hf he, map_eq_bind_pure_comp]
      refine EvalDistEq.trans ?_ ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans h1.symm)
      simp only [lazyImpl, StateT.run_mk, hf, idealPair, lazyFill, fillDraw, bind_assoc,
        pure_bind]
      exact EvalDistEq.rfl
    | some v =>
      obtain ⟨r, o⟩ := v
      cases o with
      | some s =>
        simp only [lazyImpl, eagerImpl, StateT.run_mk, hf, pure_bind]
        refine OracleComp.EvalDistEq.bind_congr_of_support _ fun e he => ?_
        obtain ⟨s', hs', hss⟩ := lazyFill_eq_some I hf he
        obtain rfl := hss s rfl
        simp [eagerLook, hs']
      | none =>
        -- A hashed message: its missing `s` is drawn first.
        simp only [lazyImpl, StateT.run_mk, hf, map_eq_bind_pure_comp, bind_assoc,
          Function.comp_apply, pure_bind]
        refine EvalDistEq.symm (((lazyFill_evalDistEq_lazySet I hf).bind_left _).trans ?_)
        simp only [bind_assoc]
        refine EvalDistEq.bind_right _ fun s =>
          OracleComp.EvalDistEq.bind_congr_of_support _ fun e he => ?_
        have hs : lazyFind m (lazySet m (r, some s) L) = some (r, some s) := by
          rw [lazyFind_lazySet _ _ _ _ (by simp [hf])]
          simp
        obtain ⟨s', hs', hss⟩ := lazyFill_eq_some I hs he
        obtain rfl := hss s rfl
        simp [eagerImpl, eagerLook, hs']
  · cases hf : lazyFind m L with
    | none =>
      have h1 : (lazyFill I L >>= fun e => (eagerImpl (idealPair I) (.inr m)).run e) =ᵈ
          (lazyFill I L >>= fun e => idealPair I >>= fun p =>
            pure (p.2, Function.update e m (some p))) :=
        OracleComp.EvalDistEq.bind_congr_of_support _ fun e he => by
          simp [eagerImpl, eagerLook, lazyFill_eq_none I hf he, map_eq_bind_pure_comp]
      refine EvalDistEq.trans ?_ ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans h1.symm)
      simp only [lazyImpl, StateT.run_mk, hf, idealPair, lazyFill, fillDraw, bind_assoc,
        pure_bind, map_eq_bind_pure_comp, Function.comp_apply]
      exact EvalDistEq.rfl
    | some v =>
      obtain ⟨r, o⟩ := v
      simp only [lazyImpl, eagerImpl, StateT.run_mk, hf, pure_bind]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun e he => ?_
      obtain ⟨s', hs', -⟩ := lazyFill_eq_some I hf he
      simp [eagerLook, hs']

/-- The ideal world wins as often as the eager world of ideal pairs. -/
private theorem romProb_romGame_eq_eager [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (I : R → ProbComp (Option S)) (game : OracleComp (RoGameSpec Msg S R) Bool) :
    romProb (romGame (simulator I) ∅ game) =
      Pr{let b ← (simulateQ (eagerImpl (idealPair I)) game).run' (fun _ => none)}[b = true] := by
  -- The nested ideal world is one handler on the pair of caches.
  have hflat := OracleComp.simulateQ_run_simulateQ_run_evalDistEq (Msg →ₒ R).romImpl
    (idealImpl (simulator I)) (flatImpl I) (fun t s q => by
      simp only [flatImpl, StateT.run_mk, Functor.map_map]
      simp) game ∅ ∅
  -- The lazy world maps to it by its caches.
  have h2 := (QueryImpl.IntertwinesOn.of_evalDistEq (inv := fun _ => True)
    (fill := fun L => (pure (lazyCaches L) : ProbComp _)) (impl₁ := lazyImpl I)
    (impl₂ := flatImpl I) fun t L _ => by
      simp only [pure_bind]
      rw [← run_lazyImpl_lazyCaches, map_eq_bind_pure_comp]
      exact EvalDistEq.rfl).evalDist_simulateQ_run (fun _ _ _ _ _ => trivial) game [] trivial
    (fun b _ => (pure (b = true) : ProbComp Prop))
  -- The lazy world maps to the eager one by the draws of the missing `s`.
  have h3 := (QueryImpl.IntertwinesOn.of_evalDistEq (inv := fun _ => True)
    (fill := lazyFill I) (impl₁ := lazyImpl I)
    (impl₂ := eagerImpl (idealPair I)) fun t L _ =>
      run_lazyImpl_bind_lazyFill I t L).evalDist_simulateQ_run
    (fun _ _ _ _ _ => trivial) game [] trivial (fun b _ => (pure (b = true) : ProbComp Prop))
  -- Those draws are never read.
  have h4 := (EvalDistEq.bind_right ((simulateQ (lazyImpl I) game).run []) fun z =>
    OracleComp.EvalDistEq.bind_const (lazyFill I z.2)
      (pure (z.1 = true) : ProbComp Prop)).evalDist_eq
  have h0 : lazyCaches ([] : List (Msg × R × Option S)) = (∅, ∅) := rfl
  simp only [h0, pure_bind, lazyFill] at h2 h3
  have h5 := hflat.prEvent_eq (fun z => z.1.1 = true)
  unfold romProb romGame
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map] at h5 ⊢
  rw [h5]
  change 𝒟[_] {True} = 𝒟[_] {True}
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [← h3, h4, h2]

/-- **Against the simulator of Brier et al., a game wins about as often in both worlds.**

A game with `q` calls has chances at most `q ε` apart, with the simulator built on the sampler.

This is the proof of Lemma 11 of Brier et al., with the simulator named. -/
theorem IsGenAdmissible.romProb_simulator_close [DecidableEq Msg] [SampleableType S]
    [SampleableType R] [Fintype S] [DecidableEq R] {F : S → R} {I : R → ProbComp (Option S)}
    {ε : ℝ} (h : IsGenAdmissible F I ε) (game : OracleComp (RoGameSpec Msg S R) Bool) {q : ℕ}
    (hq : IsQueryBoundP game (isCall · = true) q) :
    realProbRo F game ≤ romProb (romGame (simulator I) ∅ game) + q * ENNReal.ofReal ε ∧
      romProb (romGame (simulator I) ∅ game) ≤ realProbRo F game + q * ENNReal.ofReal ε := by
  rw [realProbRo_eq_eager, romProb_romGame_eq_eager]
  let : MeasurableSpace (Bool × (Msg → Option (S × R))) := ⊤
  -- The two eager worlds differ by at most `ε` on each call.
  have htv := measureETVDist_eagerImpl_run_le (realPair F) (idealPair I)
    (measureETVDist_realPair_idealPair_le h) game hq (fun _ => none)
  have hrun : ∀ pair : ProbComp (S × R),
      Pr{let b ← (simulateQ (eagerImpl pair) game).run' (fun _ => none)}[b = true] =
        Pr{let z ← (simulateQ (eagerImpl pair) game).run (fun _ => none)}[z.1 = true] := by
    intro pair
    simp [StateT.run'_eq]
  rw [hrun, hrun]
  constructor
  · exact (prEvent_le_prEvent_add_measureETVDist _ _ _ measurable_from_top).trans
      (add_le_add le_rfl htv)
  · rw [measureETVDist_comm] at htv
    exact (prEvent_le_prEvent_add_measureETVDist _ _ _ measurable_from_top).trans
      (add_le_add le_rfl htv)

/-- **A generalized admissible encoding gives an indifferentiable hash**, Lemma 11 of Brier et al.

A game with `q` calls tells the two worlds apart with chance at most `q ε`.

Brier et al. state `2 q ε` in a distance twice this one, over twice as many calls. -/
theorem IsGenAdmissible.indifferentiableRo [DecidableEq Msg] [SampleableType S]
    [SampleableType R] [Fintype S] [DecidableEq R] {F : S → R} {I : R → ProbComp (Option S)}
    {ε : ℝ} (h : IsGenAdmissible F I ε) :
    IndifferentiableRo Msg F (fun q => q * ENNReal.ofReal ε) :=
  ⟨_, ∅, simulator I, asksOnce_simulator I, fun game _ hq => h.romProb_simulator_close game hq⟩

end EthLib.Cryptography.AdmissibleEncoding
