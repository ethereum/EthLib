module

public import EthLib.Cryptography.Proofs.Sponge.Bound
public import EthLib.Cryptography.Proofs.Sponge.Ideal
public import EthLib.Cryptography.Proofs.Sponge.Real

/-!
# Proofs: the two sides of the combined game agree until an answer differs

The real side is the real world over independent answers, and the ideal side the ideal world.

On the ideal side, an answer differs only after a collision, so rarely.

The games agree until bad: the fundamental lemma of [Bellare, Rogaway, Eurocrypt 2006][br], §3.

[br]: https://eprint.iacr.org/2004/331
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Indiff

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-! ## The two sides of the combined game agree until an answer differs -/

/-- One step of the folded ideal side of the combined game. -/
theorem foldIdeal_run (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) :
    ((foldIdeal P iv) t).run (cs, c) = (fun z => (z.1.1.2, (z.1.2, z.2))) <$>
      (simulateQ (ASpec Msg Dg E C).romImpl ((combStep P iv t).run cs)).run c := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [combIdeal, StateT.run_map, simulateQ_map, Functor.map_map]

/-- While no answer differs, the two answers agree, and a differing answer stays recorded. -/
theorem combStep_answer_eq (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain)
    (cs : CState Dg E C Msg) (c : ACache Msg Dg E C) {w}
    (hw : w ∈ support ((simulateQ (ASpec Msg Dg E C).romImpl
      ((combStep P iv t).run cs)).run c)) :
    (w.1.2.diff = false → w.1.1.1 = w.1.1.2) ∧ (cs.diff = true → w.1.2.diff = true) := by
  rcases t with (n | x | y) | m
  · simp [combStep, unifFwdImpl] at hw
    obtain ⟨u, rfl⟩ := hw
    exact ⟨fun _ => rfl, id⟩
  · obtain ⟨u, r, -, hz⟩ := combFwd_support P iv x cs c hw
    rw [hz]
    simp only [fwdOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h => h.2, fun h => by simp [h]⟩
  · obtain ⟨u, rfl⟩ := combInverse_support iv y cs c hw
    simp only [invOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h => h.2, fun h => by simp [h]⟩
  · obtain ⟨w', c₁, d, -, -, hz⟩ := combHash_support P iv m cs c hw
    rw [hz]
    simp only [hashOut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
    exact ⟨fun h => h.2, fun h => by simp [h]⟩

/-- The two sides of the combined game agree until an answer differs. -/
theorem agreeUntilBad_foldReal_foldIdeal :
    QueryImpl.AgreeUntilBad (foldReal P iv) (foldIdeal P iv)
      fun s : CState Dg E C Msg × ACache Msg Dg E C => s.1.diff = true := by
  intro t s _ Q
  rw [foldReal_run, foldIdeal_run, prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun w hw => ?_
  have h := (combStep_answer_eq P iv t s.1 s.2 hw).1
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h (by simpa using h2)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h (by simpa using h2)]
    exact ⟨h1, h2⟩

/-- A differing answer stays recorded, with either answer. -/
theorem preservesInv_foldComb_diff (sel : Selector Dg E C Msg) :
    QueryImpl.PreservesInv (foldComb P iv sel)
      fun s : CState Dg E C Msg × ACache Msg Dg E C => s.1.diff = true := by
  intro t s hs z hz
  obtain ⟨w, hw, hz2⟩ := mem_support_foldComb_run P iv sel t s hz
  rw [hz2]
  exact (combStep_answer_eq P iv t s.1 s.2 hw).2 hs

/-! ## The ideal side of the combined game -/

/-- The folded ideal side, run, is the ideal side under the random oracles. -/
theorem run_simulateQ_foldIdeal {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α) (cs : CState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (simulateQ (ASpec Msg Dg E C).romImpl ((simulateQ (combIdeal P iv) oa).run cs)).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (foldIdeal P iv) oa).run (cs, c) :=
  simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ oa cs c

/-- The output of the visible game with its end phase is the output of the game alone. -/
theorem visRun_output (pre : Bool) {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α) (vs : VState Dg E C Msg)
    (c : ACache Msg Dg E C) :
    (fun z => z.1.1) <$> (simulateQ (ASpec Msg Dg E C).romImpl (visRun P iv pre oa vs)).run c =ᵈ
      (simulateQ (ASpec Msg Dg E C).romImpl
        ((simulateQ (visImpl P iv pre) oa).run' vs)).run' c := by
  simp only [visRun, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind,
    map_pure, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun w => EvalDistEq.bind_const _ _

/-- An event has the same chance on the real side of the combined game and over independent answers.
-/
theorem prEvent_foldReal_eq_funImpl [FinEnum (SpongeState Dg E C)] {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α) (p : α → Prop) :
    Pr{let z ← (simulateQ (foldReal P iv) oa).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      p z.1] = Pr{let a ← (simulateQ (funImpl P iv) oa).run' ([], false)}[p a] := by
  rw [← (combReal_run_evalDistEq P iv oa).prEvent_eq p, StateT.run'_eq, prEvent_map]

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]

/-- **The ideal side of the combined game is the ideal world**, in law. -/
theorem foldIdeal_evalDistEq_idealGame {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α) :
    (simulateQ (foldIdeal P iv) oa).run' ((CState.init iv : CState Dg E C Msg), ∅) =ᵈ
      (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅ := by
  have e1 : (simulateQ (foldIdeal P iv) oa).run' ((CState.init iv : CState Dg E C Msg), ∅) =
      (simulateQ (ASpec Msg Dg E C).romImpl ((simulateQ (combIdeal P iv) oa).run'
        (CState.init iv : CState Dg E C Msg))).run' ∅ := by
    rw [StateT.run'_eq, StateT.run'_eq, StateT.run'_eq, simulateQ_map, StateT.run_map,
      run_simulateQ_foldIdeal, Functor.map_map, Functor.map_map]
  have hv : (simulateQ (combIdeal P iv) oa).run' (CState.init iv : CState Dg E C Msg) =
      (simulateQ (visImpl P iv true) oa).run' (SimState.init iv, [], false) := by
    have h2 : Prod.map id CState.vis <$> (simulateQ (combIdeal P iv) oa).run
        (CState.init iv : CState Dg E C Msg) =
        (simulateQ (visImpl P iv true) oa).run (SimState.init iv, [], false) :=
      map_run_combIdeal P iv oa _
    rw [StateT.run'_eq, StateT.run'_eq, ← h2, Functor.map_map]
    rfl
  have hf : (simulateQ (visImpl P iv false) oa).run' ((SimState.init iv : SimState Dg E C),
      ([] : List Msg), false) = (simulateQ (idealTImpl P) oa).run' (SimState.init iv) := by
    have h3 : Prod.map id Prod.fst <$> (simulateQ (visImpl P iv false) oa).run
        ((SimState.init iv : SimState Dg E C), ([] : List Msg), false) =
        (simulateQ (idealTImpl P) oa).run (SimState.init iv) :=
      map_run_visImpl_false P iv oa _
    rw [StateT.run'_eq, StateT.run'_eq, ← h3, Functor.map_map]
    rfl
  rw [e1, hv]
  calc _ =ᵈ (fun z => z.1.1) <$> (simulateQ (ASpec Msg Dg E C).romImpl
        (visRun P iv true oa (SimState.init iv, [], false))).run ∅ :=
          (visRun_output P iv _ oa _ _).symm
    _ =ᵈ (fun z => z.1.1) <$> (simulateQ (ASpec Msg Dg E C).romImpl
        (visRun P iv false oa (SimState.init iv, [], false))).run ∅ :=
          (visRun_true_evalDistEq_false P iv oa _ _).map _
    _ =ᵈ _ := visRun_output P iv _ oa _ _
    _ = _ := by rw [hf]
    _ =ᵈ _ := idealTGame_evalDistEq_idealGame P iv oa

/-- An event has the same chance on the ideal side of the combined game and in the ideal world. -/
theorem prEvent_foldIdeal_eq_ideal {α : Type}
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α) (p : α → Prop) :
    Pr{let z ← (simulateQ (foldIdeal P iv) oa).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      p z.1] = Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅}[p a] := by
  rw [← (foldIdeal_evalDistEq_idealGame P iv oa).prEvent_eq p, StateT.run'_eq, prEvent_map]

omit [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] in
/-- **A differing answer on the ideal side is a bad end of the visible run and its end phase.** -/
theorem prEvent_foldIdeal_diff_le_visRun {α : Type}
    -- `oa` is the game, with its output of type `α`.
    (oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α)
    -- A bad event on a visible state and a cache.
    (bad : VState Dg E C Msg → ACache Msg Dg E C → Prop)
    -- Every end of the ideal side with a differing answer has the bad event.
    (hdiff : ∀ z ∈ support ((simulateQ (foldIdeal P iv) oa).run
      ((CState.init iv : CState Dg E C Msg), ∅)), z.2.1.diff = true → bad z.2.1.vis z.2.2)
    -- The bad event stays as the cache grows.
    (hmono : ∀ vs (c c' : ACache Msg Dg E C), c ≤ c' → bad vs c → bad vs c') :
    -- The chance of a differing answer on the ideal side is at most this.
    Pr{let z ← (simulateQ (foldIdeal P iv) oa).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      z.2.1.diff = true] ≤
      -- The chance of the bad event after the visible run without the queries of path values.
      Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl
        (visRun P iv false oa (SimState.init iv, [], false))).run ∅}[bad z.1.2 z.2] := by
  refine (prEvent_mono_of_support _ _ _ hdiff).trans ?_
  calc _ = Pr{let z ← (simulateQ (ASpec Msg Dg E C).romImpl
        ((simulateQ (visImpl P iv true) oa).run (SimState.init iv, [], false))).run ∅}[
        bad z.1.2 z.2] := by
          have h2 : Prod.map id CState.vis <$> (simulateQ (combIdeal P iv) oa).run
              (CState.init iv : CState Dg E C Msg) =
              (simulateQ (visImpl P iv true) oa).run (SimState.init iv, [], false) :=
            map_run_combIdeal P iv oa _
          rw [← h2, simulateQ_map, StateT.run_map, run_simulateQ_foldIdeal, Functor.map_map,
            prEvent_map]
          rfl
    _ ≤ _ := by
          -- The end phase only adds cached answers.
          rw [← (visRun_true_evalDistEq_false P iv oa _ ∅).prEvent_eq]
          simp only [visRun, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
          conv_lhs => rw [← bind_pure ((simulateQ (ASpec Msg Dg E C).romImpl
            ((simulateQ (visImpl P iv true) oa).run (SimState.init iv, [], false))).run ∅)]
          refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w _ => ?_
          classical
          by_cases hw : bad w.1.2 w.2
          · rw [prEvent_pure, prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_]
            · simp [hw]
            · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨e, he, rfl⟩ := hz
              exact hmono _ _ _ (endPhase_support P _ w.2 he).1 hw
          · simp [hw]

variable [Fintype C]

/-- On the ideal side, a game that costs at most `N` rarely gets a differing answer.

Its chance is at most `(N^2 + N) / |C|`. -/
theorem prEvent_foldIdeal_diff_le {α : Type}
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinCost (fun m => (P.pad m).length) oa N) :
    Pr{let z ← (simulateQ (foldIdeal P iv) oa).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      z.2.1.diff = true] ≤
      ((N * N + N : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) :=
  (prEvent_foldIdeal_diff_le_visRun P iv oa
    (fun vs c => vs.2.2 = true ∨ HiddenCollision P iv vs c)
    (fun _ hz h => bad_or_hiddenCollision_of_diff P iv (fun _ p => p.2) oa hz h)
    (fun _ _ _ hle hw => hw.imp_right (HiddenCollision.mono hle))).trans
    (prEvent_visRun_le P iv oa hN)

end EthLib.Cryptography.Sponge.Indiff
