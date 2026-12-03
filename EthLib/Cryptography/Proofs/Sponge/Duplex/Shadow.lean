module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Bridge

/-!
# Proofs: the shadow world, which answers each duplexing call with its oracle

The shadow world records each duplexing call as the simulator would.

It agrees with the world in which the simulator answers the calls, until they disagree on a call.

Under the duplex discipline, it has the law of the ideal world with duplexing calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Duplex

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

variable {Dg E C Msg : Type} [DecidableEq Msg] [SampleableType Dg] [SampleableType E]
  [SampleableType C] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [XorOp Dg] [XorOp E]
  (P : Padding Msg (Dg × E))

/-! ## The shadow world -/

/-- **The shadow world**: a duplexing call asks its oracle, and the simulator records the pair. -/
noncomputable def shadowImpl :
    QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (SimState Dg E C) (OracleComp (DuplexRomSpec Msg Dg (SpongeState Dg E C)))) where
  toFun
    | .inl t => duplexIdealImpl (duplexSimulator P) (.inl t)
    | .inr x => StateT.mk fun σ => do
      let y ← duplexCallQuery (Msg := Msg) x
      pure (y, σ.recordFwd x y)

/-- A duplexing call of the shadow world, folded. -/
theorem foldRom_shadow_call_run (x : SpongeState Dg E C) (s : FState Msg Dg E C) :
    ((foldRom (shadowImpl P)) (.inr x)).run s = fStep x s := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [shadowImpl, fStep, Functor.map_map]

/-- The shadow world answers every call but a duplexing call as the ideal world. -/
theorem foldRom_shadow_inl (t : (GameSpec (SpongeState Dg E C) Msg Dg).Domain) :
    (foldRom (shadowImpl P)) (.inl t) = (foldRom (duplexIdealImpl (duplexSimulator P))) (.inl t) :=
  rfl

/-! ## The book of a run -/

/-- The book of a run: its new answers, its duplexing answers, and two flags. -/
structure Book (A : Type) where
  /-- The new forward answers and the new duplexing answers. -/
  dF : List A
  /-- The new inverse answers. -/
  dI : List A
  /-- The duplexing answers, the most recent first. -/
  hist : List A
  /-- A duplexing call broke the discipline. -/
  viol : Prop
  /-- The two worlds disagreed on a duplexing call. -/
  flag : Prop

/-- The empty book. -/
def Book.init {A : Type} : Book A := ⟨[], [], [], False, False⟩

/-- The path to `x` pads a message, so a new forward query at `x` gets the hash. -/
def RootedFinal (σ : SimState Dg E C) (x : SpongeState Dg E C) : Prop :=
  match chainOf σ.chains x with
  | some (r, β) => (P.unpad (β ++ [blockTo r x])).isSome = true
  | none => False

/-- **The two worlds disagree on a duplexing call at `x`**: their answers there may differ. -/
def Disagree (s : FState Msg Dg E C) (x : SpongeState Dg E C) : Prop :=
  match s.1.edges.lookup x with
  -- A recorded call: its oracle has no answer there, or another one.
  | some y => s.2 (.inr x) ≠ some y
  -- A new call: the simulator would answer with the hash, or the oracle has answered already.
  | none => RootedFinal P s.1 x ∨ s.2 (.inr x) ≠ none

open scoped Classical in
/-- The book after a step from the state `s` with the answer `a`. -/
noncomputable def bookUpd (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) :
    (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain) → FState Msg Dg E C →
      (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Range t → Book (SpongeState Dg E C) →
        Book (SpongeState Dg E C)
  | .inl (.inl (.inr (.inl x))), s, a, b =>
    { b with dF := if s.1.edges.lookup x = none ∧ (RootedFinal P s.1 x ∨ s.2 (.inr x) = none)
        then a :: b.dF else b.dF }
  | .inl (.inl (.inr (.inr y))), s, a, b =>
    { b with dI := if (s.1.edges.map Prod.swap).lookup y = none then a :: b.dI else b.dI }
  | .inr x, s, a, b =>
    { dF := if s.2 (.inr x) = none then a :: b.dF else b.dF
      dI := b.dI
      hist := a :: b.hist
      viol := b.viol ∨ ¬ ok b.hist x
      flag := b.flag ∨ Disagree P s x }
  | _, _, _, b => b

/-- The world in which the simulator answers the duplexing calls, with the book. -/
noncomputable def augSim (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) :
    QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (FState Msg Dg E C × Book (SpongeState Dg E C)) ProbComp) :=
  (foldRom (simImpl P)).extendState fun t s a _ b => bookUpd P ok t s a b

/-- The shadow world, with the book. -/
noncomputable def augShadow (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) :
    QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (FState Msg Dg E C × Book (SpongeState Dg E C)) ProbComp) :=
  (foldRom (shadowImpl P)).extendState fun t s a _ b => bookUpd P ok t s a b

/-! ## Identical until a disagreement -/

/-- Where the worlds agree, the simulator answers a duplexing call as its oracle. -/
theorem fwdStep_eq_fStep (x : SpongeState Dg E C) (s : FState Msg Dg E C)
    (h : ¬ Disagree P s x) : fwdStep P x s = fStep x s := by
  obtain ⟨σ, c⟩ := s
  simp only [Disagree] at h
  unfold fwdStep
  rcases hy : σ.edges.lookup x with _ | y
  · simp only [hy, not_or, not_not, RootedFinal] at h
    obtain ⟨h1, -⟩ := h
    rcases hch : chainOf σ.chains x with _ | ⟨r, β⟩
    · rfl
    · simp only [hch, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
        Bool.not_eq_true] at h1
      simp only [h1]
  · simp only [hy, not_not] at h
    simp [fStep, h, SimState.recordFwd_eq, hy]

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- A flag stays raised. -/
theorem bookUpd_flag (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop)
    (t : (DuplexGameSpec (SpongeState Dg E C) Msg Dg).Domain) (s : FState Msg Dg E C) (a)
    (b : Book (SpongeState Dg E C)) (hb : b.flag) : (bookUpd P ok t s a b).flag := by
  rcases t with ((n | x | y) | m) | x
  all_goals first | exact hb | exact Or.inl hb

omit [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- The two worlds with the book keep a raised flag. -/
theorem preservesInv_aug_flag (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop)
    (impl : QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
      (StateT (FState Msg Dg E C) ProbComp)) :
    QueryImpl.PreservesInv (impl.extendState fun t s a _ b => bookUpd P ok t s a b)
      fun s => s.2.flag := by
  intro t s hs z hz
  rw [QueryImpl.mem_support_extendState_run_iff] at hz
  rw [hz.2]
  exact bookUpd_flag P ok t _ _ _ hs

/-- **The two worlds agree until they disagree on a duplexing call.** -/
theorem agreeUntilBad_augSim_augShadow
    (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) :
    QueryImpl.AgreeUntilBad (augSim P ok) (augShadow P ok) fun s => s.2.flag := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t s _ => ?_
  rcases t with t | x
  · exact Or.inl rfl
  · by_cases hd : Disagree P s.1 x
    · -- A disagreement raises the flag on both sides.
      have hflag : ∀ impl : QueryImpl (DuplexGameSpec (SpongeState Dg E C) Msg Dg)
          (StateT (FState Msg Dg E C) ProbComp),
          ∀ z ∈ support (((impl.extendState fun t s a _ b => bookUpd P ok t s a b) (.inr x)).run s),
            z.2.2.flag := by
        intro impl z hz
        rw [QueryImpl.mem_support_extendState_run_iff] at hz
        rw [hz.2]
        exact Or.inr hd
      exact Or.inr ⟨hflag _, hflag _⟩
    · left
      simp only [augSim, augShadow, QueryImpl.extendState_apply, foldRom_simImpl_call_run,
        foldRom_shadow_call_run, fwdStep_eq_fStep P x s.1 hd]

/-! ## The shadow world and the ideal world -/

omit [DecidableEq Msg] in
/-- **The shadow world is the ideal world with duplexing calls**, under the duplex discipline. -/
theorem run'_shadow_eq {ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop} {α : Type}
    (game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α) :
    ∀ hist σ σ', DuplexCalls ok game hist → (hist = [] → σ = σ') →
      (simulateQ (shadowImpl P) game).run' σ =
        (simulateQ (duplexIdealImpl (duplexSimulator P)) game).run' σ' := by
  induction game using OracleComp.inductionOn with
  | pure a => intros; simp
  | query_bind t k ih =>
    intro hist σ σ' hD hσ
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    simp only [← StateT.run'_eq]
    rcases t with ((n | q) | m) | x
    · simp only [shadowImpl, duplexIdealImpl]
      simp only [StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u hist σ σ' (hD u) hσ
    · -- A permutation query comes before every duplexing call, so the two states agree.
      rcases hist with _ | ⟨h, hist⟩
      · obtain rfl := hσ rfl
        exact bind_congr fun u => ih u.1 [] u.2 u.2 (hD u.1) fun _ => rfl
      · exact hD.elim
    · simp only [shadowImpl, duplexIdealImpl]
      simp only [StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u hist σ σ' (hD u) hσ
    · simp only [shadowImpl, duplexIdealImpl]
      simp only [StateT.run_mk, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun y => ih y (y :: hist) _ _ (hD.2 y) fun h => absurd h (by simp)

/-- **The folded shadow world is the ideal world with duplexing calls**, under the discipline. -/
theorem run'_fold_shadow_eq {ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop}
    (iv : SpongeState Dg E C) {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α}
    (hD : DuplexCalls ok game []) :
    (simulateQ (foldRom (shadowImpl P)) game).run' (SimState.init iv, ∅) =
      duplexIdealRun (duplexSimulator P) (SimState.init iv) game := by
  rw [duplexIdealRun, duplexRomRun, ← run'_shadow_eq P game [] _ _ hD fun _ => rfl]
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT]

/-- The world of the simulator with the book, as the ideal world of the sponge, in chance. -/
theorem prEvent_augSim_eq (iv : SpongeState Dg E C)
    (ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop) {α : Type}
    (game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α) (p : α → Prop) :
    Pr{let z ← (simulateQ (augSim P ok) game).run ((SimState.init iv, ∅), Book.init)}[p z.1] =
      Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) (simulateQ toOne game)).run'
          (SimState.init iv))).run' ∅}[p a] := by
  rw [augSim, prEvent_extendState_run]
  exact (foldOne_evalDistEq_simImpl P iv game).prEvent_eq p

/-- The shadow world with the book, as the ideal world with duplexing calls, in chance. -/
theorem prEvent_augShadow_eq (iv : SpongeState Dg E C)
    {ok : List (SpongeState Dg E C) → SpongeState Dg E C → Prop} {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α}
    (hD : DuplexCalls ok game []) (p : α → Prop) :
    Pr{let z ← (simulateQ (augShadow P ok) game).run ((SimState.init iv, ∅), Book.init)}[p z.1] =
      Pr{let a ← duplexIdealRun (duplexSimulator P) (SimState.init iv) game}[p a] := by
  rw [augShadow, prEvent_extendState_run, run'_fold_shadow_eq P iv hD]

end EthLib.Cryptography.Sponge.Duplex
