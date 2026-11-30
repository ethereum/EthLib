module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic
public import EthLib.Cryptography.Proofs.RandomOracleRelabel

/-!
# Proofs: relabelling the states and the digests of a game with duplexing calls

A bijection of states maps a uniform permutation to a uniform permutation.

A bijection of digests or of states maps a random oracle to a random oracle.

So both worlds of a game keep their laws when its states and digests are relabelled.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {A A' Msg Dg Dg' σ : Type}

/-- The calls of a game over `A'` and `Dg'`, asked over `A` and `Dg` through the bijections. -/
def duplexLens (e : A ≃ A') (g : Dg ≃ Dg') :
    PFunctor.Lens (DuplexGameSpec A' Msg Dg').toPFunctor (DuplexGameSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl (.inl (.inl n)) => .inl (.inl (.inl n))
    | .inl (.inl (.inr (.inl x))) => .inl (.inl (.inr (.inl (e.symm x))))
    | .inl (.inl (.inr (.inr y))) => .inl (.inl (.inr (.inr (e.symm y))))
    | .inl (.inr m) => .inl (.inr m)
    | .inr x => .inr (e.symm x)
  toFunB
    | .inl (.inl (.inl _)) => id
    | .inl (.inl (.inr (.inl _))) => e
    | .inl (.inl (.inr (.inr _))) => e
    | .inl (.inr _) => g
    | .inr _ => e

/-- The random oracles over `A` and `Dg`, asked through those over `A'` and `Dg'`. -/
def duplexRomRelabel (e : A ≃ A') (g : Dg ≃ Dg') :
    QueryImpl (DuplexRomSpec Msg Dg A) (OracleComp (DuplexRomSpec Msg Dg' A'))
  | .inl n => (liftM ((DuplexRomSpec Msg Dg' A').query (.inl n)) :
      OracleComp (DuplexRomSpec Msg Dg' A') (Fin (n + 1)))
  | .inr (.inl m) => g.symm <$> (liftM ((DuplexRomSpec Msg Dg' A').query (.inr (.inl m))) :
      OracleComp (DuplexRomSpec Msg Dg' A') Dg')
  | .inr (.inr x) => e.symm <$> (liftM ((DuplexRomSpec Msg Dg' A').query (.inr (.inr (e x)))) :
      OracleComp (DuplexRomSpec Msg Dg' A') A')

/-- A simulator over `A` and `Dg`, run over `A'` and `Dg'` through the bijections. -/
def duplexRelabelSim (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (PermSpec A') (StateT σ (OracleComp (DuplexRomSpec Msg Dg' A')))
  | .inl x => StateT.mk fun s =>
    (fun z => (e z.1, z.2)) <$> simulateQ (duplexRomRelabel e g) ((S (.inl (e.symm x))).run s)
  | .inr y => StateT.mk fun s =>
    (fun z => (e z.1, z.2)) <$> simulateQ (duplexRomRelabel e g) ((S (.inr (e.symm y))).run s)

/-- Relabelling keeps the cost of a game. -/
theorem withinDuplexCost_mapLens (e : A ≃ A') (g : Dg ≃ Dg') {hashCost : Msg → ℕ} {α : Type}
    {game : OracleComp (DuplexGameSpec A' Msg Dg') α} {N : ℕ}
    (hN : WithinDuplexCost hashCost game N) :
    WithinDuplexCost hashCost (game.mapLens (duplexLens e g)) N := by
  have hc : ∀ t, duplexQueryCost hashCost ((duplexLens (Msg := Msg) e g).toFunA t) =
      duplexQueryCost hashCost t := by
    rintro (((n | x | y) | m) | x) <;> rfl
  exact isQueryBound_mapLens_of_cost _ hc hN

/-- Relabelling keeps the duplex discipline, when the call predicates agree through `e`. -/
theorem duplexCalls_mapLens (e : A ≃ A') (g : Dg ≃ Dg') {ok : List A → A → Prop}
    {ok' : List A' → A' → Prop} (hok : ∀ hist x, ok' hist x → ok (hist.map e.symm) (e.symm x))
    {α : Type} {game : OracleComp (DuplexGameSpec A' Msg Dg') α} {hist : List A'}
    (hD : DuplexCalls ok' game hist) :
    DuplexCalls ok (game.mapLens (duplexLens e g)) (hist.map e.symm) := by
  induction game generalizing hist with
  | pure a => trivial
  | queryBind q k ih =>
    rcases q with (((n | x | y) | m) | x)
    · exact fun u => ih _ (hD _)
    -- A permutation query after a duplexing call breaks both disciplines.
    · cases hist
      · exact fun u => ih _ (hD _)
      · exact hD.elim
    · cases hist
      · exact fun u => ih _ (hD _)
      · exact hD.elim
    · exact fun u => ih _ (hD _)
    -- A duplexing call: its answer `u` reads as `e u` in the original game.
    · refine ⟨hok _ _ hD.1, fun u => ?_⟩
      have h := ih _ (hD.2 (e u))
      rw [List.map_cons, e.symm_apply_apply] at h
      exact h

/-- **The real world keeps its law under relabelling.**

The hash over `A'` reads the hash over `A` through the bijections. -/
theorem duplexRealRun_mapLens_evalDistEq [FinEnum A] [FinEnum A'] (e : A ≃ A') (g : Dg ≃ Dg')
    (H : (A → A) → Msg → Dg) {α : Type} (game : OracleComp (DuplexGameSpec A' Msg Dg') α) :
    duplexRealRun (fun π msg => g (H (fun a => e.symm (π (e a))) msg)) game =ᵈ
      duplexRealRun H (game.mapLens (duplexLens e g)) := by
  -- Over `e.permCongr π`, the game runs as the relabelled game over `π`.
  have hrun : ∀ π : Equiv.Perm A,
      simulateQ (duplexRealImpl (fun π msg => g (H (fun a => e.symm (π (e a))) msg))
        (e.permCongr π)) game = simulateQ (duplexRealImpl H π) (game.mapLens (duplexLens e g)) := by
    intro π
    have hH : (fun a => e.symm (e.permCongr π (e a))) = π := by
      funext a
      simp [Equiv.permCongr_apply]
    rw [OracleComp.simulateQ_mapLens]
    congr 1
    funext t
    rcases t with (((n | x | y) | m) | x)
    · exact (id_map _).symm
    · change (pure _ : ProbComp A') = e <$> (pure _ : ProbComp A)
      rw [map_pure]
      rfl
    · change (pure _ : ProbComp A') = e <$> (pure _ : ProbComp A)
      rw [map_pure]
      rfl
    · change (pure (g (H (fun a => e.symm (e.permCongr π (e a))) m)) : ProbComp Dg') =
        g <$> pure (H π m)
      rw [map_pure, hH]
    · change (pure _ : ProbComp A') = e <$> (pure _ : ProbComp A)
      rw [map_pure]
      rfl
  unfold duplexRealRun
  refine (uniformPerm_permCongr_bind_evalDistEq e _).symm.trans ?_
  simp only [hrun]
  exact EvalDistEq.rfl

/-- The calls to the random oracles over `A` and `Dg`, asked over `A'` and `Dg'`. -/
private def duplexRomLens (e : A ≃ A') (g : Dg ≃ Dg') :
    PFunctor.Lens (DuplexRomSpec Msg Dg A).toPFunctor (DuplexRomSpec Msg Dg' A').toPFunctor :=
  relabelLens (hs := DuplexOracleSpec Msg Dg A) (hs' := DuplexOracleSpec Msg Dg' A') (Sum.map id e)
    fun
      | .inl _ => g.symm
      | .inr _ => e.symm

/-- The relabelled random oracles are the transport along the lens of random oracles. -/
private theorem duplexRomRelabel_eq (e : A ≃ A') (g : Dg ≃ Dg') :
    duplexRomRelabel (Msg := Msg) e g = (QueryImpl.id' _).comapLens (duplexRomLens e g) := by
  funext t
  rcases t with n | m | x <;> rfl

/-- The relabelled simulator on the game is the transported image of the relabelled game. -/
private theorem duplexIdeal_relabelSim (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {α : Type} (game : OracleComp (DuplexGameSpec A' Msg Dg') α) :
    (simulateQ (duplexIdealImpl (duplexRelabelSim e g S)) game).run' s₀ =
      ((simulateQ (duplexIdealImpl S) (game.mapLens (duplexLens e g))).run' s₀).mapLens
        (duplexRomLens e g) := by
  rw [mapLens_eq_simulateQ, ← duplexRomRelabel_eq, QueryImpl.simulateQ_mapStateTBase_run',
    OracleComp.simulateQ_mapLens]
  congr 2
  funext t
  rcases t with (((n | x | y) | m) | x) <;> apply StateT.ext <;> intro s <;>
    simp [duplexLens, duplexIdealImpl, duplexRelabelSim, duplexRomRelabel,
      QueryImpl.mapStateTBase, StateT.run_map]
  -- A duplexing call at `x` is asked at `e (e.symm x)`.
  rw [e.apply_symm_apply]

/-- Random oracles read through bijections of their states and digests are random oracles. -/
private theorem romImpl_mapLens_duplexRomLens [DecidableEq Msg] [DecidableEq A] [DecidableEq A']
    [SampleableType Dg] [SampleableType Dg'] [SampleableType A] [SampleableType A']
    (e : A ≃ A') (g : Dg ≃ Dg') {β : Type} (oa : OracleComp (DuplexRomSpec Msg Dg A) β) :
    (simulateQ (DuplexOracleSpec Msg Dg' A').romImpl (oa.mapLens (duplexRomLens e g))).run' ∅ =ᵈ
      (simulateQ (DuplexOracleSpec Msg Dg A).romImpl oa).run' ∅ :=
  romImpl_mapLens_relabel_evalDistEq _ (Sum.map_injective.2 ⟨fun _ _ h => h, e.injective⟩) _ oa

/-- **The ideal world keeps its law under relabelling.** -/
theorem duplexIdealRun_mapLens_evalDistEq [DecidableEq Msg] [DecidableEq A] [DecidableEq A']
    [SampleableType Dg] [SampleableType Dg'] [SampleableType A] [SampleableType A']
    (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {α : Type} (game : OracleComp (DuplexGameSpec A' Msg Dg') α) :
    duplexIdealRun (duplexRelabelSim e g S) s₀ game =ᵈ
      duplexIdealRun S s₀ (game.mapLens (duplexLens e g)) := by
  unfold duplexIdealRun duplexRomRun
  rw [duplexIdeal_relabelSim]
  exact romImpl_mapLens_duplexRomLens e g _

/-- **Relabelling a simulator keeps its bound on the queries to the random oracles.** -/
theorem isQueryBoundP_duplexRelabelSim (e : A ≃ A') (g : Dg ≃ Dg')
    {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))} {n : ℕ}
    (hS : ∀ t s, IsQueryBoundP ((S t).run s) (·.isRight = true) n)
    (t : (PermSpec A').Domain) (s : σ) :
    IsQueryBoundP ((duplexRelabelSim e g S t).run s) (·.isRight = true) n := by
  -- A coin stays a coin, and a query of either random oracle stays one.
  have hstep : ∀ {β : Type} {X : OracleComp (DuplexRomSpec Msg Dg A) β} {m : ℕ},
      IsQueryBoundP X (·.isRight = true) m →
        IsQueryBoundP (simulateQ (duplexRomRelabel e g) X) (·.isRight = true) m := by
    intro β X m hX
    refine hX.simulateQ_of_step (fun t ht => ?_) fun t ht => ?_
    · rcases t with k | msg | x
      · simp at ht
      · simp [duplexRomRelabel]
      · simp [duplexRomRelabel]
    · rcases t with k | msg | x
      · simp [duplexRomRelabel]
      · simp at ht
      · simp at ht
  -- A forward and an inverse query each run the simulator once, relabelled.
  rcases t with x | y <;>
    simpa [duplexRelabelSim, isQueryBoundP_map_iff] using hstep (hS _ s)

end EthLib.Cryptography.Sponge
