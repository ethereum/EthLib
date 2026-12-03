module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Indifferentiability

/-!
# Proofs: games with duplexing calls move from the random-permutation to the random-oracle model

A game here runs an honest part, then an adversary, then an honest part with duplexing calls.

Its chance of any event in the real world is close to that in two random oracles.

There the adversary asks the simulator instead of the permutation.

It follows the argument of [Ristenpart, Shacham, Shrimpton, Eurocrypt 2011][rss], Theorem 3.1.

That holds here for games whose permutation queries come before the duplexing calls.

[rss]: https://hovav.net/ucsd/dist/revindiff.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/-! ## The honest parts and the adversary -/

/-- The calls of a computation with coins and the hash, as calls of a game. -/
def romToGame {S : Type} : QueryImpl (RomSpec Msg Dg) (OracleComp (DuplexGameSpec S Msg Dg)) where
  toFun
    | .inl n => liftM ((DuplexGameSpec S Msg Dg).query (.inl (.inl (.inl n))))
    | .inr m => liftM ((DuplexGameSpec S Msg Dg).query (.inl (.inr m)))

/-- The calls of an adversary, as calls of a game. -/
def advToGame {S : Type} :
    QueryImpl (GameSpec S Msg Dg) (OracleComp (DuplexGameSpec S Msg Dg)) where
  toFun t := liftM ((DuplexGameSpec S Msg Dg).query (.inl t))

/-- The calls of an honest part with duplexing calls, as calls of a game. -/
def duplexRomToGame {S : Type} :
    QueryImpl (DuplexRomSpec Msg Dg S) (OracleComp (DuplexGameSpec S Msg Dg)) where
  toFun
    | .inl n => liftM ((DuplexGameSpec S Msg Dg).query (.inl (.inl (.inl n))))
    | .inr (.inl m) => liftM ((DuplexGameSpec S Msg Dg).query (.inl (.inr m)))
    | .inr (.inr y) => liftM ((DuplexGameSpec S Msg Dg).query (.inr y))

/-- A game in three parts, with the oracles each part may ask.

- The first honest part flips coins and hashes.
- The adversary also asks the permutation in both directions.
- The last honest part also makes duplexing calls. -/
def duplexGame {S β γ δ : Type} (pre : OracleComp (RomSpec Msg Dg) β)
    (adv : β → OracleComp (GameSpec S Msg Dg) γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg S) δ) :
    OracleComp (DuplexGameSpec S Msg Dg) δ := do
  let x ← simulateQ romToGame pre
  let a ← simulateQ advToGame (adv x)
  simulateQ duplexRomToGame (post x a)

/-- The calls of a computation with coins and the hash, among the oracles of the ideal world. -/
def romToDuplexRom {S : Type} :
    QueryImpl (RomSpec Msg Dg) (OracleComp (DuplexRomSpec Msg Dg S)) where
  toFun
    | .inl n => liftM ((DuplexRomSpec Msg Dg S).query (.inl n))
    | .inr m => liftM ((DuplexRomSpec Msg Dg S).query (.inr (.inl m)))

/-- A handler that answers each query by a query with every answer possible keeps the outcomes. -/
private theorem support_simulateQ_of_support_eq_univ {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (impl : QueryImpl spec (OracleComp spec'))
    (himpl : ∀ t, support (impl t) = Set.univ) {β : Type} (oa : OracleComp spec β) :
    support (simulateQ impl oa) = support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [himpl, ih]

/-- A first honest part, asked as calls of a game, keeps its outcomes. -/
theorem support_simulateQ_romToGame {A β : Type} (pre : OracleComp (RomSpec Msg Dg) β) :
    support (simulateQ (romToGame (S := A)) pre) = support pre :=
  support_simulateQ_of_support_eq_univ _ (fun t => by rcases t with n | m <;> simp [romToGame]) pre

/-- A first honest part, asked of the random oracles with duplexing calls, keeps its outcomes. -/
theorem support_simulateQ_romToDuplexRom {A β : Type} (pre : OracleComp (RomSpec Msg Dg) β) :
    support (simulateQ (romToDuplexRom (S := A)) pre) = support pre :=
  support_simulateQ_of_support_eq_univ _
    (fun t => by rcases t with n | m <;> simp [romToDuplexRom]) pre

/-- An adversary, asked as calls of a game, keeps its outcomes. -/
theorem support_simulateQ_advToGame {A γ : Type} (adv : OracleComp (GameSpec A Msg Dg) γ) :
    support (simulateQ (advToGame (Msg := Msg) (Dg := Dg) (S := A)) adv) = support adv :=
  support_simulateQ_of_support_eq_univ _ (fun t => by simp [advToGame]) adv

/-- The oracles of the adversary in the ideal world: the simulator `S` answers the permutation. -/
def duplexAdvImpl {A σ : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) :
    QueryImpl (GameSpec A Msg Dg) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A))) where
  toFun t := duplexIdealImpl S (.inl t)

/-- **The adversary in the random-oracle model**, with the simulator `S` from the state `s₀`.

It asks the simulator in place of the permutation, and the random oracle in place of the hash. -/
def duplexAdversary {A σ : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {γ : Type} (adv : OracleComp (GameSpec A Msg Dg) γ) : OracleComp (DuplexRomSpec Msg Dg A) γ :=
  (simulateQ (duplexAdvImpl S) adv).run' s₀

/-- The adversary in the random-oracle model commutes with a map of its outcome. -/
theorem duplexAdversary_map {A σ δ ε : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    (f : δ → ε) (X : OracleComp (GameSpec A Msg Dg) δ) :
    duplexAdversary S s₀ (f <$> X) = f <$> duplexAdversary S s₀ X := by
  simp only [duplexAdversary, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]

/-- The adversary in the random-oracle model is the ideal world of the adversary as a game. -/
theorem duplexAdversary_eq_run'_duplexIdealImpl {A σ γ : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    (adv : OracleComp (GameSpec A Msg Dg) γ) :
    duplexAdversary S s₀ adv =
      (simulateQ (duplexIdealImpl S)
        (adv.mapLens (PFunctor.Lens.inl (Q := (A →ₒ A).toPFunctor)))).run' s₀ := by
  rw [duplexAdversary, OracleComp.simulateQ_mapLens]
  congr 2
  refine QueryImpl.ext fun t => ?_
  exact (id_map _).symm

/-- The ideal oracles run a game in three parts as its parts in the random-oracle model.

The adversary asks the simulator, and the random oracles stay unsampled. -/
theorem run'_simulateQ_duplexIdealImpl_duplexGame {A σ : Type}
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {β γ δ : Type} (pre : OracleComp (RomSpec Msg Dg) β)
    (adv : β → OracleComp (GameSpec A Msg Dg) γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ) :
    (simulateQ (duplexIdealImpl S) (duplexGame pre adv post)).run' s₀ = (do
      let x ← simulateQ romToDuplexRom pre
      let a ← duplexAdversary S s₀ (adv x)
      post x a) := by
  -- The first part keeps the state of the simulator.
  have hpre : ∀ {β' : Type} (X : OracleComp (RomSpec Msg Dg) β') (s : σ),
      (simulateQ (duplexIdealImpl S) (simulateQ romToGame X)).run s =
        (·, s) <$> simulateQ romToDuplexRom X := by
    intro β' X s
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
      rcases t with n | m <;>
        simp [romToGame, romToDuplexRom, duplexIdealImpl, map_eq_bind_pure_comp] at ih ⊢ <;>
        exact bind_congr ih
  -- The adversary asks the simulator.
  have hadv : duplexIdealImpl S ∘ₛ (advToGame (Msg := Msg) (Dg := Dg) (S := A)) =
      duplexAdvImpl S := by
    refine QueryImpl.ext fun t => ?_
    rcases t with (n | q) | m <;> simp [advToGame, duplexIdealImpl, duplexAdvImpl]
  -- The last part asks the random oracles, whatever the state.
  have hpost : ∀ {δ' : Type} (X : OracleComp (DuplexRomSpec Msg Dg A) δ') (s : σ),
      (simulateQ (duplexIdealImpl S) (simulateQ duplexRomToGame X)).run' s = X := by
    intro δ' X s
    induction X using OracleComp.inductionOn generalizing s with
    | pure a => simp
    | query_bind t k ih =>
      -- The step of the induction, with the run of the rest written as a bind.
      have ih' := fun u s => (StateT.run'_eq _ _).symm.trans (ih u s)
      simp only [map_eq_bind_pure_comp] at ih'
      rcases t with n | m | y <;>
        simp [duplexRomToGame, duplexIdealImpl, StateT.run'_eq, map_eq_bind_pure_comp] <;>
        exact bind_congr fun u => ih' u s
  unfold duplexGame duplexAdversary
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, hpre, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rw [← QueryImpl.simulateQ_compose, hadv]
  refine bind_congr fun z => ?_
  rw [← StateT.run'_eq, hpost]

/-- The ideal world of a game in three parts runs the adversary in the random-oracle model. -/
theorem duplexIdealRun_duplexGame {A σ : Type} [DecidableEq Msg] [DecidableEq A]
    [SampleableType Dg] [SampleableType A]
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    {β γ δ : Type} (pre : OracleComp (RomSpec Msg Dg) β)
    (adv : β → OracleComp (GameSpec A Msg Dg) γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ) :
    duplexIdealRun S s₀ (duplexGame pre adv post) =
      duplexRomRun (do
        let x ← simulateQ romToDuplexRom pre
        let a ← duplexAdversary S s₀ (adv x)
        post x a) := by
  rw [duplexIdealRun, run'_simulateQ_duplexIdealImpl_duplexGame]

/-- A game in three parts keeps the duplex discipline when its last honest part does. -/
theorem duplexCalls_duplexGame {A : Type} {ok : List A → A → Prop} {β γ δ : Type}
    (pre : OracleComp (RomSpec Msg Dg) β) (adv : β → OracleComp (GameSpec A Msg Dg) γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ)
    (hpost : ∀ x a, DuplexCallsRom ok (post x a) []) :
    DuplexCalls ok (duplexGame pre adv post) [] := by
  -- The last part keeps the discipline from the history it starts with.
  have hlast : ∀ (X : OracleComp (DuplexRomSpec Msg Dg A) δ) hist,
      DuplexCallsRom ok X hist → DuplexCalls ok (simulateQ duplexRomToGame X) hist := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure a => exact fun _ _ => trivial
    | query_bind t k ih =>
      intro hist hX
      rcases t with n | m | y
      · exact fun u => ih u hist (hX u)
      · exact fun u => ih u hist (hX u)
      · exact ⟨hX.1, fun u => ih u (u :: hist) (hX.2 u)⟩
  -- The adversary makes no duplexing call.
  have hadv : ∀ {γ' : Type} (X : OracleComp (GameSpec A Msg Dg) γ')
      (f : γ' → OracleComp (DuplexGameSpec A Msg Dg) δ),
      (∀ a, DuplexCalls ok (f a) []) → DuplexCalls ok (simulateQ advToGame X >>= f) [] := by
    intro γ' X f hf
    induction X using OracleComp.inductionOn with
    | pure a => simpa using hf a
    | query_bind t k ih =>
      rw [simulateQ_query_bind, bind_assoc]
      rcases t with (n | q) | m <;> exact fun u => ih u
  -- Nor does the first part.
  have hpre : ∀ {β' : Type} (X : OracleComp (RomSpec Msg Dg) β')
      (f : β' → OracleComp (DuplexGameSpec A Msg Dg) δ),
      (∀ a, DuplexCalls ok (f a) []) → DuplexCalls ok (simulateQ romToGame X >>= f) [] := by
    intro β' X f hf
    induction X using OracleComp.inductionOn with
    | pure a => simpa using hf a
    | query_bind t k ih =>
      rw [simulateQ_query_bind, bind_assoc]
      rcases t with n | m
      · exact fun u => ih u
      · exact fun u => ih u
  exact hpre pre _ fun x => hadv (adv x) _ fun a => hlast _ [] (hpost x a)

/-! ## The transfer -/

variable [SampleableType Dg] [SampleableType E] [SampleableType C]
  [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [DecidableEq Msg] [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C]
  [FinEnum (SpongeState Dg E C)] (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- **A game in three parts has the same chances in both models, up to the bound.**

Its last honest part keeps the duplex discipline, and the game costs at most `N`.

No padding ends with a block that a duplexing call absorbs.

Then each event has chances in the two models at most the bound apart. -/
theorem prEvent_duplexGame_le {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {β γ δ : Type}
    (pre : OracleComp (RomSpec Msg Dg) β)
    (adv : β → OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (post : β → γ → OracleComp (DuplexRomSpec Msg Dg (SpongeState Dg E C)) δ)
    (hpost : ∀ x a, DuplexCallsRom (IsDuplexCall iv blocks) (post x a) []) {N : ℕ}
    (hN : WithinDuplexCost (fun m => (P.pad m).length) (duplexGame pre adv post) N)
    (p : δ → Prop) :
    Pr{let a ← duplexRealRun (spongeHash P iv) (duplexGame pre adv post)}[p a] ≤
        Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary (duplexSimulator P) (SimState.init iv) (adv x)
          post x a)}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N ∧
      Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary (duplexSimulator P) (SimState.init iv) (adv x)
          post x a)}[p a] ≤
        Pr{let a ← duplexRealRun (spongeHash P iv) (duplexGame pre adv post)}[p a] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N := by
  rw [← duplexIdealRun_duplexGame]
  have hD := duplexCalls_duplexGame pre adv post hpost
  exact ⟨prEvent_duplexRealRun_le P iv hblocks hN hD p,
    prEvent_duplexIdealRun_le P iv hblocks hN hD p⟩

end EthLib.Cryptography.Sponge
