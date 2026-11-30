module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Basic
public import EthLib.Cryptography.Proofs.DerivationTable

/-!
# Proofs: the simulator against a fixed table of challenges

With every challenge fixed in advance by a table, the simulator and the hash run over coins only.

Each step of that world is described here: a coin, a hash, and a duplexing call.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge.SeededDuplex

open OracleComp OracleSpec

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-- **The table world**: the simulator, with the hash a random oracle and the challenges `g`. -/
noncomputable def tableImpl (g : Root × Fin n → Z) :
    QueryImpl (DuplexRomSpec Msg Dg St)
      (StateT (SeedState Dg St Root n × (Msg →ₒ Dg).QueryCache) ProbComp) :=
  (((Msg →ₒ Dg).romImpl ∘ₛ fixDerivations g).mapStateTBase D.seedSim).flattenStateT

/-- Running the simulator, then the hash and the table `g`, is a run of the table world. -/
theorem run_simulateQ_tableImpl (g : Root × Fin n → Z) {α : Type}
    (X : OracleComp (DuplexRomSpec Msg Dg St) α) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) :
    (simulateQ (Msg →ₒ Dg).romImpl
        (simulateQ (fixDerivations g) ((simulateQ D.seedSim X).run s))).run c =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (D.tableImpl g) X).run (s, c) := by
  rw [← QueryImpl.simulateQ_compose]
  exact simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ X s c

/-! ## One step of the table world -/

/-- The challenge that a fresh state is programmed with, if any. -/
noncomputable def progLbl (s : SeedState Dg St Root n) (x : St) : Option (Root × Fin n) :=
  match D.efflab s x with
  | some L => if L ∈ s.used then none else some L
  | none => none

/-- A computation on coins in the challenge world, against the table, keeps the hash cache. -/
theorem run_tableOuter_liftM (g : Root × Fin n → Z) {α : Type} (oa : ProbComp α)
    (c : (Msg →ₒ Dg).QueryCache) :
    (simulateQ ((Msg →ₒ Dg).romImpl ∘ₛ fixDerivations g)
      (liftM oa : OracleComp (ChallengeSpec Msg Dg Root Z n) α)).run c = (·, c) <$> oa := by
  rw [QueryImpl.simulateQ_compose, simulateQ_fixDerivations_liftM, simulateQ_romImpl_liftM_run]

/-- A hash in the challenge world, against the table: a query of the random oracle. -/
theorem run_tableOuter_hashQuery (g : Root × Fin n → Z) (m : Msg) (c : (Msg →ₒ Dg).QueryCache) :
    (simulateQ ((Msg →ₒ Dg).romImpl ∘ₛ fixDerivations g)
      (hashQuery (Root := Root) (Z := Z) (n := n) m)).run c =
      ((Msg →ₒ Dg).randomOracle m).run c := by
  simp [hashQuery, fixDerivations]

/-- A challenge in the challenge world, against the table: the table's entry. -/
theorem run_tableOuter_challengeQuery (g : Root × Fin n → Z) (r : Root) (j : Fin n)
    (c : (Msg →ₒ Dg).QueryCache) :
    (simulateQ ((Msg →ₒ Dg).romImpl ∘ₛ fixDerivations g)
      (challengeQuery (Msg := Msg) (Dg := Dg) r j)).run c = pure (g (r, j), c) := by
  simp [challengeQuery, fixDerivations]

/-- A coin of the table world is a uniform draw that keeps the state. -/
theorem tableImpl_coin_run (g : Root × Fin n → Z) (k : ℕ) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) :
    (D.tableImpl g (.inl k)).run (s, c) =
      (fun u => (u, (s, c))) <$> (unifSpec.query k : ProbComp (Fin (k + 1))) := by
  rw [tableImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [seedSim, StateT.run_monadLift, monadLift_self, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, run_tableOuter_liftM]
  simp [Functor.map_map]

/-- A hash of the table world is a query of the random oracle, which notes the hash of the label. -/
theorem tableImpl_hash_run (g : Root × Fin n → Z) (m : Msg) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) :
    (D.tableImpl g (.inr (.inl m))).run (s, c) =
      (fun dc => (dc.1, ((if m = D.label then { s with iv := some dc.1 } else s), dc.2))) <$>
        ((Msg →ₒ Dg).randomOracle m).run c := by
  rw [tableImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [seedSim, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, run_tableOuter_hashQuery, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- The answer at a fresh state, against the table: programmed with the table, or uniform. -/
noncomputable def tableAnswer (g : Root × Fin n → Z) (s : SeedState Dg St Root n) (x : St) :
    ProbComp St :=
  match D.progLbl s x with
  | some (r, j) => (fun w => D.build (g (r, j), w)) <$> ($ᵗ W : ProbComp W)
  | none => ($ᵗ St : ProbComp St)

/-- A duplexing call at a fresh state of the table world records the answer against the table. -/
theorem tableImpl_call_fresh_run (g : Root × Fin n → Z) (x : St) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) (hx : s.answer x = none) :
    (D.tableImpl g (.inr (.inr x))).run (s, c) =
      (fun y => (y, (s.record D x y (D.progLbl s x), c))) <$> D.tableAnswer g s x := by
  rw [tableImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp only [seedSim, StateT.run_mk, hx, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure]
  unfold freshAnswer tableAnswer progLbl
  rcases he : D.efflab s x with _ | ⟨r, j⟩
  · simp only [simulateQ_map, StateT.run_map, run_tableOuter_liftM]
    simp [Functor.map_map]
  · by_cases hu : (r, j) ∈ s.used
    · simp only [hu, ite_true, simulateQ_map, StateT.run_map, run_tableOuter_liftM]
      simp [Functor.map_map]
    · simp only [hu, ite_false, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        run_tableOuter_challengeQuery, run_tableOuter_liftM, pure_bind]
      simp [map_eq_bind_pure_comp]

/-- A duplexing call at a recorded state of the table world answers as before. -/
theorem tableImpl_call_run_of_answer (g : Root × Fin n → Z) (x : St) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) {y : St} (hx : s.answer x = some y) :
    (D.tableImpl g (.inr (.inr x))).run (s, c) = pure (y, (s, c)) := by
  rw [tableImpl, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  simp [seedSim, hx]

/-- A coin of the table world keeps the state. -/
theorem tableImpl_coin (g : Root × Fin n → Z) (k : ℕ) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) {z} (hz : z ∈ support ((D.tableImpl g (.inl k)).run (s, c))) :
    z.2 = (s, c) := by
  rw [tableImpl_coin_run, support_map] at hz
  obtain ⟨u, -, rfl⟩ := hz
  rfl

/-- A hash of the table world is an outcome of the random oracle, which notes the label's hash. -/
theorem tableImpl_hash (g : Root × Fin n → Z) (m : Msg) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) {z}
    (hz : z ∈ support ((D.tableImpl g (.inr (.inl m))).run (s, c))) :
    (z.1, z.2.2) ∈ support (((Msg →ₒ Dg).randomOracle m).run c) ∧
      z.2.1 = if m = D.label then { s with iv := some z.1 } else s := by
  rw [tableImpl_hash_run, support_map] at hz
  obtain ⟨dc, hdc, rfl⟩ := hz
  exact ⟨hdc, rfl⟩

/-- **A duplexing call of the table world.**

A recorded state is answered as before.

A fresh state is recorded, and its answer carries the table's challenge if it is programmed. -/
theorem tableImpl_call (g : Root × Fin n → Z) (x : St) (s : SeedState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) {z}
    (hz : z ∈ support ((D.tableImpl g (.inr (.inr x))).run (s, c))) :
    (s.answer x = some z.1 ∧ z.2 = (s, c)) ∨
      (s.answer x = none ∧ z.2 = (s.record D x z.1 (D.progLbl s x), c) ∧
        ∀ r j, D.progLbl s x = some (r, j) → ∃ w, z.1 = D.build (g (r, j), w)) := by
  rcases hx : s.answer x with _ | y
  · rw [D.tableImpl_call_fresh_run g x s c hx, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine Or.inr ⟨rfl, rfl, fun r j hl => ?_⟩
    simp only [tableAnswer, hl, support_map, Set.mem_image] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact ⟨w, rfl⟩
  · rw [D.tableImpl_call_run_of_answer g x s c hx, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩

/-- Once raised, the flag stays up after a step of the table world. -/
theorem tableImpl_bad_mono (g : Root × Fin n → Z) (t : (DuplexRomSpec Msg Dg St).Domain)
    (s : SeedState Dg St Root n) (c : (Msg →ₒ Dg).QueryCache) (hs : s.bad = true) {z}
    (hz : z ∈ support ((D.tableImpl g t).run (s, c))) : z.2.1.bad = true := by
  rcases t with k | m | x
  · rw [D.tableImpl_coin g k s c hz]
    exact hs
  · rw [(D.tableImpl_hash g m s c hz).2]
    split_ifs <;> exact hs
  · rcases D.tableImpl_call g x s c hz with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
      exact hs
    · rw [h]
      simp [SeedState.record, hs]

end EthLib.Cryptography.Sponge.SeededDuplex
