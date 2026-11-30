module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Seeded.Collision
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Transfer
public import EthLib.Cryptography.Proofs.RandomOracleWithCoins
public import VCVio.OracleComp.QueryTracking.Iter

/-!
# Proofs: the challenges of a seeded duplex are a random oracle of the roots

A computation in the ideal world makes duplexing calls, picks a root, and reads its challenges.

Up to a capacity collision, it succeeds at most as often as against the simulator.

There, the challenges come from a random oracle of the roots.

A collision has chance at most `N · 2N · ε`, for `N` duplexing calls, the challenges' included.

Here `ε` bounds the chance that a uniform rest has a given capacity.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace EthLib.Cryptography.Sponge.SeededDuplex

open OracleComp OracleSpec ENNReal Indifferentiability

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  (D : SeededDuplex Msg Dg St Root Z W Cp n)

/-! ## The computation after the challenges -/

/-- Against the table `g`, the challenges of a root are its row of the table. -/
theorem simulateQ_fixDerivations_mapM (g : Root × Fin n → Z) (r : Root) (l : List (Fin n)) :
    simulateQ (fixDerivations (pub := Msg →ₒ Dg) g) (l.mapM (challengeQuery r)) =
      pure (l.map fun j => g (r, j)) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.mapM_cons, simulateQ_bind, ih, simulateQ_pure, List.map_cons]
    simp [challengeQuery, fixDerivations]

/-- Against the table `g`, the simulated world reads the row of the root, then runs the rest. -/
theorem simulateQ_fixDerivations_oracleChallenges (g : Root × Fin n → Z) (r : Root)
    (P : List Z → OracleComp (RomSpec Msg Dg) Bool) :
    simulateQ (fixDerivations g) (oracleChallenges r >>= fun zs =>
      simulateQ ((Msg →ₒ Dg).withDerivationsLift (Root × Fin n) Z) (P zs)) =
      P (List.ofFn fun j => g (r, j)) := by
  rw [simulateQ_bind, oracleChallenges, simulateQ_fixDerivations_mapM, pure_bind,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _) (fun t => by
      rcases t with k | m <;> simp [fixDerivations, OracleSpec.withDerivationsLift]),
    simulateQ_id', List.ofFn_eq_map]

/-- Coins and hashes in the table world see only the hash cache. -/
theorem map_run_tableImpl_romToDuplexRom (g : Root × Fin n → Z) {γ : Type}
    (P : OracleComp (RomSpec Msg Dg) γ) (s : SimState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) :
    Prod.map id Prod.snd <$> (simulateQ (D.tableImpl g) (simulateQ romToDuplexRom P)).run (s, c) =ᵈ
      (simulateQ (Msg →ₒ Dg).romImpl P).run c := by
  rw [← QueryImpl.simulateQ_compose]
  refine map_run_simulateQ_evalDistEq_of_inv _ _ (fun _ => True) Prod.snd
    (fun _ _ _ _ _ => trivial) (fun t sc _ => ?_) P (s, c) trivial
  obtain ⟨s, c⟩ := sc
  rcases t with k | m
  · simp only [QueryImpl.apply_compose, romToDuplexRom, simulateQ_spec_query]
    rw [tableImpl_coin_run]
    simp [Functor.map_map, unifFwdImpl]
  · simp only [QueryImpl.apply_compose, romToDuplexRom, simulateQ_spec_query]
    rw [tableImpl_hash_run, Functor.map_map, romImpl_apply_inr]
    exact EvalDistEq.of_eq (id_map _)

/-! ## The bound against a fixed table -/

/-- The duplexing calls of the challenges of a root: one per challenge. -/
theorem isQueryBoundP_challenges (r : Root) :
    IsQueryBoundP (D.challenges r) (isDuplexCallQuery (Dg := Dg) · = true) n := by
  have hq : ∀ x : St, IsQueryBoundP (duplexCallQuery (Msg := Msg) (Dg := Dg) x)
      (isDuplexCallQuery (Dg := Dg) · = true) 1 := fun x =>
    (isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos
  have hl : (branchIdx n).length + 1 = n := by
    have := D.n_pos
    simp [branchIdx]
    omega
  rw [challenges]
  refine (isQueryBoundP_bind (n := 0) (m := n) ((isQueryBoundP_query_iff _ _ _).mpr fun h => by
    simp [isDuplexCallQuery] at h) fun iv _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 1) (m := (branchIdx n).length) (hq _) fun y _ => ?_).mono
    (by omega)
  refine (isQueryBoundP_bind (n := (branchIdx n).length) (m := 0) ?_ fun _ _ => by simp).mono
    (by omega)
  simpa using isQueryBoundP_listMapM_const (fun j => (isQueryBoundP_map_iff _ _ _).mpr (hq _))
    (branchIdx n)

/-- Running the simulator against the hash and the table `g` is a run of the table world. -/
theorem run_simulateQ_fixDerivations_run' (g : Root × Fin n → Z) {α : Type}
    (X : OracleComp (DuplexRomSpec Msg Dg St) α) (s : SimState Dg St Root n)
    (c : (Msg →ₒ Dg).QueryCache) :
    (simulateQ (Msg →ₒ Dg).romImpl (simulateQ (fixDerivations g)
        ((simulateQ D.simulator X).run' s))).run c =
      (fun z => (z.1, z.2.2)) <$> (simulateQ (D.tableImpl g) X).run (s, c) := by
  rw [StateT.run'_eq, simulateQ_map, simulateQ_map, StateT.run_map, run_simulateQ_tableImpl,
    Functor.map_map]

variable [Fintype Root]

/-- **Against a fixed table**, the derived challenges are the table's row, up to the flag.

Here the first part ends with the flag up, or in a good state. -/
theorem prEvent_tableImpl_le (g : Root × Fin n → Z) {β : Type}
    (P : OracleComp (DuplexRomSpec Msg Dg St) β)
    (hP : ∀ w ∈ support ((simulateQ (D.tableImpl g) P).run (SimState.init, ∅)),
      w.2.1.bad = true ∨ ∃ iv, Good D g iv w.2)
    (root : β → Root) (post : β → List Z → OracleComp (RomSpec Msg Dg) Bool) :
    Pr{let z ← (simulateQ (Msg →ₒ Dg).romImpl (simulateQ (fixDerivations g)
        ((simulateQ D.simulator (P >>= fun x => D.challenges (root x) >>= fun zs =>
          simulateQ romToDuplexRom (post x zs))).run' SimState.init))).run ∅}[z.1 = true] ≤
      Pr{let z ← (simulateQ (Msg →ₒ Dg).romImpl (simulateQ (fixDerivations g)
        ((simulateQ D.simulator P).run' SimState.init >>= fun x =>
          oracleChallenges (root x) >>= fun zs =>
            simulateQ ((Msg →ₒ Dg).withDerivationsLift (Root × Fin n) Z) (post x zs)))).run ∅}[
            z.1 = true] +
        Pr{let z ← (simulateQ (D.tableImpl g)
          (P >>= fun x => D.challenges (root x))).run (SimState.init, ∅)}[z.2.1.bad = true] := by
  -- Both worlds run the first part in the table world.
  rw [run_simulateQ_fixDerivations_run', prEvent_map, simulateQ_bind (mx := P),
    StateT.run_bind, simulateQ_bind (mx := (simulateQ D.simulator P).run' SimState.init),
    simulateQ_bind (mx := simulateQ (fixDerivations g)
      ((simulateQ D.simulator P).run' SimState.init)),
    StateT.run_bind, run_simulateQ_fixDerivations_run', bind_map_left,
    simulateQ_bind (mx := P), StateT.run_bind]
  dsimp only
  apply prEvent_bind_le_add_of_forall_le_of_support
  intro p hp
  rw [add_comm, simulateQ_bind, StateT.run_bind]
  -- Without the flag, the challenges are the row of the table.
  apply prEvent_bind_le_prEvent_add_of_support
  intro q hq hqb
  simp only [Bool.not_eq_true] at hqb
  rcases hP p hp with hb | ⟨iv, hG⟩
  · simp [bad_of_mem_support_run g _ _ hb hq] at hqb
  obtain ⟨hz, hc⟩ := challenges_eq_ofFn_of_good hG hq hqb
  rw [simulateQ_fixDerivations_oracleChallenges, ← hz, ← hc]
  have h := (D.map_run_tableImpl_romToDuplexRom g (post p.1 q.1) q.2.1 q.2.2).prEvent_eq
    fun z => z.1 = true
  rw [prEvent_map] at h
  exact le_of_eq h

/-- **The challenges of a seeded duplex are a random oracle of the roots, up to collisions.**

A computation makes at most `NB` duplexing calls, picks a root, and reads its challenges.

It ends with coins and hashes only.

It succeeds at most `N · 2N · ε` more often than against the simulator, with `N = NB + n`.

There, the label is hashed first, and the challenges of the root come from the random oracle.

Only one root's challenges are read; the other duplexing calls stay in the computation.

Here `ε` bounds the chance that a uniform rest has a given capacity. -/
theorem prEvent_challenges_le {ε : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ ε)
    {β : Type} (B : OracleComp (DuplexRomSpec Msg Dg St) β) {NB : ℕ}
    (hB : IsQueryBoundP B (isDuplexCallQuery (Dg := Dg) · = true) NB) (root : β → Root)
    (post : β → List Z → OracleComp (RomSpec Msg Dg) Bool) :
    Pr{let b ← duplexRomRun (do
        let x ← B
        let zs ← D.challenges (root x)
        simulateQ romToDuplexRom (post x zs))}[b = true] ≤
      Pr{let b ← (simulateQ (SecretEncoding.idealImpl (Msg →ₒ Dg) (Root × Fin n) Z) (do
          let x ← (simulateQ D.simulator (duplexHashQuery D.label >>= fun _ => B)).run'
            SimState.init
          let zs ← oracleChallenges (root x)
          simulateQ ((Msg →ₒ Dg).withDerivationsLift (Root × Fin n) Z) (post x zs))).run'
            (∅, ∅)}[b = true] +
        (NB + n : ℕ) * (2 * (NB + n : ℕ) * ε) := by
  -- Hashing the label first changes nothing.
  have h0 : duplexRomRun (B >>= fun x => D.challenges (root x) >>= fun zs =>
        simulateQ romToDuplexRom (post x zs)) =ᵈ
      duplexRomRun ((duplexHashQuery D.label >>= fun _ => B) >>= fun x =>
        D.challenges (root x) >>= fun zs => simulateQ romToDuplexRom (post x zs)) := by
    set Y := B >>= fun x => D.challenges (root x) >>= fun zs =>
      simulateQ romToDuplexRom (post x zs)
    have h := (run_query_bind_comm (hs := DuplexOracleSpec Msg Dg St) (.inr (.inl D.label)) Y
      (fun _ r => pure r) ∅).map Prod.fst
    have e1 : duplexRomRun ((duplexHashQuery D.label >>= fun _ => B) >>= fun x =>
        D.challenges (root x) >>= fun zs => simulateQ romToDuplexRom (post x zs)) =
        Prod.fst <$> (simulateQ (DuplexOracleSpec Msg Dg St).romImpl
          (liftM ((DuplexRomSpec Msg Dg St).query (.inr (.inl D.label))) >>= fun _ =>
            Y >>= fun r => pure r)).run ∅ := by
      simp only [bind_pure, duplexRomRun, StateT.run'_eq, Y, bind_assoc]
      rfl
    have e2 : Prod.fst <$> (simulateQ (DuplexOracleSpec Msg Dg St).romImpl (Y >>= fun r =>
        liftM ((DuplexRomSpec Msg Dg St).query (.inr (.inl D.label))) >>= fun _ =>
          pure r)).run ∅ =ᵈ duplexRomRun Y := by
      rw [simulateQ_bind, StateT.run_bind, map_bind, duplexRomRun, StateT.run'_eq,
        map_eq_bind_pure_comp]
      refine EvalDistEq.bind_right _ fun w => ?_
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
        map_pure, Function.comp_apply]
      exact EvalDistEq.bind_const _ _
    rw [e1]
    exact (h.trans e2).symm
  rw [h0.prEvent_eq, ← (D.run'_simulator_evalDistEq _).prEvent_eq]
  -- Draw the whole table of challenges first, in both worlds.
  simp only [StateT.run'_eq, prEvent_map]
  rw [prEvent_idealImpl_eq_bind_fixDerivations (P := fun b => b = true),
    prEvent_idealImpl_eq_bind_fixDerivations (P := fun b => b = true)]
  rw [prEvent_bind_assoc, prEvent_bind_assoc]
  apply OracleComp.prEvent_bind_congr_le_add
  intro g _
  have key := D.prEvent_tableImpl_le g _ (fun _ hw => bad_or_good_of_mem_support g B hw) root post
  simp only [StateT.run'_eq] at key
  refine key.trans (add_le_add le_rfl ?_)
  -- The calls: none for the label, those of the computation, and one per challenge.
  refine D.prEvent_bad_le hcap g _ ((isQueryBoundP_bind (n := 0 + NB) (m := n)
    (isQueryBoundP_bind (n := 0) (m := NB) ((isQueryBoundP_query_iff _ _ _).mpr fun h => by
      simp [isDuplexCallQuery] at h) fun _ _ => hB)
    fun x _ => D.isQueryBoundP_challenges (root x)).mono ?_)
  omega

/-! ## The queries of the simulator -/

omit [Fintype Root] in
/-- A fresh answer asks the challenge oracle at most once; its other queries draw coins. -/
theorem isQueryBoundP_freshAnswer {q : (ChallengeSpec Msg Dg Root Z n).Domain → Prop}
    [DecidablePred q] (hq : ∀ k, ¬q (.inl (.inl k))) {k : ℕ} (hk : ∀ rj, q (.inr rj) → 0 < k)
    (s : SimState Dg St Root n) (x : St) : IsQueryBoundP (D.freshAnswer s x) q k := by
  have hl : ∀ {γ : Type} (oa : ProbComp γ),
      IsQueryBoundP (liftM oa : OracleComp (ChallengeSpec Msg Dg Root Z n) γ) q k :=
    fun oa => (isQueryBoundP_liftM_withDerivations hq oa).mono (Nat.zero_le _)
  unfold freshAnswer
  split
  · split_ifs
    · exact (isQueryBoundP_map_iff _ _ _).mpr (hl _)
    · refine (isQueryBoundP_bind (n := k) (m := 0) ?_ fun _ _ => isQueryBoundP_bind_zero _ _
        (isQueryBoundP_liftM_withDerivations hq _) fun _ => by simp).mono (by omega)
      exact (isQueryBoundP_query_iff _ _ _).mpr (hk _)
  · exact (isQueryBoundP_map_iff _ _ _).mpr (hl _)

omit [Fintype Root] in
/-- **One step of the simulator** asks the hash only for a hash, the challenges only for a call. -/
theorem isQueryBoundP_simulator_step {q : (ChallengeSpec Msg Dg Root Z n).Domain → Prop}
    [DecidablePred q] (hq : ∀ k, ¬q (.inl (.inl k))) (t : (DuplexRomSpec Msg Dg St).Domain)
    {k : ℕ} (hh : ∀ m, t = .inr (.inl m) → q (.inl (.inr m)) → 0 < k)
    (hc : ∀ x rj, t = .inr (.inr x) → q (.inr rj) → 0 < k) (s : SimState Dg St Root n) :
    IsQueryBoundP ((D.simulator t).run s) q k := by
  rcases t with j | m | x
  · simp only [simulator, StateT.run_monadLift, monadLift_self]
    exact (isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_withDerivations hq _)
      fun _ => by simp).mono (Nat.zero_le _)
  · simp only [simulator, StateT.run_mk]
    refine (isQueryBoundP_bind (n := k) (m := 0) ?_ fun _ _ => by simp).mono (by omega)
    exact (isQueryBoundP_query_iff _ _ _).mpr (hh m rfl)
  · simp only [simulator, StateT.run_mk]
    split
    · simp
    · exact (isQueryBoundP_bind (n := k) (m := 0)
        (D.isQueryBoundP_freshAnswer hq (hc x · rfl) s x) fun _ _ => by simp).mono (by omega)

omit [Fintype Root] in
/-- The simulator asks the challenge oracle at most once per duplexing call. -/
theorem isQueryBoundP_simulator_challenge {β : Type} {B : OracleComp (DuplexRomSpec Msg Dg St) β}
    {N : ℕ} (hB : IsQueryBoundP B (isDuplexCallQuery (Dg := Dg) · = true) N)
    (s : SimState Dg St Root n) :
    IsQueryBoundP ((simulateQ D.simulator B).run s) (·.isRight = true) N :=
  IsQueryBoundP.simulateQ_run_StateT_of_step hB (fun t s => D.isQueryBoundP_simulator_step
    (by simp) t (by rintro m rfl h; simp at h) (by rintro x rj rfl -; simp [isDuplexCallQuery]) s) s

omit [Fintype Root] in
/-- The simulator asks the hash at most as often as it is asked the hash. -/
theorem isQueryBoundP_simulator_hash {β : Type} {B : OracleComp (DuplexRomSpec Msg Dg St) β}
    {N : ℕ} (hB : IsQueryBoundP B (isDuplexHashQuery (Dg := Dg) · = true) N)
    (s : SimState Dg St Root n) :
    IsQueryBoundP ((simulateQ D.simulator B).run s) (isDerivHashQuery (Dg := Dg) (Z := Z) · = true)
      N :=
  IsQueryBoundP.simulateQ_run_StateT_of_step hB (fun t s => D.isQueryBoundP_simulator_step
    (by simp [isDerivHashQuery]) t (by rintro m rfl -; simp [isDuplexHashQuery])
    (by rintro x rj rfl h; simp [isDerivHashQuery] at h) s) s

end EthLib.Cryptography.Sponge.SeededDuplex
