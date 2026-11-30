module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Paths
public import EthLib.Cryptography.Proofs.Derandomization

/-!
# Proofs: a verifier that keeps the duplex discipline, after an adversary of the permutation

An adversary asks the permutation, then a verifier reads its output and its transcript.

The verifier asks the hash and makes duplexing calls under the discipline.

Over a random permutation, the run is close to one over two random oracles.

There, an adversary without coins, under the same query bound, does at least as well.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability

variable {Dg E C Msg γ β : Type}

section Calls

variable [SampleableType E] [SampleableType C] (P : Padding Msg (Dg × E))

variable [SampleableType Dg] [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- The simulator with duplexing calls asks the random oracles at most once per call. -/
theorem isQueryBoundP_duplexSimulator (t : (PermSpec (SpongeState Dg E C)).Domain)
    (σ : SimState Dg E C) :
    IsQueryBoundP ((duplexSimulator (C := C) P t).run σ) (·.isRight = true) 1 :=
  isQueryBoundP_simulatorWith
    (fun β _ => isQueryBoundP_rootedAnswerWith P (fun _ => (isQueryBoundP_query_iff _ _ _).2
      fun _ => Nat.one_pos) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) β)
    (fun _ => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) t σ

/-- **The adversary with the simulator asks the random oracles at most once per call.**

It asks none for a coin. -/
theorem isQueryBoundP_duplexAdversary {adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ}
    {Q : ℕ} (hQ : WithinCost (fun _ => 1) adv Q) (s : SimState Dg E C) :
    IsQueryBoundP (duplexAdversary (duplexSimulator P) s adv) (·.isRight = true) Q := by
  -- A call costs one, except a coin.
  have hadv : IsQueryBoundP adv (queryCost (fun _ => 1) · = 1) Q :=
    (isQueryBound_congr (fun t n => by rcases t with (_ | _) | _ <;> simp [queryCost] <;> omega)
      fun t n => by rcases t with (_ | _) | _ <;> simp [queryCost]).1 hQ
  rw [duplexAdversary, StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hadv (fun t s => ?_) s
  rcases t with (n | q) | m
  · simp only [duplexAdvImpl, duplexIdealImpl, queryCost, OracleComp.liftM_run_StateT]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h)
      fun _ _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_duplexSimulator P q s
  · simp only [duplexAdvImpl, duplexIdealImpl, queryCost, OracleComp.liftM_run_StateT]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      fun _ _ => isQueryBoundP_pure _ _ 0

end Calls

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- **The game of a verifier**: the adversary with its transcript, then the verifier on both. -/
def duplexVerifierGame (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    (V : γ × List (PermEntry (SpongeState Dg E C)) →
      OracleComp (DuplexOracleSpec Msg Dg (SpongeState Dg E C)) β) :
    OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) β :=
  duplexGame (pure ()) (fun _ => duplexLoggedAdversary adv) fun _ z =>
    liftComp (V z) (DuplexRomSpec Msg Dg (SpongeState Dg E C))

/-- The experiment of an adversary over both random oracles, then a verifier on its output.

The verifier sees the answers that the adversary saw. -/
noncomputable def duplexRomExperiment {A α : Type} [DecidableEq A] [SampleableType A]
    (adv : OracleComp (DuplexOracleSpec Msg Dg A) α)
    (V : α → OracleComp (DuplexOracleSpec Msg Dg A) β) : ProbComp β := do
  let z ← (simulateQ (DuplexOracleSpec Msg Dg A).randomOracle adv).run ∅
  (simulateQ (DuplexOracleSpec Msg Dg A).randomOracle (V z.1)).run' z.2

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C] [FinEnum (SpongeState Dg E C)]

/-- **A verifier that keeps the duplex discipline keeps its random-oracle bound.**

Take an event of the verifier's game over a random permutation.

It is at most as likely against some adversary of both random oracles, plus a difference.

The difference is the indifferentiability bound in the total cost of the game.

The new adversary flips no coins and asks at most `Q` queries.

`Q` bounds the permutation and hash queries of the first adversary.

Its runs are runs of the simulated adversary, so its transcript is a real one.

It is chosen by maximizing, so it need not be efficient.

The bound `N` holds for the verifier on every transcript, not only on the real one. -/
theorem exists_prEvent_duplexVerifierGame_le {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks)
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ) {Q : ℕ}
    (hQ : WithinCost (fun _ => 1) adv Q)
    (V : γ × List (PermEntry (SpongeState Dg E C)) →
      OracleComp (DuplexOracleSpec Msg Dg (SpongeState Dg E C)) β)
    (hV : ∀ z, DuplexCallsRom (IsDuplexCall iv blocks)
      (liftComp (V z) (DuplexRomSpec Msg Dg (SpongeState Dg E C))) [])
    {N : ℕ} (hN : ∀ l, WithinDuplexCost (fun m => (P.pad m).length)
      (duplexGame (pure ()) (fun _ => adv) fun _ a =>
        liftComp (V (a, l)) (DuplexRomSpec Msg Dg (SpongeState Dg E C))) N)
    (p : β → Prop) :
    ∃ adv' : OracleComp (DuplexOracleSpec Msg Dg (SpongeState Dg E C))
        (γ × List (PermEntry (SpongeState Dg E C))),
      adv'.IsTotalQueryBound Q ∧
      Pr{let z ← duplexRealRun (spongeHash P iv) (duplexVerifierGame adv V)}[p z] ≤
        Pr{let z ← duplexRomExperiment adv' V}[p z] +
          duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N ∧
      ∀ z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle
          adv').run ∅),
        z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
          (duplexAdversary (duplexSimulator P) (SimState.init iv)
            (duplexLoggedAdversary adv))).run ∅) := by
  set X := duplexAdversary (duplexSimulator P) (SimState.init iv) (duplexLoggedAdversary adv)
  obtain ⟨adv', hadv', hle, hsupp⟩ := exists_isTotalQueryBound_romImpl_le
    (fun z => (simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle
      (V z.1)).run' z.2) p
    (isQueryBoundP_duplexAdversary P (isQueryBound_duplexLoggedAdversary adv hQ)
      (SimState.init iv)) ∅
  refine ⟨adv', hadv', ((prEvent_duplexGame_le P iv hblocks (pure ())
    (fun _ => duplexLoggedAdversary adv) _ (fun _ z => hV z)
    (withinDuplexCost_duplexGame_logged _ _ _ _ hN) p).1).trans (add_le_add ?_ le_rfl), hsupp⟩
  refine le_of_eq_of_le ?_ hle
  have hV' : ∀ z, simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
      (liftComp (V z) (DuplexRomSpec Msg Dg (SpongeState Dg E C))) =
        simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle (V z) := fun z =>
    QueryImpl.simulateQ_add_liftComp_right _ _ _
  simp only [duplexRomRun, simulateQ_pure, pure_bind, StateT.run'_eq, simulateQ_bind,
    StateT.run_bind, map_bind, hV']

omit [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C] [FinEnum (SpongeState Dg E C)] in
/-- **Each hash of the returned transcript is the random oracle's answer.**

It holds on every run of the new adversary. -/
theorem cache_eq_of_mem_transcriptPaths_of_mem_support
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ)
    {adv' : OracleComp (DuplexOracleSpec Msg Dg (SpongeState Dg E C))
      (γ × List (PermEntry (SpongeState Dg E C)))}
    (h : ∀ z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle
        adv').run ∅),
      z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).romImpl
        (duplexAdversary (duplexSimulator P) (SimState.init iv)
          (duplexLoggedAdversary adv))).run ∅))
    {z} (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg (SpongeState Dg E C)).randomOracle
      adv').run ∅))
    {m : Msg} {d : Dg} (hmd : (m, d) ∈ transcriptPaths P iv z.1.2) : z.2 (.inl m) = some d := by
  have hz' := h z hz
  rw [duplexAdversary_logged, simulateQ_map, StateT.run_map, support_map] at hz'
  obtain ⟨u, hu, rfl⟩ := hz'
  exact cache_eq_of_mem_transcriptPaths P iv adv ∅ hu hmd

end EthLib.Cryptography.Sponge
