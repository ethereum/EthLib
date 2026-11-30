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

/-! ## Any simulator: the verifier game and the adversary without coins -/

section Sim

variable {A σ : Type}

/-- **The adversary with a simulator asks the random oracles at most `Q` times.**

The simulator asks them at most once per call, and the adversary makes at most `Q` calls.

A coin of the adversary leads to no query of them. -/
theorem isQueryBoundP_duplexAdversary
    {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))}
    (hS : ∀ t s, IsQueryBoundP ((S t).run s) (·.isRight = true) 1)
    {adv : OracleComp (GameSpec A Msg Dg) γ} {Q : ℕ} (hQ : WithinCost (fun _ => 1) adv Q)
    (s : σ) : IsQueryBoundP (duplexAdversary S s adv) (·.isRight = true) Q := by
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
  · exact hS q s
  · simp only [duplexAdvImpl, duplexIdealImpl, queryCost, OracleComp.liftM_run_StateT]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      fun _ _ => isQueryBoundP_pure _ _ 0

/-- **The game of a verifier**: the adversary with its transcript, then the verifier on both. -/
def duplexVerifierGame (adv : OracleComp (GameSpec A Msg Dg) γ)
    (V : γ × List (PermEntry A) → OracleComp (DuplexOracleSpec Msg Dg A) β) :
    OracleComp (DuplexGameSpec A Msg Dg) β :=
  duplexGame (pure ()) (fun _ => duplexLoggedAdversary adv) fun _ z =>
    liftComp (V z) (DuplexRomSpec Msg Dg A)

variable [DecidableEq Msg] [DecidableEq A] [SampleableType Dg] [SampleableType A]

/-- The experiment of an adversary over both random oracles, then a verifier on its output.

The verifier sees the answers that the adversary saw. -/
noncomputable def duplexRomExperiment {α : Type}
    (adv : OracleComp (DuplexOracleSpec Msg Dg A) α)
    (V : α → OracleComp (DuplexOracleSpec Msg Dg A) β) : ProbComp β := do
  let z ← (simulateQ (DuplexOracleSpec Msg Dg A).randomOracle adv).run ∅
  (simulateQ (DuplexOracleSpec Msg Dg A).randomOracle (V z.1)).run' z.2

/-- **An adversary without coins does at least as well as the adversary with a simulator.**

The simulator asks the random oracles at most once per call.

The new adversary asks them at most `Q` times, the calls of the first adversary.

Each outcome of its run is an outcome of the adversary with the simulator.

It is chosen by maximizing, so it need not be efficient. -/
theorem exists_prEvent_duplexRomRun_le
    {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))}
    (hS : ∀ t s, IsQueryBoundP ((S t).run s) (·.isRight = true) 1) (s₀ : σ)
    (adv : OracleComp (GameSpec A Msg Dg) γ) {Q : ℕ} (hQ : WithinCost (fun _ => 1) adv Q)
    (V : γ × List (PermEntry A) → OracleComp (DuplexOracleSpec Msg Dg A) β) (p : β → Prop) :
    ∃ adv' : OracleComp (DuplexOracleSpec Msg Dg A) (γ × List (PermEntry A)),
      adv'.IsTotalQueryBound Q ∧
      Pr{let z ← duplexRomRun (do
          let a ← duplexAdversary S s₀ (duplexLoggedAdversary adv)
          liftComp (V a) (DuplexRomSpec Msg Dg A))}[p z] ≤
        Pr{let z ← duplexRomExperiment adv' V}[p z] ∧
      ∀ z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg A).randomOracle adv').run ∅),
        z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg A).romImpl
          (duplexAdversary S s₀ (duplexLoggedAdversary adv))).run ∅) := by
  -- The new adversary is chosen by maximizing, so it need not be efficient.
  obtain ⟨adv', hadv', hle, hsupp⟩ := exists_isTotalQueryBound_romImpl_le
    (fun z => (simulateQ (DuplexOracleSpec Msg Dg A).randomOracle (V z.1)).run' z.2) p
    (isQueryBoundP_duplexAdversary hS (isQueryBound_duplexLoggedAdversary adv hQ) s₀) ∅
  refine ⟨adv', hadv', le_of_eq_of_le ?_ hle, hsupp⟩
  -- The verifier flips no coin, so the random oracles with coins answer it as without.
  have hV : ∀ z, simulateQ (DuplexOracleSpec Msg Dg A).romImpl
      (liftComp (V z) (DuplexRomSpec Msg Dg A)) =
        simulateQ (DuplexOracleSpec Msg Dg A).randomOracle (V z) := fun z =>
    QueryImpl.simulateQ_add_liftComp_right _ _ _
  simp only [duplexRomRun, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind, hV]

end Sim

/-! ## The simulator with duplexing calls -/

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

end Calls

variable [DecidableEq Msg] [SampleableType Dg] [SampleableType E] [SampleableType C]
  [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C] [FinEnum (SpongeState Dg E C)]

/-- **A verifier that keeps the duplex discipline moves to the random-oracle model.**

An event is at most the duplex bound at `N` more likely than against an adversary of the oracles.

It asks the random oracles at most `Q` times, the calls of the first adversary, and flips no coin.

Each outcome of its run is an outcome of the adversary with the simulator.

It is chosen by maximizing, so it need not be efficient. -/
theorem exists_prEvent_duplexVerifierGame_le {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks)
    (adv : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) γ) {Q : ℕ}
    (hQ : WithinCost (fun _ => 1) adv Q)
    (V : γ × List (PermEntry (SpongeState Dg E C)) →
      OracleComp (DuplexOracleSpec Msg Dg (SpongeState Dg E C)) β)
    (hV : ∀ z, DuplexCallsRom (IsDuplexCall iv blocks)
      (liftComp (V z) (DuplexRomSpec Msg Dg (SpongeState Dg E C))) [])
    {N : ℕ} (hN : WithinDuplexCost (fun m => (P.pad m).length) (duplexVerifierGame adv V) N)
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
  -- The new adversary comes from the generic bound, which picks it by maximizing.
  obtain ⟨adv', hadv', hle, hsupp⟩ := exists_prEvent_duplexRomRun_le
    (isQueryBoundP_duplexSimulator P) (SimState.init iv) adv hQ V p
  -- The indifferentiability bound moves the game from the permutation to the random oracles.
  have h := (prEvent_duplexGame_le P iv hblocks (pure ()) (fun _ => duplexLoggedAdversary adv) _
    (fun _ z => hV z) hN p).1
  simp only [simulateQ_pure, pure_bind] at h
  exact ⟨adv', hadv', h.trans (add_le_add hle le_rfl), hsupp⟩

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
