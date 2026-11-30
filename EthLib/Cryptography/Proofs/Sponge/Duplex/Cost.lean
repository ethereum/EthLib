module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Transfer

/-!
# Proofs: the cost of a game in three parts

The cost of a game in three parts is at most the sum of the costs of its parts.

In the ideal world, a game asks the random oracles at most as often as it costs.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Msg Dg A : Type}

/-! ## The cost of the parts -/

/-- **The cost of a game in three parts is at most the sum of the costs of its parts.**

Each honest part is costed as the calls of the game that it makes. -/
theorem withinDuplexCost_duplexGame (hashCost : Msg → ℕ) {β γ δ : Type}
    {pre : OracleComp (RomSpec Msg Dg) β} {adv : β → OracleComp (GameSpec A Msg Dg) γ}
    {post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ} {Np Na Nv : ℕ}
    (hpre : WithinDuplexCost hashCost (simulateQ (romToGame (S := A)) pre) Np)
    (hadv : ∀ x ∈ support pre, WithinCost hashCost (adv x) Na)
    (hpost : ∀ x ∈ support pre, ∀ a ∈ support (adv x),
      WithinDuplexCost hashCost (simulateQ duplexRomToGame (post x a)) Nv) :
    WithinDuplexCost hashCost (duplexGame pre adv post) (Np + Na + Nv) := by
  simp only [WithinDuplexCost, WithinCost, IsQueryBound,
    ← PFunctor.FreeM.isChargeBound_iff_isRollBound_nat] at hpre hadv hpost ⊢
  rw [add_assoc]
  refine PFunctor.FreeM.IsChargeBound.bind_support hpre fun x hx =>
    PFunctor.FreeM.IsChargeBound.bind_support
      (isChargeBound_simulateQ (fun t => ?_) (hadv x ?_)) fun a ha => hpost x ?_ a ?_
  -- A call of the adversary is one call of the game, at the same cost.
  · exact (PFunctor.FreeM.isChargeBound_lift_iff _).2 (Nat.zero_add _).le
  -- The adversary runs after an outcome of the first part.
  · rwa [← support_simulateQ_romToGame (A := A)]
  -- The last part runs after an outcome of the first part.
  · rwa [← support_simulateQ_romToGame (A := A)]
  -- The last part also runs after an outcome of the adversary.
  · rwa [← support_simulateQ_advToGame]

/-! ## The ideal world -/

variable {σ : Type} {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))}
  {hashCost : Msg → ℕ}

/-- **In the ideal world, a game asks the random oracles at most as often as it costs.**

The simulator asks them at most once per call, and a hash costs at least 1. -/
theorem isQueryBoundP_run'_simulateQ_duplexIdealImpl (hS : AsksOnce S)
    (hcost : ∀ m, 1 ≤ hashCost m) {α : Type} {game : OracleComp (DuplexGameSpec A Msg Dg) α}
    {N : ℕ} (hN : WithinDuplexCost hashCost game N) (s₀ : σ) :
    IsQueryBoundP ((simulateQ (duplexIdealImpl S) game).run' s₀) (·.isRight = true) N := by
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine isQueryBoundP_run_simulateQ_of_cost_step _
    (fun t s => (isQueryBoundP_iff_isChargeBound _ _ _).2 ?_) hN s₀
  rcases t with ((n | q) | m) | x
  -- A coin asks no random oracle.
  · simp only [duplexIdealImpl, OracleComp.liftM_run_StateT]
    refine (PFunctor.FreeM.isChargeBound_lift_iff _).2 ?_
    simp only [duplexQueryCost, queryCost, zero_add]
    rfl
  -- A call of the simulator asks at most once, at the cost 1 of a permutation query.
  · exact (isQueryBoundP_iff_isChargeBound _ _ _).1 (hS q s)
  -- A hash asks once, at a cost of at least 1.
  · simp only [duplexIdealImpl, OracleComp.liftM_run_StateT]
    refine (PFunctor.FreeM.isChargeBound_lift_iff _).2 ?_
    simp only [duplexQueryCost, queryCost, zero_add]
    split_ifs <;> simp [hcost]
  -- A duplexing call asks once, at the cost 1.
  · simp only [duplexIdealImpl, OracleComp.liftM_run_StateT]
    refine (PFunctor.FreeM.isChargeBound_lift_iff _).2 ?_
    simp only [duplexQueryCost, zero_add]
    split_ifs <;> simp

/-- **Run as its three parts, a game asks the random oracles at most as often as it costs.**

The simulator asks them at most once per call, and a hash costs at least 1. -/
theorem isQueryBoundP_duplexGame_ideal (hS : AsksOnce S)
    (hcost : ∀ m, 1 ≤ hashCost m) (s₀ : σ) {β γ δ : Type} {pre : OracleComp (RomSpec Msg Dg) β}
    {adv : β → OracleComp (GameSpec A Msg Dg) γ}
    {post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ} {N : ℕ}
    (hN : WithinDuplexCost hashCost (duplexGame pre adv post) N) :
    IsQueryBoundP (do
      let x ← simulateQ romToDuplexRom pre
      let a ← duplexAdversary S s₀ (adv x)
      post x a) (·.isRight = true) N := by
  rw [← run'_simulateQ_duplexIdealImpl_duplexGame]
  exact isQueryBoundP_run'_simulateQ_duplexIdealImpl hS hcost hN s₀

/-- **The adversary with the simulator asks the random oracles at most as often as the game costs.**

The bound is the cost of the whole game, for every outcome of the first honest part.

A count of the adversary's own calls can give a tighter bound. -/
theorem isQueryBoundP_duplexAdversary_of_duplexGame (hS : AsksOnce S)
    (hcost : ∀ m, 1 ≤ hashCost m) (s₀ : σ) {β γ δ : Type} {pre : OracleComp (RomSpec Msg Dg) β}
    {adv : β → OracleComp (GameSpec A Msg Dg) γ}
    {post : β → γ → OracleComp (DuplexRomSpec Msg Dg A) δ} {N : ℕ}
    (hN : WithinDuplexCost hashCost (duplexGame pre adv post) N) {x : β} (hx : x ∈ support pre) :
    IsQueryBoundP (duplexAdversary S s₀ (adv x)) (·.isRight = true) N := by
  -- The whole run of the game in the ideal world asks at most `N` times.
  have h := isQueryBoundP_duplexGame_ideal hS hcost s₀ hN
  rw [isQueryBoundP_iff_isChargeBound] at h ⊢
  -- After the outcome `x` of the first part, the rest and so the adversary keep that bound.
  exact (PFunctor.FreeM.IsChargeBound.of_bind_right_of_mem_support h
    ((support_simulateQ_romToDuplexRom (A := A) pre).symm ▸ hx)).of_bind_left

end EthLib.Cryptography.Sponge
