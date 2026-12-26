module

public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# Proofs: charge bounds through simulations

A simulation asks at most as many queries as the computation it runs costs.
-/

@[expose] public section

namespace OracleComp

open OracleSpec PFunctor.FreeM

/-! ## A count of queries through a simulation -/

section RunCount

variable {ι₀ ι₁ : Type} {spec : OracleSpec ι₀} {spec' : OracleSpec ι₁} {σ : Type}

/-- **A simulation asks at most as many queries as the computation it runs costs.**

Each call `t` of the handler, from every state, asks at most `cost t` queries that satisfy `p`. -/
theorem isQueryBoundP_run_simulateQ_of_cost_step
    (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    {p : ι₁ → Prop} [DecidablePred p] {cost : ι₀ → ℕ}
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) p (cost t)) {α : Type}
    {oa : OracleComp spec α} {N : ℕ}
    (hN : IsQueryBound oa N (fun t n => cost t ≤ n) fun t n => n - cost t) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run s) p N := by
  rw [IsQueryBound, ← PFunctor.FreeM.isChargeBound_iff_isRollBound_nat] at hN
  rw [isQueryBoundP_iff_isChargeBound]
  exact isChargeBound_run_simulateQ
    (fun t s => (isQueryBoundP_iff_isChargeBound _ _ _).1 (hstep t s)) hN s

end RunCount

end OracleComp
