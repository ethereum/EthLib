module

public import VCVio.OracleComp.SimSemantics.Append.Core
public import ToMathlib.Control.WriterT
public import PolyFun.PFunctor.Free.Cost
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# Proofs: charge bounds through sums and simulations

Two charge bounds combine into one bound for a weighted sum of the charges.

A simulation asks at most as many queries as the computation it runs costs.
-/

@[expose] public section

namespace PFunctor.FreeM

variable {P : PFunctor} {α : Type*}

/-- Two charge bounds give one for the first charge plus `S` times the second. -/
theorem IsChargeBound.add_mul {x : FreeM P α} {c₁ c₂ : P.A → ℕ} {B₁ B₂ s₁ s₂ : ℕ}
    (h₁ : IsChargeBound x c₁ B₁ s₁) (h₂ : IsChargeBound x c₂ B₂ s₂) (S : ℕ) :
    IsChargeBound x (fun a => c₁ a + c₂ a * S) (B₁ + B₂ * S) (s₁ + s₂ * S) := by
  -- The pair of amounts `(x, y)` weighs `x + y * S`, which is additive and monotone.
  let weigh : ℕ × ℕ →+o ℕ :=
    { toFun := fun p => p.1 + p.2 * S
      map_zero' := by simp
      map_add' := fun p p' => by simp only [Prod.fst_add, Prod.snd_add]; ring
      monotone' := fun _ _ h =>
        add_le_add (Prod.le_def.1 h).1 (Nat.mul_le_mul_right S (Prod.le_def.1 h).2) }
  exact (isChargeBound_prod_iff.2 ⟨h₁, h₂⟩).map weigh

end PFunctor.FreeM

namespace OracleComp

open OracleSpec PFunctor.FreeM

/-! ## Lifts into a nested sum

A lift of a computation into `(a + b) + c` resolves through `a + (b + c)`.

The lemmas on one summand of a sum read the lift of computations instead.
-/

section NestedSum

variable {κ₁ κ₂ κ₃ : Type} {a : OracleSpec κ₁} {b : OracleSpec κ₂} {c : OracleSpec κ₃}

/-- Queries over `a + b` lifted to `(a + b) + c` are answered by the left handler. -/
theorem simulateQ_add_liftM_add_add {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl₁ : QueryImpl (a + b) m) (impl₂ : QueryImpl c m) {α : Type} (oa : OracleComp (a + b) α) :
    simulateQ (impl₁ + impl₂) (liftM oa : OracleComp ((a + b) + c) α) = simulateQ impl₁ oa := by
  rw [← liftComp_eq_liftM_add_add, simulateQ_add_liftComp_sum_left]

end NestedSum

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
