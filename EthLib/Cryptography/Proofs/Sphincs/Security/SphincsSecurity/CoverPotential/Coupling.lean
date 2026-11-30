module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.HonestCoupling

/-!
# The honest signer couples with the counted signer

The honest signer spends no budget.

Its result, reveals and final state have the law of the counted signer at one fixed budget.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]
open HiddenGraph HiddenCost HiddenDebt GraphView

/-- The honest signer's runs are the counted signer's at a budget it cannot exhaust, spending none.

The budget does not depend on the starting budget or state. -/
theorem honestSignCostSource_coupled {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput)
    (model : HiddenRows.Model HashInput HashOutput A Coordinate) (parameter : PublicParameter)
    (data : PublicData) (m : Message) :
    ∃ B, (∀ budget state
        (G : (Option (Option Signature) × List Coordinate) ×
          DebtState HashInput HashOutput Coordinate → ℝ≥0∞),
        ∑' o, Pr{let x ← (interp tg initial model (honestSignCostSource parameter data m) budget
            state)}[x = o] * G (runProj o) =
          ∑' o, Pr{let x ← (interp tg initial model (signCostSource parameter data m) B
            state)}[x = o] * G (runProj o)) ∧
      ∀ budget state,
        ∀ o ∈ support (interp tg initial model (honestSignCostSource parameter data m) budget
            state),
          o.1.2.2.1 = [] ∧ ∃ o' ∈ support (interp tg initial model (signCostSource parameter data m)
            B state), runProj o' = runProj o := by
  obtain ⟨B, hB⟩ := exists_costAtMost (signCostSource parameter data m)
  rw [honestSignCostSource_eq_simulateQ_toHonest]
  exact ⟨B, fun budget state G => tsum_interp_toHonest tg initial model _ B hB G budget state,
    fun budget state o ho => ⟨(interp_toHonest_trace_eq_nil tg initial model _ budget state o ho).1,
      mem_support_interp_toHonest tg initial model _ B hB budget state o ho⟩⟩

end SphincsSecurity.Security.ForsPotential
