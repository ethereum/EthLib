module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.HonestCoupling

/-!
# The honest signer couples with the counted signer

The honest signer spends no budget.

Its result, reveals and final state have the law of the counted signer at one fixed budget.

A signer matches the counted signer when its runs and its projected means agree with counted ones.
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

section Matches

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate) (parameter : PublicParameter)
  (data : PublicData) (m : Message)

/-- The runs of a signer on a message match the counted signer's runs. -/
structure MatchesCounted {H : Type} [HonestReads H HashInput]
    (sign : OracleComp (CostSpec H) (Option Signature)) : Prop where
  /-- Each run agrees with a counted run on its result, reveals and state. -/
  point : ∀ budget (s : DebtState HashInput HashOutput Coordinate),
    ∀ o1 ∈ support (interp tg initial model sign budget s),
      ∃ signBudget, ∃ o1' ∈ support (interp tg initial model (signCostSource parameter data m)
          signBudget s),
        o1'.1.1 = o1.1.1 ∧ o1'.1.2.1 = o1.1.2.1 ∧ o1'.2 = o1.2
  /-- The mean of a bound that reads only the result and the state is at most a counted mean. -/
  mean : ∀ budget (s : DebtState HashInput HashOutput Coordinate)
      (G : Option (Option Signature) × DebtState HashInput HashOutput Coordinate → ℝ≥0∞),
    ∃ signBudget,
      ∑' o, Pr{let x ← interp tg initial model sign budget s}[x = o] * G (o.1.1, o.2) ≤
      ∑' o, Pr{let x ← (interp tg initial model (signCostSource parameter data m) signBudget
          s)}[x = o] * G (o.1.1, o.2)

/-- The counted signer matches itself, at the same budget. -/
theorem matchesCounted_signCostSource :
    MatchesCounted tg initial model parameter data m (signCostSource parameter data m) :=
  ⟨fun budget _ o1 ho1 => ⟨budget, o1, ho1, rfl, rfl, rfl⟩, fun budget _ _ => ⟨budget, le_rfl⟩⟩

/-- The honest signer matches the counted signer. -/
theorem matchesCounted_honestSignCostSource :
    MatchesCounted tg initial model parameter data m (honestSignCostSource parameter data m) := by
  obtain ⟨B, hsum, hsupp⟩ := honestSignCostSource_coupled tg initial model parameter data m
  refine ⟨fun budget s o1 ho1 => ?_, fun budget s G => ⟨B, le_of_eq (hsum budget s
    (fun p => G (p.1.1, p.2)))⟩⟩
  obtain ⟨o1', ho1', hpr⟩ := (hsupp budget s o1 ho1).2
  exact ⟨B, o1', ho1', congrArg (fun p => p.1.1) hpr, congrArg (fun p => p.1.2) hpr,
    congrArg (fun p => p.2) hpr⟩

end Matches

end SphincsSecurity.Security.ForsPotential
