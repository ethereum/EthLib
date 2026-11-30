module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.HonestForm

/-!
# The honest signer is the honest form of the counted signer

Under a query map that keeps draws and reveals, simulating the signer simulates its lift and charge.

The honest form turns the counted lift into honest reads and the counted charge into nothing.

So the honest signer is the honest form of the counted signer.
-/

@[expose] public section

open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (simulateQ_sequenceFin)

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete HiddenGraph
open HiddenCost (HonestInput KeepsPrivate toHonest)

variable {H H' : Type} {φ : QueryImpl (CostSpec H) (OracleComp (CostSpec H'))}
  (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
  (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)

theorem simulateQ_treeCostSource (h : KeepsPrivate φ) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    simulateQ φ (treeCostSource (H := H) data index κ leaf) =
      treeCostSource (H := H') data index κ leaf := by
  simp only [treeCostSource, simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin,
    h.simulateQ_reveal]

theorem simulateQ_layerCostSearchWith (index : Index) (lay : Layer) :
    simulateQ φ (layerCostSearchWith lift charge parameter data index lay) =
      layerCostSearchWith (fun c => simulateQ φ (lift c)) (fun n => simulateQ φ (charge n))
        parameter data index lay := by
  simp only [layerCostSearchWith, simulateQ_bind]
  refine bind_congr fun found => ?_
  cases found <;> simp only [simulateQ_bind, simulateQ_pure]

theorem simulateQ_finishCostSourceWith (h : KeepsPrivate φ) (message : Message)
    (randomness : Randomness) :
    simulateQ φ (finishCostSourceWith lift charge parameter data message randomness) =
      finishCostSourceWith (fun c => simulateQ φ (lift c)) (fun n => simulateQ φ (charge n))
        parameter data message randomness := by
  simp only [finishCostSourceWith, simulateQ_bind, Concrete.simulateQ_sequenceDep,
    simulateQ_layerCostSearchWith]
  refine bind_congr fun digest => bind_congr fun _ => bind_congr fun found => ?_
  cases found with
  | none => simp only [simulateQ_pure]
  | some found =>
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_sequenceFin, h.simulateQ_reveal,
        simulateQ_treeCostSource data h]

theorem simulateQ_signCostSourceLoopWith (h : KeepsPrivate φ) (message : Message)
    (step : Randomness) :
    ∀ attempts randomness,
      simulateQ φ (signCostSourceLoopWith lift charge parameter data message step attempts
          randomness) =
        signCostSourceLoopWith (fun c => simulateQ φ (lift c)) (fun n => simulateQ φ (charge n))
          parameter data message step attempts randomness
  | 0, _ => by simp only [signCostSourceLoopWith, simulateQ_pure]
  | attempts + 1, randomness => by
      rw [signCostSourceLoopWith, signCostSourceLoopWith, simulateQ_bind]
      refine bind_congr fun first => ?_
      split
      · exact simulateQ_finishCostSourceWith lift charge parameter data h message randomness
      · exact simulateQ_signCostSourceLoopWith h message step attempts (randomness + step)

/-- Under a map that keeps draws and reveals, simulating the signer simulates its lift and charge.

The draws and reveals of the signer stay as they are. -/
theorem simulateQ_signCostSourceWith (h : KeepsPrivate φ) (message : Message) :
    simulateQ φ (signCostSourceWith lift charge parameter data message) =
      signCostSourceWith (fun c => simulateQ φ (lift c)) (fun n => simulateQ φ (charge n))
        parameter data message := by
  rw [signCostSourceWith, signCostSourceWith, simulateQ_bind, h.simulateQ_liftM]
  refine bind_congr fun start => ?_
  exact simulateQ_signCostSourceLoopWith lift charge parameter data h message _ _ start

/-- The honest signer is the honest form of the counted signer. -/
theorem honestSignCostSource_eq_simulateQ_toHonest (message : Message) :
    honestSignCostSource parameter data message =
      simulateQ toHonest (signCostSource parameter data message) := by
  have h := simulateQ_signCostSourceWith (H := Empty) (H' := HonestInput HashInput) (φ := toHonest)
    (fun c => liftM c) HiddenCost.tick parameter data HiddenCost.keepsPrivate_toHonest message
  rw [signCostSource, h, honestSignCostSource]
  simp only [HiddenCost.simulateQ_toHonest_liftM, HiddenCost.simulateQ_toHonest_tick]
  rfl

end SphincsSecurity.Security.GraphView
