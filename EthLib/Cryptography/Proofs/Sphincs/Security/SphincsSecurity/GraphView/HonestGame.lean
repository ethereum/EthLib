module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.CountedGame

/-!
# The graph-reveal signer with honest reads

The signer's counter searches, digest and landing calls become honest reads, and it ticks nothing.

Key generation's tick and the adversary's and verifier's raw queries keep their cost.

On a fixed answer function, the signer after landing signs as the counted one, at no cost.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph
open HiddenCost (HonestInput HonestReads)
attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  Seeded.finishSign digestAttemptLimit sequenceFin

/-- The cost interface with honest reads of raw hash inputs. -/
abbrev HonestCostSpec := CostSpec (HonestInput HashInput)

/-- A hash query as an honest read. -/
noncomputable def honestHash : QueryImpl HashSpec (OracleComp HonestCostSpec) where
  toFun bytes :=
  HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) ⟨bytes⟩

/-- A hash computation whose every query is an honest read. -/
noncomputable def liftHonest {α : Type} (computation : OracleComp HashSpec α) :
    OracleComp HonestCostSpec α :=
  simulateQ honestHash computation

theorem liftHonest_query_bind {α : Type} (input : HashInput)
    (next : HashOutput → OracleComp HashSpec α) :
    liftHonest (liftM (HashSpec.query input) >>= next) =
      HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) ⟨input⟩ >>=
        fun value => liftHonest (next value) := by
  simp only [liftHonest, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
    OracleQuery.input_query, id_map, honestHash]

theorem fixedCostSource_honestRead (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (honest : HonestInput HashInput) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.honestRead (D := HashInput) (R := HashOutput) (ι := Coordinate) honest) =
      pure (f honest.input) := by
  rw [HiddenCost.honestRead, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, QueryImpl.withAddCost, QueryImpl.withCost, HiddenCost.sourceCost,
    fixedSource, fixedView]
  change (fun a => (a, (1 : Multiplicative Nat))) <$> pure (f honest.input) = _
  simp only [map_pure]

/-- On a fixed answer function, an honest hash computation returns its value at no cost. -/
theorem fixedCostSource_liftHonest (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedCostSource f table) (liftHonest computation) =
      pure (evalWithAnswerFn f computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftHonest, simulateQ_pure, evalWithAnswerFn_pure]
  | query_bind input next ih =>
      rw [liftHonest_query_bind, simulateQ_bind, fixedCostSource_honestRead, pure_bind, ih,
        evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]

/-- The honest lift and the empty charge cost nothing. -/
theorem costsAtScale_honest (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    CostsAtScale f table liftHonest (fun _ => pure ()) 0 :=
  ⟨fun c => by rw [fixedCostSource_liftHonest, Nat.zero_mul]; rfl,
    fun amount => by
      rw [simulateQ_pure, Nat.zero_mul]
      apply WriterT.ext
      simp [AddWriterT.addTell]⟩

/-- One layer's counter search, as honest reads and with no tick. -/
noncomputable def honestLayerCostSearch (parameter : PublicParameter) (data : PublicData)
    (index : Index) (lay : Layer) : OracleComp HonestCostSpec (Option (Counter × Encoding)) :=
  layerCostSearchWith liftHonest (fun _ => pure ()) parameter data index lay

/-- The signer after landing, with its hash computations as honest reads. -/
noncomputable def honestFinishCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) : OracleComp HonestCostSpec (Option Signature) :=
  finishCostSourceWith liftHonest (fun _ => pure ()) parameter data message randomness

/-- On a fixed answer function, the honest signer after landing signs at no cost.

Its signature is the counted signer's. -/
theorem fixed_honestFinishCostSource (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message)
    (randomness : Randomness) :
    simulateQ (fixedCostSource f table) (honestFinishCostSource parameter data message randomness) =
      pure (assembled f parameter data table message randomness) := by
  rw [honestFinishCostSource,
    fixed_finishCostSourceWith _ _ f table 0 (costsAtScale_honest f table), Nat.zero_mul]
  rfl

/-- The scan of randomizers from a start by a fixed step, with honest landing calls. -/
noncomputable def honestSignCostSourceLoop (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) :
    Nat → Randomness → OracleComp HonestCostSpec (Option Signature) :=
  signCostSourceLoopWith liftHonest (fun _ => pure ()) parameter data message step

/-- The honest signer: one uniform start, then the scan with the message's step. -/
noncomputable def honestSignCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) : OracleComp HonestCostSpec (Option Signature) :=
  signCostSourceWith liftHonest (fun _ => pure ()) parameter data message

/-- The honest-reading game.

Key generation's tick and the adversary's and verifier's hash queries are charged. -/
noncomputable def honestCostGame (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) : OracleComp HonestCostSpec Bool :=
  costGameWith (honestSignCostSource parameter data) parameter data adversary

end SphincsSecurity.Security.GraphView
