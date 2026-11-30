module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.ShortQueries

/-!
# A rich graph-view program

The rich program returns the forgery, the signing log, the answer of the verifier and the reveals.

The win event of the original game is a function of its result.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open HiddenCost GraphView Concrete

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Generic

variable {D R ι H : Type}

def revealed : (SourceCostSpec D R ι H).Domain → List ι
  | .inl (.inr (.inr coordinate)) => [coordinate]
  | _ => []

omit [Params] in
/-- A source query has the same reveals whatever the honest-read type. -/
theorem revealed_source {H' : Type} (input : (HiddenRows.SourceSpec D R ι).Domain) :
    revealed (R := R) (H := H) (.inl input) = revealed (R := R) (H := H') (.inl input) := by
  rcases input with _ | _ | _ <;> rfl

/-- Record the coordinates of every privileged reveal, in order. -/
def withReveals {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (SourceCostSpec D R ι H) (α × List ι) :=
  OracleComp.construct (fun value => pure (value, []))
    (fun input _ next => do
      let value ← liftM ((SourceCostSpec D R ι H).query input)
      let result ← next value
      return (result.1, revealed input ++ result.2)) computation

omit [Params] in
theorem withReveals_pure {α : Type} (value : α) :
    withReveals (pure value : OracleComp (SourceCostSpec D R ι H) α) = pure (value, []) := rfl

omit [Params] in
theorem withReveals_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    withReveals (liftM ((SourceCostSpec D R ι H).query input) >>= next) =
      liftM ((SourceCostSpec D R ι H).query input) >>= fun value =>
        (fun result => (result.1, revealed input ++ result.2)) <$> withReveals (next value) := by
  simp only [withReveals, OracleComp.construct_query_bind, map_eq_bind_pure_comp]
  rfl

omit [Params] in
theorem fst_withReveals {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    Prod.fst <$> withReveals computation = computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [withReveals_query_bind, map_bind]
      congr 1
      funext value
      rw [Functor.map_map]
      exact ih value

omit [Params] in
theorem cap_query_bind_gen {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α)
    (budget : Nat) :
    cap (liftM ((SourceCostSpec D R ι H).query input) >>= next) budget =
      if sourceCost input ≤ budget then
        liftM ((SourceCostSpec D R ι H).query input) >>= fun value => cap (next value)
            (budget - sourceCost input)
      else pure none := rfl

omit [Params] in
theorem cap_map {α β : Type} (g : α → β) (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : Nat) : cap (g <$> computation) budget = Option.map g <$> cap computation budget := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind, cap_query_bind_gen, cap_query_bind_gen]
      split
      · rw [map_bind]
        congr 1
        funext value
        exact ih value _
      · rfl

omit [Params] in
theorem trace_map {α β : Type} (g : α → β) (computation : OracleComp (SourceCostSpec D R ι H) α) :
    trace (g <$> computation) = (fun result => (g result.1, result.2)) <$> trace computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind, trace_query_bind, trace_query_bind, map_bind]
      congr 1
      funext value
      rw [ih value, Functor.map_map, Functor.map_map]

omit [Params] in
theorem erase_map [HonestReads H D] {α β : Type} (g : α → β)
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    erase (g <$> computation) = g <$> erase computation := by
  simp only [erase, simulateQ_map]

end Generic

theorem outside_stopped_map {A α β : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (table : HiddenGraph.Table)
    (g : α → β)
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    HiddenOutside.stopped model table (g <$> computation) known cache =
      Option.map (fun result => (g result.1, result.2)) <$>
        HiddenOutside.stopped model table computation known cache := by
  induction computation using OracleComp.inductionOn generalizing known cache with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind]
      rcases input with draw | (bytes | coordinate)
      · rw [outside_stopped_private, outside_stopped_private, map_bind]
        congr 1
        funext value
        exact ih value known cache
      · rw [outside_stopped_hash, outside_stopped_hash]
        cases model.parse bytes with
        | none =>
            simp only [map_bind]
            congr 1
            funext result
            exact ih _ known _
        | some query =>
            dsimp only
            split_ifs
            · simp
            · exact ih _ _ cache
            · simp only [map_bind]
              congr 1
              funext result
              exact ih _ known _
      · rw [outside_stopped_reveal, outside_stopped_reveal]
        exact ih _ _ cache


/-- The forgery, the signing log and the answer of the verifier in the graph-view game. -/
abbrev Outcome := Forgery × QueryLog SigningSpec × Bool

def outcomeWins (outcome : Outcome) : Bool :=
  decide (SigningTranscript.Valid outcome.2.1 ∧
      ¬SigningTranscript.Contains outcome.2.1 outcome.1) &&
    outcome.2.2

/-- The rest of the game against a signer, with its whole outcome. -/
noncomputable def costRestXWith {H : Type}
    (sign : Message → OracleComp (GraphView.CostSpec H) (Option Signature))
    (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp (GraphView.CostSpec H) Outcome := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (GraphView.costInteractionWith sign) (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec
      Bool)
  return (forgery, log, verified)

/-- The game against a signer with its whole outcome: key generation's tick, then the rest. -/
noncomputable def costGameXWith {H : Type}
    (sign : Message → OracleComp (GraphView.CostSpec H) (Option Signature))
    (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp (GraphView.CostSpec H) Outcome := do
  HiddenCost.tick Prefix.keygenHashCost
  costRestXWith sign parameter data adversary

/-- The rest of the game against the counted signer, with its whole outcome. -/
noncomputable abbrev costRestX (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) :
    OracleComp CostSpec Outcome :=
  costRestXWith (signCostSource parameter data) parameter data adversary

/-- The game against the counted signer, with its whole outcome. -/
noncomputable abbrev costGameX (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) :
    OracleComp CostSpec Outcome :=
  costGameXWith (signCostSource parameter data) parameter data adversary

/-- The game is its whole outcome mapped to the win. -/
theorem costGameWith_eq_map {H : Type}
    (sign : Message → OracleComp (GraphView.CostSpec H) (Option Signature))
    (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    costGameWith sign parameter data adversary =
      outcomeWins <$> costGameXWith sign parameter data adversary := by
  simp only [costGameWith, costGameXWith, costRestWith, costRestXWith, map_bind, map_pure,
    outcomeWins]

theorem costGame_eq_map (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    costGame parameter data adversary = outcomeWins <$> costGameX parameter data adversary :=
  costGameWith_eq_map _ parameter data adversary

/-- The rich program against a signer, run in the stopped and comparison worlds. -/
noncomputable def richProgramWith {H : Type}
    (sign : PublicParameter → PublicData → Message →
      OracleComp (GraphView.CostSpec H) (Option Signature))
    (adversary : Adversary) (q : Nat) (parameter : PublicParameter) (data : PublicData) :
    OracleComp (GraphView.CostSpec H) (Option Outcome × List HiddenGraph.Coordinate) :=
  withReveals (cap (costGameXWith (sign parameter data) parameter data adversary) q)

/-- The rich program against the counted signer. -/
noncomputable abbrev richProgram (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : PublicData) : OracleComp CostSpec (Option Outcome × List HiddenGraph.Coordinate) :=
  richProgramWith signCostSource adversary q parameter data

/-- The capped game is the rich program mapped to the win. -/
theorem cap_costGameWith_eq {H : Type}
    (sign : PublicParameter → PublicData → Message →
      OracleComp (GraphView.CostSpec H) (Option Signature))
    (adversary : Adversary) (q : Nat) (parameter : PublicParameter) (data : PublicData) :
    cap (costGameWith (sign parameter data) parameter data adversary) q =
      (fun result => Option.map outcomeWins result.1) <$>
          richProgramWith sign adversary q parameter data := by
  rw [richProgramWith, ← Functor.map_map, fst_withReveals, costGameWith_eq_map, cap_map]

theorem cap_costGame_eq (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : PublicData) :
    cap (costGame parameter data adversary) q =
      (fun result => Option.map outcomeWins result.1) <$>
          richProgram adversary q parameter data :=
  cap_costGameWith_eq _ adversary q parameter data

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
    highsSampleable
  remainingSampleable

/-- A result of the stopped rich program that wins the original game. -/
def RichWin (result : ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) ×
    QueryCache HashSpec) : Prop :=
  ∃ value, result.1.1.1 = some value ∧ outcomeWins value = true

/-- The data of one public and structural sample, with given walk steps.

Only the signer reads the steps, and the keys and paths do not depend on them. -/
noncomputable def sampleData (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (steps : Message → Randomness := fun _ => 0) :
    PublicData :=
  GraphView.publicData (labelsOf (splitMaterial parameterOutput highs remaining fixed)
    (splitAnswers highs remaining fixed)) steps

end SphincsSecurity.Security.HiddenBridge
