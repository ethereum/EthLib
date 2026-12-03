module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.Cost
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HashCalls

open EthLib.Cryptography.HashSig (counted simulate_withCost countHashQueries
  simulateQ_countHashQueries)

@[expose] public section

section

/-!
# The counted graph-reveal signer

On a fixed answer function, the counted signer returns the honest signature and its hash cost.

The signer charges the internal work of the graph even when every encoding attempt fails.
-/

open OracleComp OracleSpec

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph
attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  Seeded.finishSign digestAttemptLimit sequenceFin

/-- The cost interface of the graph view, with honest reads of inputs in the given type. -/
abbrev CostSpec (H : Type := Empty) := HiddenCost.SourceCostSpec HashInput HashOutput Coordinate H

open HiddenCost (HonestReads)

/-- The cost interface on a fixed answer function; an honest read is its raw query, at no cost. -/
noncomputable def fixedCostSource {H : Type} [HonestReads H HashInput]
    (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl (CostSpec H) (AddWriterT Nat ProbComp) :=
  QueryImpl.withAddCost
    (.mk fun
      | .inl request => fixedSource f table request
      | .inr (.inl _) => pure ()
      | .inr (.inr honest) =>
          fixedSource f table (.inr (.inl (HonestReads.toInput honest))))
    HiddenCost.sourceCost

/-- For any type of honest reads, a raw hash computation costs one per query. -/
theorem fixedCostSource_lift_hash {H : Type} [HonestReads H HashInput]
    (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedCostSource f table) (liftM computation : OracleComp (CostSpec H) α) =
      simulateQ (fixedWorldCost f) (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, simulateQ_pure]
  | query_bind input next ih =>
      simp only [liftM_bind, simulateQ_bind, ih]
      congr 1
      change simulateQ _ (liftM ((CostSpec H).query (.inl (.inr (.inl input))))) =
        simulateQ _ (liftM (OracleWorld.query (.inr input)))
      rw [simulateQ_spec_query, simulateQ_spec_query]
      simp [fixedCostSource, fixedWorldCost, QueryImpl.withAddCost_apply, fixedSource, fixedView,
        fixedHashWorld, HiddenCost.sourceCost]
      rfl

omit [Params] in
theorem fixedWorldCost_lift_hash (f : QueryImpl HashSpec Id)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedWorldCost f) (liftM computation : OracleComp OracleWorld α) =
      WriterT.mk (pure (evalWithAnswerFn f computation,
        Multiplicative.ofAdd (hashCalls f computation))) := by
  apply WriterT.ext
  have hcount : (simulateQ (fixedWorldCost f)
      (liftM computation : OracleComp OracleWorld α)).run =
      simulateQ (fixedHashWorld f) (countHashQueries
        (liftM computation : OracleComp OracleWorld α)) :=
    (simulateQ_countHashQueries (fixedHashWorld f) _).symm
  rw [hcount, fixedHashWorld_countHashQueries_lift_hash]
  rfl

section Honest

variable {H : Type} [HonestReads H HashInput]

theorem fixedCostSource_reveal (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (coordinate : Coordinate) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput) coordinate) =
      pure (table coordinate) := by
  rw [HiddenCost.reveal, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, QueryImpl.withAddCost, QueryImpl.withCost,
    HiddenCost.sourceCost, fixedSource, fixedView]
  change (fun a => (a, (1 : Multiplicative Nat))) <$> pure (table coordinate) = _
  simp only [map_pure]

theorem fixedCostSource_tick (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (amount : Nat) :
    simulateQ (fixedCostSource f table)
      (HiddenCost.tick (H := H) (D := HashInput) (R := HashOutput) (ι := Coordinate) amount) =
      AddWriterT.addTell amount := by
  rw [HiddenCost.tick, simulateQ_spec_query]
  apply WriterT.ext
  simp [fixedCostSource, QueryImpl.withAddCost, QueryImpl.withCost,
    HiddenCost.sourceCost, AddWriterT.addTell]

theorem fixedCostSource_sequence_reveal (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {n : Nat} (which : Fin n → Coordinate) :
    simulateQ (fixedCostSource f table) (sequenceFin fun index =>
      HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput) (which index)) =
      pure (fun index => table (which index)) := by
  induction n with
  | zero =>
      simp only [sequenceFin, simulateQ_pure]
      congr 1
      funext index
      exact index.elim0
  | succ n ih =>
      simp only [sequenceFin, simulateQ_bind, fixedCostSource_reveal, pure_bind,
        simulateQ_pure, ih]
      congr 1
      funext index
      cases index using Fin.cases <;> rfl

theorem fixedCostSource_sequenceFin_pure (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    {α : Type} {n : Nat} (computation : Fin n → OracleComp (CostSpec H) α) (values : Fin n → α)
    (h : ∀ i, simulateQ (fixedCostSource f table) (computation i) = pure (values i)) :
    simulateQ (fixedCostSource f table) (sequenceFin computation) = pure values := by
  induction n with
  | zero =>
      simp only [sequenceFin, simulateQ_pure]
      congr 1
      funext index
      exact index.elim0
  | succ n ih =>
      simp only [sequenceFin, simulateQ_bind, h 0, pure_bind, simulateQ_pure,
        ih (fun index => computation index.succ) (fun index => values index.succ)
          (fun i => h i.succ)]
      congr 1
      funext index
      cases index using Fin.cases <;> rfl

/-- The opening of one tree at the cost level reveals its secret and leaf; its path is public. -/
noncomputable def treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OracleComp (CostSpec H) TreeOpening := do
  let values ← sequenceFin fun k : Fin 2 =>
    HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput) (.fors index κ leaf k)
  return ⟨values 0, data.forsPath index κ leaf⟩

theorem fixed_forsCostSource (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (data : PublicData) (index : Index) (leaves : FTree → FLeaf) :
    simulateQ (fixedCostSource f table)
        (sequenceFin fun κ => treeCostSource (H := H) data index κ (leaves κ)) =
      pure (assembledFors data table index leaves) := by
  apply fixedCostSource_sequenceFin_pure
  intro κ
  rw [treeCostSource, simulateQ_bind, fixedCostSource_sequence_reveal, pure_bind, simulateQ_pure]
  rfl

end Honest

/-- The counter search of one layer, with a lift of hash computations and a charge of work.

On success it charges the chain values, the path and the recovery of the root of the layer. -/
noncomputable def layerCostSearchWith {H : Type}
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)
    (index : Index) (lay : Layer) : OracleComp (CostSpec H) (Option (Counter × Encoding)) := do
  let found ← lift (layerSearch parameter data index lay)
  match found with
  | some pair => do
      charge (192 + treePathCost lay + recoverCost lay)
      return some pair
  | none => return none

/-- The counter search of one layer at the cost level.

On success it charges the chain values, the path and the recovery of the root of the layer. -/
noncomputable def layerCostSearch (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : OracleComp CostSpec (Option (Counter × Encoding)) :=
  layerCostSearchWith (fun c => liftM c) HiddenCost.tick parameter data index lay

/-- The signer after landing, with a lift of hash computations and a charge of work. -/
noncomputable def finishCostSourceWith {H : Type}
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) : OracleComp (CostSpec H) (Option Signature) := do
  let digest ← lift (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  charge (forsTrees * treeOpenCost + forsRecoverCost)
  let index := digestIndex digest
  let some found ← sequenceDep (α := fun _ => Counter × Encoding)
      (layerCostSearchWith lift charge parameter data index)
    | return none
  let values ← sequenceFin fun lay : Layer => sequenceFin fun chain =>
    HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput)
      (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))
  let opening ← sequenceFin fun κ => treeCostSource data index κ (digestLeaves digest κ)
  return some ⟨randomness, opening, layerSignatures data index found values⟩

noncomputable def finishCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) : OracleComp CostSpec (Option Signature) :=
  finishCostSourceWith (fun c => liftM c) HiddenCost.tick parameter data message randomness

/-- On a fixed answer function, the lift and the charge cost their work times a scale.

The lift returns the computation's value and costs its hash calls times the scale. -/
structure CostsAtScale {H : Type} [HonestReads H HashInput] (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table)
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (scale : ℕ) : Prop where
  lift_eq : ∀ {α : Type} (computation : OracleComp HashSpec α),
    simulateQ (fixedCostSource f table) (lift computation) =
      WriterT.mk (pure (evalWithAnswerFn f computation,
        Multiplicative.ofAdd (scale * hashCalls f computation)))
  charge_eq : ∀ amount, simulateQ (fixedCostSource f table) (charge amount) =
    AddWriterT.addTell (scale * amount)

/-- On a fixed answer function, one layer's search costs its hash cost times a scale.

The lift costs each hash call and the charge each unit of work that scale. -/
theorem fixed_layerCostSearchWith {H : Type} [HonestReads H HashInput]
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) (scale : ℕ)
    (h : CostsAtScale f table lift charge scale)
    (parameter : PublicParameter) (data : PublicData) (index : Index) (lay : Layer) :
    simulateQ (fixedCostSource f table) (layerCostSearchWith lift charge parameter data index lay) =
      WriterT.mk (pure
        (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
          (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay))
          encodingAttemptLimit 0,
        Multiplicative.ofAdd (scale * layerHashCost f parameter data index lay))) := by
  simp only [layerCostSearchWith, simulateQ_bind, h.lift_eq]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, pure_bind, layerSearch,
    ReferenceChoice.eval_search, layerHashCost]
  cases hs : firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay))
      encodingAttemptLimit 0 with
  | none =>
      simp only [simulateQ_pure, WriterT.run_pure, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, map_pure, mul_one]
  | some pair =>
      simp only [simulateQ_bind, h.charge_eq, simulateQ_pure, WriterT.run_bind,
        WriterT.run_pure, AddWriterT.run_addTell, pure_bind, Option.isSome_some, ↓reduceIte,
        map_pure, mul_one]
      simp only [← ofAdd_add, Nat.mul_add, ← Nat.add_assoc]

/-- Sequencing cost-level computations of fixed results and costs. -/
theorem fixed_sequenceDep {H : Type} [HonestReads H HashInput] (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) :
    ∀ {n : Nat} {α : Fin n → Type}
      (computation : (i : Fin n) → OracleComp (CostSpec H) (Option (α i)))
      (results : (i : Fin n) → Option (α i)) (cost : Fin n → Nat),
      (∀ i, simulateQ (fixedCostSource f table) (computation i) =
        WriterT.mk (pure (results i, Multiplicative.ofAdd (cost i)))) →
      simulateQ (fixedCostSource f table) (sequenceDep computation) =
        WriterT.mk (pure (Completeness.allSome results,
          Multiplicative.ofAdd (seqCost (fun i => (results i).isSome) cost)))
  | 0, _, _, _, _, _ => by
      simp only [sequenceDep, simulateQ_pure]
      apply WriterT.ext
      simp only [WriterT.run_pure, WriterT.run_mk, Completeness.allSome, seqCost]
      rw [dite_eq_left (fun i => Fin.elim0 i)]
      simp only [ofAdd_zero]
      congr 3
      funext i
      exact i.elim0
  | n + 1, α, computation, results, cost, h => by
      have h0 := h (Fin.last _)
      have ih := fixed_sequenceDep f table (α := fun i => α i.castSucc)
        (fun i => computation i.castSucc)
        (fun i => results i.castSucc) (fun i => cost i.castSucc) (fun i => h i.castSucc)
      apply WriterT.ext
      rw [sequenceDep, simulateQ_bind, h0]
      cases hhead : results (Fin.last _) with
      | none =>
          simp only [WriterT.run_bind, WriterT.run_mk, pure_bind,
            simulateQ_pure, WriterT.run_pure, map_pure, seqCost, hhead, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, mul_one]
          congr 2
          unfold Completeness.allSome
          rw [dite_eq_right (fun hall => by simpa [hhead] using hall (Fin.last _))]
      | some head =>
          simp only [WriterT.run_bind, WriterT.run_mk, pure_bind,
            simulateQ_bind, ih, seqCost, hhead, Option.isSome_some, ↓reduceIte]
          by_cases hall : ∀ i : Fin n, (results i.castSucc).isSome
          · have hsome : Completeness.allSome (fun i : Fin n => results i.castSucc) =
                some fun i => (results i.castSucc).get (hall i) := dite_eq_left hall
            have hall' : ∀ i : Fin (n + 1), (results i).isSome := by
              intro i
              refine Fin.lastCases ?_ (fun j => hall j) i
              simp [hhead]
            have hsome' : Completeness.allSome results = some fun i => (results i).get (hall' i) :=
              dite_eq_left hall'
            simp only [hsome, hsome', simulateQ_pure, WriterT.run_pure, map_pure, mul_one,
              ← ofAdd_add]
            congr 3
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hhead]
            · simp
          · have hnone : Completeness.allSome (fun i : Fin n => results i.castSucc) = none :=
              dite_eq_right hall
            have hnone' : Completeness.allSome results = none :=
              dite_eq_right (fun hall' => hall fun i => hall' i.castSucc)
            simp only [hnone, hnone', simulateQ_pure, WriterT.run_pure, map_pure, mul_one,
              ← ofAdd_add]

/-- Computations that each return a fixed result at no cost return all results at no cost. -/
theorem fixed_sequenceDep_pure {H : Type} [HonestReads H HashInput] (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) {n : Nat} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp (CostSpec H) (Option (α i)))
    (results : (i : Fin n) → Option (α i))
    (h : ∀ i, simulateQ (fixedCostSource f table) (computation i) = pure (results i)) :
    simulateQ (fixedCostSource f table) (sequenceDep computation) =
      pure (Completeness.allSome results) := by
  have hzero := fixed_sequenceDep f table computation results (fun _ => 0) fun i => by
    rw [h i]
    rfl
  rw [hzero, seqCost_zero]
  rfl

/-- On a fixed answer function, the signer after landing signs at its hash cost times a scale.

The lift costs each hash call and the charge each unit of work that scale. -/
theorem fixed_finishCostSourceWith {H : Type} [HonestReads H HashInput]
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) (scale : ℕ)
    (h : CostsAtScale f table lift charge scale)
    (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) :
    simulateQ (fixedCostSource f table)
        (finishCostSourceWith lift charge parameter data message randomness) =
      WriterT.mk (pure (assembled f parameter data table message randomness,
        Multiplicative.ofAdd (scale * finishHashCost f parameter data message randomness))) := by
  have hlayers : ∀ index, simulateQ (fixedCostSource f table)
      (sequenceDep (α := fun _ => Counter × Encoding)
        (layerCostSearchWith lift charge parameter data index)) =
      WriterT.mk (pure (assembledEncodings f parameter data index,
        Multiplicative.ofAdd (scale * seqCost (layerFound f parameter data index)
          (layerHashCost f parameter data index)))) := fun index => by
    rw [← seqCost_mul]
    exact fixed_sequenceDep f table _ _ _
      (fun lay => fixed_layerCostSearchWith lift charge f table scale h
        parameter data index lay)
  simp only [finishCostSourceWith, simulateQ_bind, h.lift_eq, h.charge_eq, hlayers]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    pure_bind, assembled, finishHashCost, hashCalls_messageDigest,
    assembledEncodings]
  cases hs : Completeness.allSome fun lay : Layer => firstEncoding f parameter lay
      (treeIndexAt (digestIndex (evalWithAnswerFn f
        (messageDigest parameter data.root message randomness :
          OracleComp HashSpec MessageDigest))) lay)
      (leafIndexAt (digestIndex (evalWithAnswerFn f
        (messageDigest parameter data.root message randomness :
          OracleComp HashSpec MessageDigest))) lay)
      (data.keyMessage lay _ _) encodingAttemptLimit 0 with
  | none =>
      simp only [simulateQ_pure, WriterT.run_pure, Option.map_none, map_pure, mul_one]
      simp only [← ofAdd_add, Nat.mul_add, ← Nat.add_assoc]
  | some found =>
      have hvalues : simulateQ (fixedCostSource f table)
          (sequenceFin fun lay : Layer => sequenceFin fun chain =>
            HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput)
              (.chain lay (treeIndexAt (digestIndex (evalWithAnswerFn f
                (messageDigest parameter data.root message randomness :
                  OracleComp HashSpec MessageDigest))) lay)
                (leafIndexAt (digestIndex (evalWithAnswerFn f
                  (messageDigest parameter data.root message randomness :
                    OracleComp HashSpec MessageDigest))) lay)
                chain ((found lay).2 chain))) =
          pure (assembledValues table (digestIndex (evalWithAnswerFn f
            (messageDigest parameter data.root message randomness :
              OracleComp HashSpec MessageDigest))) found) := by
        apply fixedCostSource_sequenceFin_pure
        intro lay
        exact fixedCostSource_sequence_reveal f table _
      simp only [simulateQ_bind, hvalues, fixed_forsCostSource, pure_bind,
        simulateQ_pure, WriterT.run_pure, pure_bind,
        Option.map_some, map_pure, mul_one]
      simp only [← ofAdd_add, Nat.mul_add, ← Nat.add_assoc]

/-- The counted lift and the ticks cost one per hash call and one per unit of work. -/
theorem costsAtScale_counted (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    CostsAtScale (H := Empty) f table (fun c => liftM c) HiddenCost.tick 1 :=
  ⟨fun c => by rw [fixedCostSource_lift_hash, fixedWorldCost_lift_hash, Nat.one_mul],
    fun amount => by rw [fixedCostSource_tick, Nat.one_mul]⟩

theorem fixed_finishCostSource (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message) (randomness : Randomness) :
    simulateQ (fixedCostSource f table) (finishCostSource parameter data message randomness) =
      WriterT.mk (pure (assembled f parameter data table message randomness,
        Multiplicative.ofAdd (finishHashCost f parameter data message randomness))) := by
  rw [finishCostSource, fixed_finishCostSourceWith _ _ f table 1 (costsAtScale_counted f table),
    Nat.one_mul]

/-- The scan of randomizers from a start by a fixed step, with a lift and a charge. -/
noncomputable def signCostSourceLoopWith {H : Type}
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) :
    Nat → Randomness → OracleComp (CostSpec H) (Option Signature)
  | 0, _ => pure none
  | attempts + 1, randomness => do
      let first ← lift (messageDigestCall parameter data.root message randomness firstCall :
        OracleComp HashSpec HashOutput)
      if Landed parameter (blockIndex first) then
        finishCostSourceWith lift charge parameter data message randomness
      else
        signCostSourceLoopWith lift charge parameter data message step attempts
          (randomness + step)

/-- The scan of randomizers from a start by a fixed step, with no fresh randomness. -/
noncomputable def signCostSourceLoop (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) :
    Nat → Randomness → OracleComp CostSpec (Option Signature) :=
  signCostSourceLoopWith (fun c => liftM c) HiddenCost.tick parameter data message step

/-- The step of the walk of `message`. -/
def PublicData.step (data : PublicData) (message : Message) : Randomness :=
  walkStep (data.steps message)

/-- One uniform start, then the scan with the message's step, with a lift and a charge. -/
noncomputable def signCostSourceWith {H : Type}
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)
    (message : Message) : OracleComp (CostSpec H) (Option Signature) := do
  let start ← liftM ($ᵗ Randomness : ProbComp Randomness)
  signCostSourceLoopWith lift charge parameter data message (data.step message) digestAttemptLimit
    start

/-- One uniform start, then the scan with the message's step. -/
noncomputable def signCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) : OracleComp CostSpec (Option Signature) :=
  signCostSourceWith (fun c => liftM c) HiddenCost.tick parameter data message

end SphincsSecurity.Security.GraphView

end

section

/-!
The counted graph signer composed with an adaptive adversary and the verifier.

Cost programs cover the interaction, the rest of the game and the whole game.

They keep the full signing log.

On a fixed answer function, key generation returns the graph key and its fixed hash cost.
-/

open OracleComp OracleSpec
namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph SeedCoupling
attribute [local irreducible] signCostSource Seeded.keygenFromSeed

/-- The adversary's coins pass as free draws, and its hash queries as raw queries. -/
def ordinaryCostSource {H : Type} : QueryImpl OracleWorld (OracleComp (CostSpec H)) where
  toFun
    | .inl request => liftM ((CostSpec H).query (.inl (.inl request)))
    | .inr request => liftM ((CostSpec H).query (.inl (.inr (.inl request))))

/-- A lifted hash computation asks only raw queries. -/
theorem allQueriesSatisfy_liftM_hash {H : Type} (P : (CostSpec H).Domain → Prop)
    (hP : ∀ input, (∀ honest, input ≠ .inr (.inr honest)) → P input) {α : Type}
    (computation : OracleComp HashSpec α) :
    (liftM computation : OracleComp (CostSpec H) α).AllQueriesSatisfy P := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind input next ih =>
      rw [liftM_bind]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2
        (hP _ fun _ heq => by cases heq)) ih

/-- A lifted coin draw asks only free draws. -/
theorem allQueriesSatisfy_liftM_prob {H : Type} (P : (CostSpec H).Domain → Prop)
    (hP : ∀ input, (∀ honest, input ≠ .inr (.inr honest)) → P input) {α : Type}
    (computation : ProbComp α) :
    (liftM computation : OracleComp (CostSpec H) α).AllQueriesSatisfy P := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind input next ih =>
      rw [liftM_bind]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2
        (hP _ fun _ heq => by cases heq)) ih

theorem fixedCostSource_ordinary {H : Type} [HiddenCost.HonestReads H HashInput]
    (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (request : OracleWorld.Domain) :
    simulateQ (fixedCostSource f table) (ordinaryCostSource (H := H) request) =
      fixedWorldCost f request := by
  cases request with
  | inl draw =>
      rw [ordinaryCostSource, simulateQ_spec_query]
      simp [fixedCostSource, fixedWorldCost, QueryImpl.withAddCost_apply, fixedSource,
        fixedHashWorld, HiddenCost.sourceCost]
  | inr input =>
      rw [ordinaryCostSource, simulateQ_spec_query]
      simp [fixedCostSource, fixedWorldCost, QueryImpl.withAddCost_apply, fixedSource, fixedView,
        fixedHashWorld, HiddenCost.sourceCost]
      rfl

/-- The adversary's coins are free draws and its hash queries raw queries; the signer is logged. -/
noncomputable def costInteractionWith {H : Type}
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) :
    QueryImpl (OracleWorld + SigningSpec)
      (WriterT (QueryLog SigningSpec) (OracleComp (CostSpec H))) :=
  (ordinaryCostSource (H := H)).liftTarget
      (WriterT (QueryLog SigningSpec) (OracleComp (CostSpec H))) +
    QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp (CostSpec H)) ⟨sign⟩

/-- The game after key generation, against a signer.

The adversary's and the verifier's hash queries are raw queries. -/
noncomputable def costRestWith {H : Type}
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) (parameter : PublicParameter)
    (data : PublicData) (adversary : Adversary) : OracleComp (CostSpec H) Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteractionWith sign) (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature :
    OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

/-- The game against a signer: key generation's cost as a tick, then the rest of the game. -/
noncomputable def costGameWith {H : Type}
    (sign : Message → OracleComp (CostSpec H) (Option Signature)) (parameter : PublicParameter)
    (data : PublicData) (adversary : Adversary) : OracleComp (CostSpec H) Bool := do
  HiddenCost.tick keygenHashCost
  costRestWith sign parameter data adversary

noncomputable def costInteraction (parameter : PublicParameter) (data : PublicData) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) :=
  costInteractionWith (signCostSource parameter data)

noncomputable def costRest (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) : OracleComp CostSpec Bool :=
  costRestWith (signCostSource parameter data) parameter data adversary

noncomputable def costGame (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) : OracleComp CostSpec Bool :=
  costGameWith (signCostSource parameter data) parameter data adversary

theorem fixedWorldCost_keygen_graph (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (hdata : DataCorrect f parameter seed data)
    (prf : HashOutput)
    (hparameter :
      evalWithAnswerFn f (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter)
    (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf) :
    simulateQ (fixedWorldCost f) (liftM (Seeded.keygenFromSeed seed) :
      OracleComp OracleWorld (PublicKey × Seeded.SecretKey)) =
      WriterT.mk (pure ((⟨data.root, parameter⟩, ⟨seed, prf, parameter, data.root⟩),
        Multiplicative.ofAdd keygenHashCost)) := by
  rw [fixedWorldCost_lift_hash, hashCalls_keygenFromSeed]
  simp only [Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    hparameter, hprf, ← hdata.root]

end SphincsSecurity.Security.GraphView

end
