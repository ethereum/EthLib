module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.AdversaryCount
public import EthLib.Cryptography.Proofs.HashSig.CachedReads
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestGame

/-!
# Seed elimination at the adversary's own count

The deterministic signer reads its hashes honestly.

Its game is the game at the adversary's count.

It never reads an input that names `SK.seed` or `SK.prf`, since those inputs have other lengths.

So the SUF-CMA advantage is a seed-free honest bound plus `2 (keygenHashCost + q + V) / 2^256`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (counted countHashQueries simulate_withCost simulateQ_writer_swap
  allQueriesSatisfy_sequenceFin allQueriesSatisfy_map)

namespace SphincsSecurity.Security.AdvCount

variable [Params]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView Internalize Det HiddenCost
  Stop DetValue Reduce
open HiddenCost (HonestInput)

attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  digestAttemptLimit

/-! ### The deterministic signer with honest reads -/

/-- The deterministic signer with honest reads: it reads the start and the step from the table.

It then scans with honest reads, and charges nothing. -/
noncomputable def honestSignCostDet (parameter : PublicParameter) (data : PublicData)
    (rnd : RTable) : Message → OracleComp HonestCostSpec (Option Signature) :=
  signCostDetWith liftHonest (fun _ => pure ()) parameter data rnd

/-- The deterministic game with honest reads.

Key generation's tick and the adversary's and verifier's hash queries are charged. -/
noncomputable def honestCostGameDet (parameter : PublicParameter) (data : PublicData)
    (rnd : RTable) (adversary : Adversary) : OracleComp HonestCostSpec Bool :=
  costGameWith (honestSignCostDet parameter data rnd) parameter data adversary

/-- On a fixed answer function, the deterministic signer with honest reads signs at no cost.

The table must hold the answers at the randomizer-derivation inputs. -/
theorem fixed_honestSignCostDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (message : Message) :
    simulateQ (fixedCostSource f table) (honestSignCostDet parameter data rnd message) =
      pure (evalWithAnswerFn f (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
        OracleComp HashSpec (Option Signature))) := by
  rw [honestSignCostDet, fixed_signCostDetWith _ _ f table 0 (costsAtScale_honest f table) parameter
    seed data hdata htable prf rnd hrnd, Nat.zero_mul]
  rfl

/-! ### The game with honest reads has the law of the game at the adversary's count -/

/-- Query by query, the game at the adversary's count answers as the honest cost program. -/
theorem interaction_query (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (t : AdvSpec.Domain) :
    ((QueryImpl.withAddCost
        ((fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩))
        (fun t => if IsAdversaryHash t then 1 else 0)) t).run.run =
      (fun r => ((r.1.1, r.2), r.1.2)) <$>
        (((fixedCostSource f table).writerTMapBase
          (costInteractionWith (honestSignCostDet parameter data rnd))) t).run.run := by
  have hA : ∀ request : OracleWorld.Domain,
      (fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩)
          (.inl request) =
        (liftM (fixedHashWorld f request) : WriterT (QueryLog SigningSpec) ProbComp _) := by
    intro request
    apply WriterT.ext
    change simulateQ (fixedHashWorld f) ((liftM (liftM (OracleWorld.query request) :
      OracleComp OracleWorld _) :
        WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run) = _
    rw [WriterT.run_liftM, simulateQ_map, simulateQ_spec_query, WriterT.run_liftM]
    rfl
  have hB : ∀ request : OracleWorld.Domain,
      (fixedCostSource f table).writerTMapBase
          (costInteractionWith (honestSignCostDet parameter data rnd)) (.inl request) =
        (liftM (fixedWorldCost f request) :
          WriterT (QueryLog SigningSpec) (AddWriterT Nat ProbComp) _) := by
    intro request
    change ((fixedCostSource f table).writerTMapBase
      ((ordinaryCostSource (H := HonestInput HashInput)).liftTarget
        (WriterT (QueryLog SigningSpec) (OracleComp HonestCostSpec)))) request = _
    rw [map_lift_query, fixedCostSource_ordinary]
  rcases t with (draw | bytes) | message
  · simp only [QueryImpl.withAddCost_apply, hA, hB]
    simp [fixedWorldCost, fixedHashWorld, QueryImpl.withAddCost_apply, WriterT.run_liftM,
      AddWriterT.addTell, EthLib.Cryptography.SufCma.hashCost, SignatureAlg.IsHashQuery]
  · simp only [QueryImpl.withAddCost_apply, hA, hB]
    simp [fixedWorldCost, fixedHashWorld, QueryImpl.withAddCost_apply, WriterT.run_liftM,
      AddWriterT.addTell, EthLib.Cryptography.SufCma.hashCost, SignatureAlg.IsHashQuery]
  · have hA' : (fixedHashWorld f).writerTMapBase (gameImplDet ⟨seed, prf, parameter, data.root⟩)
        (.inr message) = ((fixedHashWorld f).writerTMapBase
          (signingOracle ⟨seed, prf, parameter, data.root⟩)) message := rfl
    have hB' : (fixedCostSource f table).writerTMapBase
          (costInteractionWith (honestSignCostDet parameter data rnd)) (.inr message) =
        ((fixedCostSource f table).writerTMapBase (QueryImpl.withLogging (spec := SigningSpec)
          (m := OracleComp HonestCostSpec) (honestSignCostDet parameter data rnd))) message := rfl
    simp only [QueryImpl.withAddCost_apply, hA', hB']
    rw [signingOracle, map_logging_query, map_logging_query]
    simp only [fixed_honestSignCostDet f parameter seed data table hdata htable prf rnd hrnd,
      fixedHashWorld_lift_hash]
    simp [WriterT.run_liftM, AddWriterT.addTell, SignatureAlg.IsHashQuery]

/-- On a fixed answer function, the verification returns its win and count at once. -/
theorem fixedHashWorld_verifyAdv (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (output : (Forgery × Nat) × QueryLog SigningSpec) :
    simulateQ (fixedHashWorld f) (verifyAdv pk output) =
      pure (decide (SigningTranscript.Valid output.2 ∧
          ¬SigningTranscript.Contains output.2 output.1.1) &&
          evalWithAnswerFn f (Concrete.verify pk output.1.1.message output.1.1.signature :
            OracleComp HashSpec Bool),
        keygenHashCost + output.1.2 + hashCalls f (Concrete.verify pk output.1.1.message
          output.1.1.signature : OracleComp HashSpec Bool)) := by
  rw [verifyAdv, simulateQ_map, Assembly.fixedHashWorld_countHashQueries,
    fixedWorldCost_lift_hash, WriterT.run_mk]
  rfl

/-- On a fixed answer function, the counted adversary's run is the honest interaction's. -/
theorem fixedHashWorld_leftProgD_counted (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (M : OracleComp AdvSpec Forgery) :
    simulateQ (fixedHashWorld f)
        (leftProgD ⟨seed, prf, parameter, data.root⟩ (counted IsAdversaryHash M)) =
      (fun r => ((r.1.1, r.2), r.1.2)) <$>
        (simulateQ ((fixedCostSource f table).writerTMapBase
          (costInteractionWith (honestSignCostDet parameter data rnd))) M).run.run := by
  rw [leftProgD, QueryImpl.simulateQ_writerTMapBase_run, simulate_withCost]
  exact simulateQ_writer_swap _ _
    (interaction_query f parameter seed data table hdata htable prf rnd hrnd) M

/-- On a fixed answer function, the game with honest reads is the game at the adversary's count.

Its cost is that game's count. -/
theorem honestCostGameDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f
      (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter)
    (prf : HashOutput)
    (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable) (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    (simulateQ (fixedCostSource f table) (honestCostGameDet parameter data rnd adversary)).run =
      simulateQ (fixedHashWorld f) (gameAfterSeedAdv adversary seed) := by
  have hkeys : simulateQ (fixedHashWorld f) (liftM (Seeded.keygenFromSeed seed) :
      OracleComp OracleWorld (PublicKey × Seeded.SecretKey)) =
      pure ((⟨data.root, parameter⟩, ⟨seed, prf, parameter, data.root⟩) :
        PublicKey × Seeded.SecretKey) := by
    rw [fixedHashWorld_lift_hash]
    simp only [Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hparameter,
      hprf, ← hdata.root]
  rw [gameAfterSeedAdv, simulateQ_bind, hkeys, pure_bind, simulateQ_bind,
    fixedHashWorld_leftProgD_counted f parameter seed data table hdata htable prf rnd hrnd]
  simp only [fixedHashWorld_verifyAdv, honestCostGameDet, costGameWith, costRestWith,
    simulateQ_bind, simulateQ_pure, fixedCostSource_tick, QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_lift_hash, fixedWorldCost_lift_hash, WriterT.run_bind, WriterT.run_mk,
    AddWriterT.run_addTell]
  simp only [pure_bind, map_bind]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  erw [bind_assoc]
  refine bind_congr fun x => ?_
  simp only [WriterT.run_pure, pure_bind, Function.comp_apply]
  erw [pure_bind]
  congr 2
  generalize hashCalls f (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) x.1.1.message
    x.1.1.signature : OracleComp HashSpec Bool) = h
  generalize x.2 = w
  change keygenHashCost + (Multiplicative.toAdd w + (h + 0)) =
    keygenHashCost + Multiplicative.toAdd w + h
  omega

/-! ### The honest reads name neither `SK.seed` nor `SK.prf` -/

/-- Through honest reads, a hash computation reads honestly only the inputs it queries. -/
theorem allQueriesSatisfy_liftHonest (good : HashInput → Prop) {α : Type}
    {computation : OracleComp HashSpec α} (h : computation.AllQueriesSatisfy good) :
    (liftHonest computation).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) → good honest.input := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind input next ih =>
      obtain ⟨hin, hnext⟩ := (allQueriesSatisfy_query_bind_iff input next good).1 h
      rw [liftHonest_query_bind, HiddenCost.honestRead]
      exact (allQueriesSatisfy_query_bind_iff _ _ _).2
        ⟨fun honest heq => by cases heq; exact hin, fun value => ih value (hnext value)⟩

/-- A trial of a key's counter search on its public message has 68 bytes. -/
theorem encodeInput_keyMessage_length (parameter : PublicParameter) (data : PublicData)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (start : Nat) :
    (encodeInput parameter lay tree leaf (data.keyMessage lay tree leaf) start).length = 68 := by
  rw [encodeInput, tweakableHashInput_length, List.length_append,
    EthLib.Base.ByteOrder.length_toList_toBE]
  unfold PublicData.keyMessage
  split <;> rw [rootPayload_length]

/-- The honest reads of the signing attempts of the honest signer have 68 or 84 bytes. -/
theorem allQueriesSatisfy_honestSignCostSourceLoop (parameter : PublicParameter)
    (data : PublicData) (message : Message) (step : Randomness) (attempts : ℕ)
    (randomness : Randomness) :
    (honestSignCostSourceLoop parameter data message step attempts randomness).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) →
        honest.input.length = 68 ∨ honest.input.length = 84 := by
  set P : HonestCostSpec.Domain → Prop := fun input => ∀ honest, input = .inr (.inr honest) →
    honest.input.length = 68 ∨ honest.input.length = 84
  have hcall : ∀ randomness call, (liftHonest (messageDigestCall parameter data.root message
      randomness call : OracleComp HashSpec HashOutput)).AllQueriesSatisfy P := fun _ _ =>
    allQueriesSatisfy_liftHonest (fun input => input.length = 68 ∨ input.length = 84)
      ((allQueriesSatisfy_query_iff _ _).2 (Or.inr (messageDigestInput_length _ _ _ _ _)))
  have hfinish : ∀ randomness, (finishCostSourceWith liftHonest (fun _ => pure ()) parameter data
      message randomness).AllQueriesSatisfy P := by
    intro randomness
    rw [finishCostSourceWith]
    have hdigest : (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest).AllQueriesSatisfy
          fun input => input.length = 68 ∨ input.length = 84 := by
      rw [messageDigest]
      exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun call =>
        (allQueriesSatisfy_query_iff _ _).2 (Or.inr (messageDigestInput_length _ _ _ _ _)))
          fun _ => allQueriesSatisfy_pure _ _
    refine allQueriesSatisfy_bind (allQueriesSatisfy_liftHonest _ hdigest) fun digest => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (Concrete.allQueriesSatisfy_sequenceDep _ _ fun lay => ?_)
      fun found => ?_
    · rw [layerCostSearchWith]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_liftHonest _
        (ReferenceChoice.allQueriesSatisfy_search parameter lay _ _ _
          (fun input => input.length = 68 ∨ input.length = 84)
          (fun start => Or.inl (encodeInput_keyMessage_length _ _ _ _ _ _)) _ _)) fun result => ?_
      cases result with
      | none => exact allQueriesSatisfy_pure _ _
      | some pair =>
          exact allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ =>
            allQueriesSatisfy_pure _ _
    cases found with
    | none => exact allQueriesSatisfy_pure _ _
    | some found =>
        have hreveal : ∀ coordinate, (HiddenCost.reveal (H := HonestInput HashInput)
            (D := HashInput) (R := HashOutput) coordinate).AllQueriesSatisfy P :=
          fun _ => (allQueriesSatisfy_query_iff _ _).2 fun _ heq => by cases heq
        refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun lay =>
          allQueriesSatisfy_sequenceFin _ _ fun chain => hreveal _) fun values => ?_
        refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun κ => ?_)
          fun _ => allQueriesSatisfy_pure _ _
        rw [treeCostSource]
        exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun _ => hreveal _)
          fun _ => allQueriesSatisfy_pure _ _
  rw [honestSignCostSourceLoop]
  induction attempts generalizing randomness with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ attempts ih =>
      rw [signCostSourceLoopWith]
      refine allQueriesSatisfy_bind (hcall randomness firstCall) fun first => ?_
      split
      · exact hfinish randomness
      · exact ih (randomness + step)

/-- The honest reads of the deterministic signer have 68 or 84 bytes. -/
theorem allQueriesSatisfy_honestSignCostDet (parameter : PublicParameter) (data : PublicData)
    (rnd : RTable) (message : Message) :
    (honestSignCostDet parameter data rnd message).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) →
        honest.input.length = 68 ∨ honest.input.length = 84 := by
  rw [honestSignCostDet, signCostDetWith]
  exact allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ =>
    allQueriesSatisfy_honestSignCostSourceLoop parameter data message _ _ _

/-- The honest reads of the honest signer have 68 or 84 bytes. -/
theorem allQueriesSatisfy_honestSignCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) :
    (honestSignCostSource parameter data message).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) →
        honest.input.length = 68 ∨ honest.input.length = 84 := by
  rw [honestSignCostSource, signCostSourceWith]
  -- The start is a coin draw, which reads nothing honestly.
  exact allQueriesSatisfy_bind (GraphView.allQueriesSatisfy_liftM_prob _
    (fun _ hinput honest heq => absurd heq (hinput honest)) _) fun start =>
    allQueriesSatisfy_honestSignCostSourceLoop parameter data message _ _ start

/-- A game reads honestly only what its signer reads honestly. -/
theorem allQueriesSatisfy_costGameWith {H : Type} (P : (CostSpec H).Domain → Prop)
    (hP : ∀ input, (∀ honest, input ≠ .inr (.inr honest)) → P input)
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : ∀ message, (sign message).AllQueriesSatisfy P) (parameter : PublicParameter)
    (data : PublicData) (adversary : Adversary) :
    (costGameWith sign parameter data adversary).AllQueriesSatisfy P := by
  have hinteraction : ∀ {β : Type} (M : OracleComp AdvSpec β),
      (simulateQ (costInteractionWith sign) M).run.AllQueriesSatisfy P := by
    intro β M
    induction M using OracleComp.inductionOn with
    | pure value => simp
    | query_bind input next ih =>
        rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
        refine allQueriesSatisfy_bind ?_ fun result => ?_
        · rcases input with (draw | bytes) | message
          · exact (allQueriesSatisfy_map _).2 ((allQueriesSatisfy_query_iff _ _).2
              (hP _ fun _ heq => by cases heq))
          · exact (allQueriesSatisfy_map _).2 ((allQueriesSatisfy_query_iff _ _).2
              (hP _ fun _ heq => by cases heq))
          · change (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp (CostSpec H))
              sign message).run.AllQueriesSatisfy P
            rw [QueryImpl.run_withLogging_apply]
            exact allQueriesSatisfy_bind (hsign message) fun _ => allQueriesSatisfy_pure _ _
        · exact (allQueriesSatisfy_map _).2 (ih result.1)
  rw [costGameWith, costRestWith]
  refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2
    (hP _ fun _ heq => by cases heq)) fun _ => ?_
  refine allQueriesSatisfy_bind (hinteraction _) fun result => ?_
  exact allQueriesSatisfy_bind (allQueriesSatisfy_liftM_hash P hP _) fun _ =>
    allQueriesSatisfy_pure _ _

/-- An input that names `SK.seed` or `SK.prf` has 44, 80 or 93 bytes. -/
theorem marked_length {seed : MasterSeed} {prf : HashOutput} {input : HashInput}
    (h : Marked seed prf input) : input.length = 44 ∨ input.length = 80 ∨ input.length = 93 := by
  rcases h with (⟨parameter, domain, rfl⟩ | ⟨domain, rfl⟩) | ⟨parameter, message, rfl⟩
  · exact Or.inr (Or.inl (keygenHashInput_length _ _ _))
  · exact Or.inl (keySeedInput_length _ _)
  · exact Or.inr (Or.inr (randomizerHashInput_length _ _ _))

/-- The deterministic game with honest reads reads no input that names `SK.seed` or `SK.prf`. -/
theorem allQueriesSatisfy_honestCostGameDet (seed : MasterSeed) (prf : HashOutput)
    (parameter : PublicParameter) (data : PublicData) (rnd : RTable) (adversary : Adversary) :
    (honestCostGameDet parameter data rnd adversary).AllQueriesSatisfy
      (HonestAvoids (Marked seed prf)) := by
  refine allQueriesSatisfy_costGameWith _ (fun input hinput => ?_) _ (fun message =>
    (allQueriesSatisfy_honestSignCostDet parameter data rnd message).mono
      fun input h => ?_) parameter data adversary
  · rcases input with _ | (_ | honest)
    · trivial
    · trivial
    · exact absurd rfl (hinput honest)
  · rcases input with _ | (_ | honest)
    · trivial
    · trivial
    · intro hmarked
      rcases h honest rfl with hl | hl <;> rcases marked_length hmarked with hm | hm | hm <;>
        simp only [HiddenCost.HonestReads.toInput] at hm <;> omega

/-! ### Seed elimination -/

/-- The honest lift and the empty charge are deterministic on a fixed answer function. -/
theorem deterministic_honest (g : HashInput → HashOutput) (c : HiddenGraph.Table) :
    Deterministic g c liftHonest (fun _ => pure ()) :=
  deterministic_of_costsAtScale g c (costsAtScale_honest g c)

open SeedModel Graph Assembly Eager in
noncomputable local instance seedLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

open SeedModel Graph Assembly Eager in
/-- Every sample of the internalized game at the adversary's count is its honest cost game. -/
theorem sample_honestCostGameDet (adversary : Adversary) (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    simulateQ (fixedRom (extend (preparedCache material seed answers)
          (plant (prf material) (SeedModel.parameter material) table rnd)))
        (gameAfterSeedAdv adversary seed) =
      (simulateQ (GraphView.fixedCostSource
          (sampleFn material seed answers
            (plant (prf material) (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed answers
              (plant (prf material) (SeedModel.parameter material) table rnd)))
        (honestCostGameDet (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run := by
  set table' := plant (prf material) (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed answers) table') =
      sampleFn material seed answers table' from rfl,
    evalDist_fixedRom_eq_fixedHashWorld,
    honestCostGameDet_correct (sampleFn material seed answers table') (SeedModel.parameter material)
      seed (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed answers table')
        (sample_boundary material seed answers table') _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed answers table'))
      (sample_parameter material seed answers table') (prf material)
      (eval_prf_prepared _ seed material (sample_agreement material seed answers table')) rnd
      (fun message => sampleFn_randomizer material seed answers table rnd message)]

/-- Seed elimination at the adversary's count: a seed-free honest bound, plus `2 budget / 2^256`.

Assume a bound `B` on the honest game of the internalized memoizing adversary, for all steps.

The budget covers key generation, the adversary and the verifier. -/
theorem budgetedWinAdv_le_seedFree (adversary : Adversary) (budget : Nat) (B : ℝ≥0∞)
    (hB : ∀ steps, Pr{let x ← seedFreeExperimentWith honestSignCostSource
                        (internalize (Memo.memoAdv adversary)) budget steps}[Win x] ≤ B) :
    Pr{let result ← experimentAdv (internalize adversary)}[result.1 = true ∧
        result.2 ≤ budget] ≤
      B + 2 * (budget / (2 : ℝ≥0∞) ^ 256) :=
  budgetedWin_le_seedFree (H := HonestInput HashInput) liftHonest (fun _ => pure ()) adversary _
    (fun seed => gameAfterSeedAdv (internalize adversary) seed)
    (evalDist_experimentAdv_fixed adversary)
    (fun material seed answers table rnd =>
      sample_honestCostGameDet (internalize adversary) material seed answers table rnd)
    (fun seed prf parameter data rnd =>
      allQueriesSatisfy_honestCostGameDet seed prf parameter data rnd (internalize adversary))
    deterministic_honest (fun g c => chargeLowers_pure g c) budget B hB

/-- The SUF-CMA advantage at the adversary's count: `B` plus `2 n / 2^256`.

Here `n = keygenHashCost + q + V`, the adversary makes at most `q` hash calls and the verifier `V`.

Assume a bound `B` on the seed-free honest game of the internalized memoizing adversary at `n`. -/
theorem forgeAdvantage_le_seedFree (adversary : Adversary) (q V : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V)
    (B : ℝ≥0∞)
    (hB : ∀ steps, Pr{let x ← seedFreeExperimentWith honestSignCostSource
                        (internalize (Memo.memoAdv adversary)) (keygenHashCost + q + V)
                        steps}[Win x] ≤ B) :
    forgeAdvantage adversary ≤
      B + 2 * ((keygenHashCost + q + V : Nat) / (2 : ℝ≥0∞) ^ 256) := by
  rw [← forgeAdvantage_internalize, ← winAdv_eq]
  calc
    _ = Pr{let result ← experimentAdv (internalize adversary)}[result.1 = true ∧
          result.2 ≤ keygenHashCost + q + V] :=
      prEvent_congr_of_support _ _ _ fun result hresult =>
        ⟨fun h => ⟨h, experimentAdv_count_le _ q V (isQueryBoundP_internalize adversary q hq) hV
          result hresult⟩, And.left⟩
    _ ≤ _ := budgetedWinAdv_le_seedFree adversary _ B hB

end SphincsSecurity.Security.AdvCount
