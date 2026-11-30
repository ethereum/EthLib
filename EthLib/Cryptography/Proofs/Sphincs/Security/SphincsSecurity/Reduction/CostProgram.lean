module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.InternalizeGame

/-!
# The cost program of the deterministic game

A table `rnd` gives, for each message, the full hash output of its randomizer derivation.

Its low half is the start `R0` of the scan, and its high half gives the step.

The cost program charges the derivation as a tick of one hash call.

If `rnd` holds the answers at the PRF key's randomizer inputs, the cost program matches the game.

It then returns the same output and the same hash cost.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.Det

variable [Params]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView

set_option maxRecDepth 10000

/-- The outputs of the randomizer derivation, by message. -/
abbrev RTable := Message → HashOutput

/-- One half of each output of the randomizer derivation, by message. -/
abbrev LTable := Message → Randomness

/-- The hash output whose low half is `low` and whose high half is `high`. -/
def joinHalves (low high : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (high.toNat * 2 ^ digestBits + low.toNat)

omit [Params] in
theorem joinHalves_toNat (low high : Digest) :
    (joinHalves low high).toNat = high.toNat * 2 ^ 128 + low.toNat := by
  have hl : low.toNat < 2 ^ 128 := low.isLt
  have hh : high.toNat < 2 ^ 128 := high.isLt
  rw [joinHalves, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [hashOutputBits, digestBits]; omega)

omit [Params] in
theorem truncateHash_joinHalves (low high : Digest) : truncateHash (joinHalves low high) = low := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateHash, BitVec.extractLsb'_toNat, joinHalves_toNat, Nat.shiftRight_zero]
  show (high.toNat * 2 ^ 128 + low.toNat) % 2 ^ 128 = low.toNat
  have hl : low.toNat < 2 ^ 128 := low.isLt
  omega

omit [Params] in
theorem upperHash_joinHalves (low high : Digest) : upperHash (joinHalves low high) = high := by
  apply BitVec.eq_of_toNat_eq
  rw [upperHash, BitVec.extractLsb'_toNat, joinHalves_toNat, Nat.shiftRight_eq_div_pow]
  show (high.toNat * 2 ^ 128 + low.toNat) / 2 ^ 128 % 2 ^ 128 = high.toNat
  have hl : low.toNat < 2 ^ 128 := low.isLt
  have hh : high.toNat < 2 ^ 128 := high.isLt
  omega

omit [Params] in
theorem joinHalves_truncate (x : HashOutput) : joinHalves (truncateHash x) (upperHash x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, truncateHash, upperHash, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 2 ^ 256 := x.isLt
  show x.toNat / 2 ^ 128 % 2 ^ 128 * 2 ^ 128 + x.toNat % 2 ^ 128 = x.toNat
  omega

/-- The randomizer table with base randomizers `lows` and step halves `highs`. -/
def joinTable (lows highs : LTable) : RTable := fun message =>
  joinHalves (lows message) (highs message)

omit [Params] in
theorem joinTable_bijective :
    Function.Bijective (fun pair : LTable × LTable => joinTable pair.1 pair.2) := by
  refine ⟨fun a b h => ?_,
    fun rnd => ⟨(fun m => truncateHash (rnd m), fun m => upperHash (rnd m)), ?_⟩⟩
  · have hl : ∀ m, a.1 m = b.1 m := fun m => by
      have := congrArg (fun t : RTable => truncateHash (t m)) h
      simpa only [joinTable, truncateHash_joinHalves] using this
    have hh : ∀ m, a.2 m = b.2 m := fun m => by
      have := congrArg (fun t : RTable => upperHash (t m)) h
      simpa only [joinTable, upperHash_joinHalves] using this
    exact Prod.ext (funext hl) (funext hh)
  · funext m
    exact joinHalves_truncate (rnd m)

omit [Params] in
theorem joinTable_update (lows highs : LTable) (message : Message) (low : Randomness) :
    joinTable (Function.update lows message low) highs =
      Function.update (joinTable lows highs) message (joinHalves low (highs message)) := by
  funext m
  by_cases h : m = message
  · subst h
    simp [joinTable]
  · simp [joinTable, Function.update_of_ne h]

/-- The deterministic signer in the graph view, with a lift of hash computations and a charge.

It charges one unit for the derivation, reads the start and the step from the table, then scans. -/
noncomputable def signCostDetWith {H : Type}
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (parameter : PublicParameter) (data : PublicData)
    (rnd : RTable) (message : Message) : OracleComp (CostSpec H) (Option Signature) := do
  charge 1
  signCostSourceLoopWith lift charge parameter data message (walkStep (upperHash (rnd message)))
    digestAttemptLimit (truncateHash (rnd message))

/-- The deterministic signer in the graph view.

It charges one derivation call, reads the start and the step from the table, then scans. -/
noncomputable def signCostDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (message : Message) : OracleComp CostSpec (Option Signature) :=
  signCostDetWith (fun c => liftM c) HiddenCost.tick parameter data rnd message

/-- The deterministic game: key generation's tick, then the adversary against the counted signer. -/
noncomputable def costGameDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool :=
  costGameWith (signCostDet parameter data rnd) parameter data adversary

/-- The deterministic signer from a scan of `attempts` trials starting at `start`. -/
def seededFrom (sk : Seeded.SecretKey) (message : Message) (step : Randomness) (attempts : Nat)
    (start : Randomness) : OracleComp HashSpec (Option Signature) := do
  let some (randomness, _) ← Seeded.signDigestLoop sk message step attempts start | return none
  Seeded.finishSign sk message randomness

omit [Params] in
theorem eval_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    evalWithAnswerFn f (deriveRandomizer prf parameter message :
      OracleComp HashSpec (Randomness × Randomness)) =
      (truncateHash (f (randomizerHashInput prf parameter message)),
        walkStep (upperHash (f (randomizerHashInput prf parameter message)))) := by
  simp only [deriveRandomizer, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

omit [Params] in
theorem hashCalls_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    hashCalls f (deriveRandomizer prf parameter message :
      OracleComp HashSpec (Randomness × Randomness)) = 1 := by
  simp only [deriveRandomizer, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure]

theorem eval_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn f (Seeded.signAttempt sk message randomness :
      OracleComp HashSpec (Option Index)) =
      if Landed sk.parameter (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall :
            OracleComp HashSpec HashOutput)))
      then some (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall :
            OracleComp HashSpec HashOutput)))
      else none := by
  simp only [Seeded.signAttempt, evalWithAnswerFn_bind]
  split <;> rfl

/-- From any start, the graph-view scan returns the seeded scan's signature.

It costs the seeded scan's hash calls times a scale, when the lift and charge cost that scale. -/
theorem fixed_signCostSourceLoopWith {H : Type} [HiddenCost.HonestReads H HashInput]
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) (scale : ℕ)
    (h : CostsAtScale f table lift charge scale)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (message : Message) (step : Randomness) (attempts : Nat)
    (start : Randomness) :
    simulateQ (fixedCostSource f table)
        (signCostSourceLoopWith lift charge parameter data message step attempts start) =
      WriterT.mk (pure (evalWithAnswerFn f
          (seededFrom ⟨seed, prf, parameter, data.root⟩ message step attempts start),
        Multiplicative.ofAdd (scale * hashCalls f
          (seededFrom ⟨seed, prf, parameter, data.root⟩ message step attempts start)))) := by
  induction attempts generalizing start with
  | zero =>
      simp only [signCostSourceLoopWith, seededFrom, Seeded.signDigestLoop, pure_bind,
        simulateQ_pure, evalWithAnswerFn_pure, hashCalls_pure, Nat.mul_zero]
      rfl
  | succ attempts ih =>
      have hX : seededFrom ⟨seed, prf, parameter, data.root⟩ message step (attempts + 1) start =
          (Seeded.signAttempt ⟨seed, prf, parameter, data.root⟩ message start :
              OracleComp HashSpec (Option Index)) >>= fun result =>
                match result with
                | some _ => Seeded.finishSign ⟨seed, prf, parameter, data.root⟩ message start
                | none =>
                  seededFrom ⟨seed, prf, parameter, data.root⟩ message step attempts
                    (start + step) := by
        simp only [seededFrom, Seeded.signDigestLoop, bind_assoc]
        refine bind_congr fun result => ?_
        cases result <;> simp
      rw [hX, signCostSourceLoopWith]
      simp only [simulateQ_bind, h.lift_eq]
      simp only [evalWithAnswerFn_bind, hashCalls_bind, hashCalls_signAttempt, eval_signAttempt,
        hashCalls_messageDigestCall]
      by_cases hland : Landed parameter (blockIndex (evalWithAnswerFn f
        (messageDigestCall parameter data.root message start firstCall :
          OracleComp HashSpec HashOutput)))
      · have hland' : Landed parameter (digestIndex (evalWithAnswerFn f
            (messageDigest parameter data.root message start :
              OracleComp HashSpec MessageDigest))) :=
          landed_full _ _
        apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, pure_bind]
        simp only [hland, ↓reduceIte,
          fixed_finishCostSourceWith lift charge f table scale h parameter data message
            start,
          eval_finishSign_assembled f parameter seed data table hdata htable prf message start
            hland',
          hashCalls_finishSign_exact f parameter seed prf data hdata message start hland',
          WriterT.run_mk, map_pure, ← ofAdd_add, Nat.mul_add, Nat.mul_one]
      · apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, pure_bind]
        simp only [hland, ↓reduceIte, ih, WriterT.run_mk, map_pure, ← ofAdd_add, Nat.mul_add,
          Nat.mul_one]

/-- The graph-view signer with a lift and a charge returns the deterministic signer's signature.

It costs the signer's hash calls times a scale, when the lift and the charge cost that scale.

The table must hold the answers at the randomizer-derivation inputs. -/
theorem fixed_signCostDetWith {H : Type} [HiddenCost.HonestReads H HashInput]
    (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
    (charge : ℕ → OracleComp (CostSpec H) Unit) (f : QueryImpl HashSpec Id)
    (table : HiddenGraph.Table) (scale : ℕ)
    (h : CostsAtScale f table lift charge scale)
    (parameter : PublicParameter) (seed : MasterSeed) (data : PublicData)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (message : Message) :
    simulateQ (fixedCostSource f table) (signCostDetWith lift charge parameter data rnd message) =
      WriterT.mk (pure (evalWithAnswerFn f (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
          OracleComp HashSpec (Option Signature)),
        Multiplicative.ofAdd (scale * hashCalls f (Seeded.sign ⟨seed, prf, parameter, data.root⟩
          message : OracleComp HashSpec (Option Signature))))) := by
  have hX : (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
      OracleComp HashSpec (Option Signature)) =
      (deriveRandomizer prf parameter message :
        OracleComp HashSpec (Randomness × Randomness)) >>= fun walk =>
        seededFrom ⟨seed, prf, parameter, data.root⟩ message walk.2 digestAttemptLimit walk.1 := by
    rw [seededSign_eq]
    rfl
  rw [hX, signCostDetWith]
  simp only [simulateQ_bind, h.charge_eq,
    fixed_signCostSourceLoopWith lift charge f table scale h parameter seed data hdata htable prf,
    evalWithAnswerFn_bind, hashCalls_bind, eval_deriveRandomizer, hashCalls_deriveRandomizer, hrnd]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    pure_bind, map_pure, ← ofAdd_add, Nat.mul_add, Nat.mul_one]

/-- The graph-view signer returns the same output and cost as the deterministic signer. -/
theorem signCostDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (message : Message) :
    simulateQ (fixedCostSource f table) (signCostDet parameter data rnd message) =
      simulateQ (fixedWorldCost f) (liftM (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) := by
  rw [signCostDet, fixed_signCostDetWith _ _ f table 1 (costsAtScale_counted f table) parameter seed
    data hdata htable prf rnd hrnd, fixedWorldCost_lift_hash, Nat.one_mul]

theorem fixedCostSource_interactionDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message) :
    (fixedCostSource f table).writerTMapBase
        (costInteractionWith (signCostDet parameter data rnd)) =
      (fixedWorldCost f).writerTMapBase
        (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle ⟨seed, prf, parameter, data.root⟩) := by
  funext request
  cases request with
  | inl request =>
      change ((fixedCostSource f table).writerTMapBase
        ((ordinaryCostSource (H := Empty)).liftTarget
          (WriterT (QueryLog SigningSpec) (OracleComp CostSpec))))
          request = _
      rw [map_lift_query, fixedCostSource_ordinary]
      apply WriterT.ext
      change (fun value => (value, (∅ : QueryLog SigningSpec))) <$> fixedWorldCost f request =
        simulateQ (fixedWorldCost f) ((fun value => (value, (∅ : QueryLog SigningSpec))) <$>
          (liftM (OracleWorld.query request) : OracleComp OracleWorld _))
      rw [simulateQ_map, simulateQ_spec_query]
  | inr message =>
      change ((fixedCostSource f table).writerTMapBase
        (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
          (fun message => signCostDet parameter data rnd message))) message =
        ((fixedWorldCost f).writerTMapBase (signingOracle ⟨seed, prf, parameter, data.root⟩))
          message
      rw [signingOracle, map_logging_query, map_logging_query]
      have hsign : (fun message => simulateQ (fixedCostSource f table)
          (signCostDet parameter data rnd message)) =
          (fun message => simulateQ (fixedWorldCost f)
            (liftM (Seeded.sign ⟨seed, prf, parameter, data.root⟩ message :
              OracleComp HashSpec (Option Signature)) :
                OracleComp OracleWorld (Option Signature))) := by
        funext message
        exact signCostDet_correct f parameter seed data table hdata htable prf rnd hrnd message
      exact congrArg (fun impl : QueryImpl SigningSpec (AddWriterT Nat ProbComp) =>
        impl.withLogging message) hsign

theorem fixedCostSource_restDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table)
        (costRestWith (signCostDet parameter data rnd) parameter data adversary) =
      simulateQ (fixedWorldCost f) (do
        let pk : PublicKey := ⟨data.root, parameter⟩
        let (forgery, log) ← (simulateQ (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle ⟨seed, prf, parameter, data.root⟩) (adversary.main pk)).run
        let verified ← liftM (Concrete.verify pk forgery.message forgery.signature :
          OracleComp HashSpec Bool)
        return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) &&
          verified) := by
  simp only [costRestWith, simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_interactionDet f parameter seed data table hdata htable prf rnd hrnd,
    fixedCostSource_lift_hash]

/-- On a fixed answer function, the cost game returns the same output and cost as the game. -/
theorem costGameDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f
      (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter)
    (prf : HashOutput)
    (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable) (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (costGameDet parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (gameAfterSeedDet adversary seed) := by
  simp only [costGameDet, costGameWith, gameAfterSeedDet, simulateQ_bind, fixedCostSource_tick]
  rw [fixedWorldCost_keygen_graph f parameter seed data hdata prf hparameter hprf]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    pure_bind]
  rw [fixedCostSource_restDet f parameter seed data table hdata htable prf rnd hrnd]
  simp only [simulateQ_bind, WriterT.run_bind]

end SphincsSecurity.Security.Det
