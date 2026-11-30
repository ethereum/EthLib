module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.SeedElimination

/-!
# The game at the adversary's own count

The experiment counts the hash calls of key generation, of the adversary and of the verification.

Its win is the SUF-CMA win.

With at most `q` adversary calls and `V` verifier calls, it counts at most `keygenHashCost + q + V`.

The experiment of the internalized adversary is an average of fixed-function games.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (counted countHashQueries counted_forget counted_pure
  counted_query_bind counted_le_of_isQueryBoundP fst_mem_support_simulateQ_writerT)

namespace SphincsSecurity.Security.AdvCount

variable [Params]

open Concrete Completeness Prefix SeedCoupling Internalize Det

/-- A query of the adversary that is a hash call, neither a coin nor a signing request. -/
abbrev IsAdversaryHash : AdvSpec.Domain → Prop :=
  EthLib.Cryptography.SufCma.IsAdversaryHash HashSpec Message Signature

/-- The verification at the adversary's count.

It returns the win and the count: `keygenHashCost`, plus the adversary's and verifier's calls. -/
noncomputable def verifyAdv (pk : PublicKey) (output : (Forgery × Nat) × QueryLog SigningSpec) :
    OracleComp OracleWorld (Bool × Nat) :=
  (fun checked => (decide (SigningTranscript.Valid output.2 ∧
      ¬SigningTranscript.Contains output.2 output.1.1) && checked.1,
    keygenHashCost + output.1.2 + checked.2)) <$>
    countHashQueries (liftM (Concrete.verify pk output.1.1.message output.1.1.signature :
      OracleComp HashSpec Bool))

/-- The game after `SK.seed`, with the count at the adversary's own calls.

The count is `keygenHashCost`, plus the adversary's own hash calls and the verification's. -/
noncomputable def gameAfterSeedAdv (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld (Bool × Nat) :=
  (liftM (Seeded.keygenFromSeed seed) : OracleComp OracleWorld _) >>= fun keys =>
    leftProgD keys.2 (counted IsAdversaryHash (adversary.main keys.1)) >>= verifyAdv keys.1

/-- The experiment under the lazy random oracle, from an empty cache, at the adversary's count.

It returns whether the adversary won, and the count of the game after the seed. -/
noncomputable def experimentAdv (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ romImpl ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
    gameAfterSeedAdv adversary)).run' ∅

/-! ### The win -/

theorem leftProgD_map (sk : Seeded.SecretKey) {β γ : Type} (g : β → γ)
    (M : OracleComp AdvSpec β) :
    leftProgD sk (g <$> M) = (fun result => (g result.1, result.2)) <$> leftProgD sk M := by
  rw [leftProgD, leftProgD, simulateQ_map, WriterT.run_map]

/-- Forgetting the count, the verification at the adversary's count is the game's. -/
theorem fst_verifyAdv (pk : PublicKey) (output : (Forgery × Nat) × QueryLog SigningSpec) :
    Prod.fst <$> verifyAdv pk output = verifyPart pk (output.1.1, output.2) := by
  rw [verifyAdv, Functor.map_map, verifyPart]
  conv_rhs => rw [← EthLib.Cryptography.HashSig.countHashQueries_forget
    (liftM (Concrete.verify pk output.1.1.message output.1.1.signature :
      OracleComp HashSpec Bool) : OracleComp OracleWorld Bool)]
  rw [bind_map_left, map_eq_bind_pure_comp]
  rfl

/-- Forgetting the count, the game at the adversary's count is the game after the seed. -/
theorem fst_gameAfterSeedAdv (adversary : Adversary) (seed : MasterSeed) :
    Prod.fst <$> gameAfterSeedAdv adversary seed = gameAfterSeedDet adversary seed := by
  rw [gameAfterSeedAdv, gameAfterSeedDet_eq]
  simp only [map_bind]
  refine bind_congr fun keys => ?_
  conv_rhs => rw [← counted_forget IsAdversaryHash (adversary.main keys.1), leftProgD_map,
    bind_map_left]
  exact bind_congr fun output => fst_verifyAdv keys.1 output

theorem fst_experimentAdv (adversary : Adversary) :
    Prod.fst <$> experimentAdv adversary = (simulateQ romImpl (gameCore adversary)).run' ∅ := by
  have h : (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
        gameAfterSeedDet adversary =
      Prod.fst <$> ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
        gameAfterSeedAdv adversary) := by
    simp only [map_bind, fst_gameAfterSeedAdv]
  rw [experimentAdv, gameCore_eq_sampling, h, simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

theorem fst_experiment (adversary : Adversary) :
    Prod.fst <$> experiment adversary = (simulateQ romImpl (gameCore adversary)).run' ∅ := by
  rw [experiment_eq_rightRun, rightRun, Functor.map_map]
  conv_rhs => rw [← EthLib.Cryptography.HashSig.countHashQueries_forget (gameCore adversary)]
  rw [simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- The experiment at the adversary's count wins exactly as often as the SUF-CMA experiment. -/
theorem winAdv_eq (adversary : Adversary) :
    Pr{let result ← experimentAdv adversary}[result.1 = true] = forgeAdvantage adversary := by
  rw [forgeAdvantage, ← prEvent_map (experimentAdv adversary) Prod.fst (fun b => b = true),
    ← prEvent_map (experiment adversary) Prod.fst (fun b => b = true), fst_experimentAdv,
    fst_experiment]

omit [Params] in
theorem fst_leftRun {α : Type} (oa : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    (fun result => result.1.1) <$> leftRun oa cache = (simulateQ romImpl oa).run' cache := by
  rw [leftRun, countShort]
  conv_rhs => rw [← counted_forget ShortQuery oa]
  rw [simulateQ_map]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- Internalizing long inputs does not change the advantage. -/
theorem forgeAdvantage_internalize (adversary : Adversary) :
    forgeAdvantage (internalize adversary) = forgeAdvantage adversary := by
  rw [forgeAdvantage, forgeAdvantage, (evalDist_experiment_internalize adversary).prEvent_eq,
    prEvent_map, ← prEvent_map (leftRun (gameCore adversary) ∅) (fun result => result.1.1)
      (fun b => b = true), fst_leftRun,
    ← prEvent_map (experiment adversary) Prod.fst (fun b => b = true), fst_experiment]

/-! ### The count: at most `keygenHashCost + q + V` on every path -/

theorem isQueryBoundP_liftWorld_prob {α : Type} (computation : ProbComp α) :
    (liftWorld (liftM computation : OracleComp OracleWorld α)).IsQueryBoundP IsAdversaryHash 0 := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [liftWorld]
  | query_bind input next ih =>
      rw [liftM_bind, liftWorld, simulateQ_bind]
      change IsQueryBoundP (simulateQ liftWorldImpl (liftM (OracleWorld.query (.inl input))) >>=
        fun answer => liftWorld (liftM (next answer))) IsAdversaryHash 0
      rw [simulateQ_spec_query]
      exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) ih

/-- Internalizing keeps the bound on the adversary's own hash calls. -/
theorem isQueryBoundP_internalize (adversary : Adversary) (q : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q) (pk : PublicKey) :
    ((internalize adversary).main pk).IsQueryBoundP IsAdversaryHash q := by
  change ((simulateQ internalImpl (adversary.main pk)).run' ∅).IsQueryBoundP IsAdversaryHash q
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step (hq pk) (fun input cache => ?_) ∅
  rcases input with (draw | bytes) | message
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
  · by_cases hshort : Short.IsShort bytes
    · simp only [internalImpl, hshort, ↓reduceIte]
      exact (isQueryBoundP_map_iff _ _ _).2
        ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    · simp only [internalImpl, hshort, ↓reduceIte, StateT.run, privateRead]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact ((isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_liftWorld_prob _)).mono
          (Nat.zero_le _)
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)

/-- Every run of the experiment counts at most `keygenHashCost + q + V`.

The adversary makes at most `q` hash calls of its own on every path, and the verifier `V`. -/
theorem experimentAdv_count_le (adversary : Adversary) (q V : Nat)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V) :
    ∀ result ∈ support (experimentAdv adversary), result.2 ≤ keygenHashCost + q + V := by
  intro result hresult
  have hgame := support_simulateQ_run'_subset romImpl _ ∅ hresult
  rw [mem_support_bind_iff] at hgame
  obtain ⟨seed, _, hgame⟩ := hgame
  rw [gameAfterSeedAdv, mem_support_bind_iff] at hgame
  obtain ⟨keys, _, hgame⟩ := hgame
  rw [mem_support_bind_iff] at hgame
  obtain ⟨output, houtput, hverify⟩ := hgame
  have hcalls := counted_le_of_isQueryBoundP IsAdversaryHash _ q (hq keys.1) _
    (fst_mem_support_simulateQ_writerT _ _ output houtput)
  rw [verifyAdv, support_map] at hverify
  obtain ⟨checked, hchecked, rfl⟩ := hverify
  rw [countHashQueries_lift_hash] at hchecked
  have hchecks := counted_le_of_isQueryBoundP (fun _ => True) _ V (hV _ _ _) _
    (mem_support_of_mem_support_liftComp _ _ _ hchecked)
  show keygenHashCost + output.1.2 + checked.2 ≤ _
  omega

/-! ### The internalized game as an average of fixed-function games -/

/-- Counting keeps the internalized adversary's queries short. -/
theorem OnlyAdv.counted {β : Type} (M : OracleComp AdvSpec β) (h : OnlyAdv M) :
    OnlyAdv (counted IsAdversaryHash M) :=
  (EthLib.Cryptography.HashSig.isQueryBoundP_counted_iff IsAdversaryHash M).2 h

theorem OnlyW.gameAfterSeedAdv_internalize (adversary : Adversary) (seed : MasterSeed) :
    OnlyW (gameAfterSeedAdv (internalize adversary) seed) := by
  refine OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)) (fun keys => ?_)
  refine OnlyW.bind (OnlyW.gameImplDet keys.2 _
    (OnlyAdv.counted _ (OnlyAdv.map _ (OnlyAdv.internal _ _)))) (fun output => ?_)
  exact OnlyW.map _ (Assembly.OnlyW.counted _ _ (OnlyW.liftHash (Short.Only.verify _ _ _)))

open SeedModel Graph Assembly Eager in
noncomputable local instance advLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

open SeedModel Graph Assembly Eager in
/-- The internalized experiment at the adversary's count, as an average of fixed-function games.

The material, the seed, the graph labels and the table are drawn first. -/
theorem evalDist_experimentAdv_fixed (adversary : Adversary) :
    experimentAdv (internalize adversary) =ᵈ (do
      let material ← sampleMaterial
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache material seed answers) table))
        (gameAfterSeedAdv (internalize adversary) seed) : ProbComp (Bool × Nat)) := by
  rw [experimentAdv]
  refine (evalDist_seeded_prepared _).trans ?_
  refine EvalDistEq.bind_right _ (fun material => EvalDistEq.bind_right _ (fun seed => ?_))
  refine (evalDist_graph_continuation (parameter material)
    (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) _
    (PrunedGraph.active (parameter material))
    (PrunedGraph.initialLabels (parameter material)
      (GraphCorrectness.materialSurrogates material))
    _ (material_freshStructural (parameter material) seed material)).trans ?_
  refine EvalDistEq.bind_right _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _ (OnlyW.gameAfterSeedAdv_internalize adversary seed) _

end SphincsSecurity.Security.AdvCount
