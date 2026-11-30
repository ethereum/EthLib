module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.UntilSeed
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.Cost
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Seed.Guess

/-!
# The seed-free graph-view game

The game reads the canonical graph cache of a sample, which holds no entry addressed by the seed.

A run caps the hash budget of the game.

The experiment draws independent material, graph labels and remaining answers before the run.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.Reduce

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

theorem programGraphCache_congr_base (parameter : PublicParameter)
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets) (positions : List Position)
    (labels : CanonicalGraphLabels) (base base' : QueryCache HashSpec) (input : HashInput)
    (h : base input = base' input) :
    programGraphCache parameter otsSecret ftsSecret positions labels base input =
      programGraphCache parameter otsSecret ftsSecret positions labels base' input := by
  induction positions generalizing base base' with
  | nil => exact h
  | cons first rest ih =>
      apply ih
      by_cases heq : input = canonicalGraphInput parameter otsSecret ftsSecret first labels
      · subst heq
        show (base.cacheQuery _ _) _ = (base'.cacheQuery _ _) _
        simp [QueryCache.cacheQuery_self]
      · show (base.cacheQuery _ _) input = (base'.cacheQuery _ _) input
        rw [QueryCache.cacheQuery_of_ne _ _ heq, QueryCache.cacheQuery_of_ne _ _ heq]
        exact h

noncomputable local instance reduceLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- The canonical graph cache without any entry addressed by the seed. -/
noncomputable def graphCache (material : Material) (answers : CanonicalGraphLabels) :
    QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (PrunedGraph.active (parameter material)))
    (labelsOf material answers) ∅

noncomputable def graphFn (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : HashInput → HashOutput :=
  extend (graphCache material answers) table

noncomputable def graphCoordinates (material : Material) (answers : CanonicalGraphLabels) :
    HiddenGraph.Table :=
  HiddenGraph.coordinates (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (labelsOf material answers)

theorem sampleFn_agree (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (input : HashInput) (hnot : ¬SeedGuess.SeedHit input seed) :
    sampleFn material seed answers table input = graphFn material answers table input := by
  simp only [sampleFn, graphFn, extend, preparedCache, graphCache]
  rw [programGraphCache_congr_base _ _ _ _ _ _ ∅ input
    (programCache_agreeOutside ∅ seed material input hnot)]

theorem sampleCoordinates_eq (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) :
    sampleCoordinates material seed answers table = graphCoordinates material answers := by
  rw [sampleCoordinates, graphCoordinates,
    ← GraphCorrectness.materialOts_eq _ seed material
      (sample_agreement material seed answers table),
    ← GraphCorrectness.materialFts_eq _ seed material
      (sample_agreement material seed answers table)]

section Signer

variable {H : Type} [HonestReads H HashInput]

/-- Every trace in the support of a capped run respects the budget. -/
theorem costRun_cap_cost_le {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp (CostSpec H) α) (budget : Nat)
    (result : Option α × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (cap computation budget))) :
    traceCost result.2 ≤ budget := by
  induction computation using OracleComp.inductionOn generalizing budget result with
  | pure value =>
      rw [cap_pure', costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst hresult
      simp [traceCost]
  | query_bind input next ih =>
      rw [cap_query_bind'] at hresult
      split at hresult
      · rename_i hcost
        rw [costRun_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, _, hmap⟩ := hresult
        rw [support_map] at hmap
        obtain ⟨tail, htail, rfl⟩ := hmap
        have h := ih answer (budget - sourceCost input) tail htail
        simp only [traceCost_append, recorded_cost]
        omega
      · rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
        subst hresult
        simp [traceCost]

/-- One seed-free capped graph-view run against a signer.

The randomizer walks follow the step table `steps`. -/
noncomputable def seedFreeRunWith
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) (q : Nat) (steps : Message → Randomness) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRun (graphFn material answers table) (graphCoordinates material answers)
    (cap (costGameWith (sign (parameter material) (publicData (labelsOf material answers) steps))
      (parameter material) (publicData (labelsOf material answers) steps) adversary) q)

/-- The seed-free experiment against a signer, for a fixed table of walk steps. -/
noncomputable def seedFreeExperimentWith
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) (q : Nat) (steps : Message → Randomness) :
    ProbComp (Option Bool × List (Entry HashInput)) := do
  let material ← sampleMaterial
  let answers ← $ᵗ CanonicalGraphLabels
  let table ← $ᵗ Eager.Table
  seedFreeRunWith sign adversary q steps material answers table

end Signer

/-- One seed-free capped graph-view run against the counted signer, with the walk steps `steps`. -/
noncomputable abbrev seedFreeRun (adversary : Adversary) (q : Nat) (steps : Message → Randomness)
    (material : Material) (answers : CanonicalGraphLabels) (table : Eager.Table) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  seedFreeRunWith signCostSource adversary q steps material answers table

/-- The seed-free experiment against the counted signer, for a fixed table of walk steps. -/
noncomputable abbrev seedFreeExperiment (adversary : Adversary) (q : Nat)
    (steps : Message → Randomness) : ProbComp (Option Bool × List (Entry HashInput)) :=
  seedFreeExperimentWith signCostSource adversary q steps

def Win (result : Option Bool × List (Entry HashInput)) : Prop :=
  ∃ value, result.1 = some value ∧ value = true

omit [Params] in
theorem probEvent_bind_le_add {α β γ δ : Type} (p : ProbComp α) (k : α → ProbComp β)
    (k₁ : α → ProbComp γ) (k₂ : α → ProbComp δ) (event : β → Prop) (event₁ : γ → Prop)
    (event₂ : δ → Prop)
    (h : ∀ a, Pr{let x ← k a}[event x] ≤
      Pr{let x ← k₁ a}[event₁ x] + Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k}[event x] ≤
      Pr{let x ← p >>= k₁}[event₁ x] + Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← tsum_add]
  exact tsum_le_tsum fun a => (mul_le_mul' le_rfl (h a)).trans_eq (mul_add ..)

omit [Params] in
theorem probEvent_bind_le_of {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (event : β → Prop)
    (bound : ℝ≥0∞) (h : ∀ a, Pr{let x ← k a}[event x] ≤ bound) :
    Pr{let x ← p >>= k}[event x] ≤ bound := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' a, Pr{let x ← p}[x = a] * bound := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ ≤ bound := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

omit [Params] in
theorem probEvent_bind_mono {α β : Type} (p : ProbComp α) (k₁ k₂ : α → ProbComp β)
    (event : β → Prop) (h : ∀ a, Pr{let x ← k₁ a}[event x] ≤ Pr{let x ← k₂ a}[event x]) :
    Pr{let x ← p >>= k₁}[event x] ≤ Pr{let x ← p >>= k₂}[event x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  exact tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)

end SphincsSecurity.Security.Reduce
