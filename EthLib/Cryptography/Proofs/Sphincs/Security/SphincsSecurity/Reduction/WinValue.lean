module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.CostProgram
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.Memo
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.SeedFreeGame

/-!
# The win value of a cost program within a budget

The win value is the chance that a graph-view cost program wins on a fixed answer function.

It counts only the runs within the budget.

It grows with the budget, and it averages over a family of continuations.

It also averages lifted private randomness with its own law.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.DetValue

variable [Params]

open HiddenCost GraphView Stop

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

variable (g : HashInput → HashOutput) (c : HiddenGraph.Table) {H : Type} [HonestReads H HashInput]

/-- The chance that the run capped at the budget returns a value that satisfies `E`. -/
noncomputable def val {α : Type} (E : α → Prop) (P : OracleComp (CostSpec H) α) (b : ℕ) : ℝ≥0∞ :=
  Pr{let r ← costRun g c (cap P b)}[∃ v, r.1 = some v ∧ E v]

theorem val_pure {α : Type} (E : α → Prop) (v : α) (b : ℕ) :
    val g c E (pure v : OracleComp (CostSpec H) α) b = if E v then 1 else 0 := by
  rw [val, cap_pure', costRun_pure, prEvent_pure]
  by_cases h : E v
  · simp [h]
  · simp [h]

theorem val_query_bind {α : Type} (E : α → Prop) (i : (CostSpec H).Domain)
    (k : (CostSpec H).Range i → OracleComp (CostSpec H) α) (b : ℕ) :
    val g c E (liftM ((CostSpec H).query i) >>= k) b =
      if sourceCost i ≤ b then
        ∑' a, Pr{let x ← fixedCostP g c i}[x = a] * val g c E (k a) (b - sourceCost i)
      else 0 := by
  rw [val, cap_query_bind']
  split
  · rw [costRun_query_bind, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun a => ?_
    rw [prEvent_map]
    rfl
  · rw [costRun_pure, prEvent_pure]
    simp

theorem val_mono {α : Type} (E : α → Prop) (P : OracleComp (CostSpec H) α) :
    ∀ b b', b ≤ b' → val g c E P b ≤ val g c E P b' := by
  induction P using OracleComp.inductionOn with
  | pure v => intro b b' _; rw [val_pure, val_pure]
  | query_bind i k ih =>
      intro b b' hb
      rw [val_query_bind, val_query_bind]
      split
      · rename_i hcost
        rw [ite_eq_left (hcost.trans hb)]
        exact tsum_le_tsum fun a => mul_le_mul' le_rfl (ih a _ _ (by omega))
      · exact bot_le

/-- A family of continuations after a common program, averaged. -/
theorem val_bind_le_avg {ρ α β : Type} (E : β → Prop) (w : ρ → ℝ≥0∞)
    (P : OracleComp (CostSpec H) α) (k : ρ → α → OracleComp (CostSpec H) β)
    (k' : α → OracleComp (CostSpec H) β)
    (h : ∀ x ∈ support (simulateQ (fixedCostP g c) P), ∀ b',
      ∑' R, w R * val g c E (k R x) b' ≤ val g c E (k' x) b') :
    ∀ b, ∑' R, w R * val g c E (P >>= k R) b ≤ val g c E (P >>= k') b := by
  induction P using OracleComp.inductionOn with
  | pure x =>
      intro b
      simp only [pure_bind]
      exact h x (by simp) b
  | query_bind i p ih =>
      intro b
      simp only [bind_assoc]
      rw [val_query_bind]
      simp_rw [val_query_bind]
      split
      · rename_i hcost
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_le_tsum fun a => ?_
        simp_rw [mul_left_comm (w _), ENNReal.tsum_mul_left]
        by_cases ha : a ∈ support (fixedCostP g c i)
        · refine mul_le_mul' le_rfl (ih a (fun x hx b' => h x ?_ b') _)
          rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
          exact ⟨a, ha, hx⟩
        · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
          simp
      · simp

/-- Two continuations compared on the support of a common program. -/
theorem val_bind_mono {α β : Type} (E : β → Prop)
    (P : OracleComp (CostSpec H) α) (k k' : α → OracleComp (CostSpec H) β)
    (h : ∀ x ∈ support (simulateQ (fixedCostP g c) P), ∀ b', val g c E (k x) b' ≤ val g c E
        (k' x) b')
    (b : ℕ) : val g c E (P >>= k) b ≤ val g c E (P >>= k') b := by
  have := val_bind_le_avg g c E (fun _ : Unit => (1 : ℝ≥0∞)) P (fun _ => k) k'
    (fun x hx b' => by simpa using h x hx b') b
  simpa using this

/-- A program whose every output leads to a value at most `V0`, at every smaller budget. -/
theorem val_bind_le_of {α β : Type} (E : β → Prop)
    (P : OracleComp (CostSpec H) α) (k : α → OracleComp (CostSpec H) β) (V0 : ℝ≥0∞) :
    ∀ b, (∀ x ∈ support (simulateQ (fixedCostP g c) P), ∀ b' ≤ b, val g c E (k x) b' ≤ V0) →
      val g c E (P >>= k) b ≤ V0 := by
  induction P using OracleComp.inductionOn with
  | pure x =>
      intro b h
      simpa using h x (by simp) b le_rfl
  | query_bind i p ih =>
      intro b h
      rw [bind_assoc, val_query_bind]
      split
      · calc
          _ ≤ ∑' a, Pr{let x ← fixedCostP g c i}[x = a] * V0 := by
            refine tsum_le_tsum fun a => ?_
            by_cases ha : a ∈ support (fixedCostP g c i)
            · refine mul_le_mul' le_rfl (ih a _ fun x hx b' hb' => h x ?_ b' (by omega))
              rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
              exact ⟨a, ha, hx⟩
            · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
              simp
          _ ≤ V0 := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)
      · exact bot_le

/-- The win value averages lifted private randomness with its own law. -/
theorem val_liftProb_bind {γ α : Type} (E : α → Prop) (p : ProbComp γ)
    (k : γ → OracleComp (CostSpec H) α) (b : ℕ) :
    val g c E ((liftM p : OracleComp (CostSpec H) γ) >>= k) b =
      ∑' x, Pr{let y ← p}[y = x] * val g c E (k x) b := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [liftM_pure, pure_bind, OracleComp.tsum_prEvent_pure_mul]
  | query_bind draw next ih =>
      rw [liftM_bind, bind_assoc]
      change val g c E (liftM ((CostSpec H).query (.inl (.inl draw))) >>= fun a =>
        (liftM (next a) : OracleComp (CostSpec H) γ) >>= k) b = _
      rw [val_query_bind]
      show (if (0 : ℕ) ≤ b then ∑' a : Fin (draw + 1),
          Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = a] *
            val g c E ((liftM (next a) : OracleComp (CostSpec H) γ) >>= k) (b - 0) else 0) = _
      rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun a => ?_
      rw [ih a]

theorem val_tick_le {α : Type} (E : α → Prop) (amount : ℕ) (k : Unit → OracleComp (CostSpec H) α)
    (b : ℕ) :
    val g c E (HiddenCost.tick (H := H) amount >>= k) b ≤ val g c E (k ()) b := by
  rw [HiddenCost.tick, val_query_bind]
  split
  · exact le_trans (le_of_eq (OracleComp.tsum_prEvent_pure_mul (spec := unifSpec) () _))
      (val_mono g c E _ _ _ (Nat.sub_le _ _))
  · exact bot_le

/-- A charge never raises the win value. -/
def ChargeLowers (charge : ℕ → OracleComp (CostSpec H) Unit) : Prop :=
  ∀ {α : Type} (E : α → Prop) (amount : ℕ) (k : Unit → OracleComp (CostSpec H) α) (b : ℕ),
    val g c E (charge amount >>= k) b ≤ val g c E (k ()) b

/-- A tick never raises the win value. -/
theorem chargeLowers_tick : ChargeLowers g c (HiddenCost.tick (H := H)) :=
  fun E amount k b => val_tick_le g c E amount k b

/-- Charging nothing never raises the win value. -/
theorem chargeLowers_pure : ChargeLowers g c (H := H) (fun _ => pure ()) :=
  fun E _ k b => by rw [pure_bind]

/-! ### Averaging uniform tables -/

omit [Params] g c in
/-- One coordinate split off a uniform table. -/
theorem tsum_uniform_update {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    [SampleableType R] [SampleableType (D → R)] (i : D) (G : (D → R) → ℝ≥0∞) :
    ∑' table, Pr{let x ← ($ᵗ (D → R) : ProbComp (D → R))}[x = table] * G table =
      ∑' a, Pr{let x ← ($ᵗ R : ProbComp R)}[x = a] * ∑' table,
          Pr{let x ← ($ᵗ (D → R) : ProbComp (D → R))}[x = table] *
        G (Function.update table i a) := by
  have h : (do
      let u ← ($ᵗ R : ProbComp R)
      let table ← ($ᵗ (D → R) : ProbComp (D → R))
      pure (Function.update table i u)) =ᵈ ($ᵗ (D → R) : ProbComp (D → R)) := by
    let : MeasurableSpace R := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    simpa only [id_eq, bind_pure] using evalDist_uniformSample_bind_update_map
      (SampleableType.evalDist_uniformSample (β := R))
      (SampleableType.evalDist_uniformSample (β := D → R)) i id
  calc
    _ = ∑' table, Pr{let x ← (do
          let u ← ($ᵗ R : ProbComp R)
          let table ← ($ᵗ (D → R) : ProbComp (D → R))
          pure (Function.update table i u))}[x = table] * G table := by
      refine tsum_congr fun table => ?_
      exact congrArg (· * G table) (h.prEvent_eq (fun x => x = table)).symm
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun a => ?_
      rw [OracleComp.tsum_prEvent_bind_mul]
      simp only [OracleComp.tsum_prEvent_pure_mul]

omit [Params] g c in
theorem tsum_prob_mul_le {ρ : Type} (p : ProbComp ρ) (C : ℝ≥0∞) :
    ∑' x, Pr{let y ← p}[y = x] * C ≤ C := by
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

/-! ### The deterministic signer is deterministic on a fixed answer function -/

section Deterministic

variable (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
  (charge : ℕ → OracleComp (CostSpec H) Unit)

/-- On a fixed answer function, the lift returns the value of the computation.

The charge returns at once. -/
structure Deterministic : Prop where
  lift_eq : ∀ {α : Type} (computation : OracleComp HashSpec α),
    simulateQ (fixedCostP g c) (lift computation) =
      pure (evalWithAnswerFn (QueryImpl.ofFn g) computation)
  charge_eq : ∀ amount, simulateQ (fixedCostP g c) (charge amount) = pure ()

attribute [local irreducible] ReferenceChoice.search encodingAttemptLimit

theorem fixedCostP_tick (amount : ℕ) :
    simulateQ (fixedCostP g c) (HiddenCost.tick (H := H) (D := HashInput) (R := HashOutput)
      (ι := HiddenGraph.Coordinate) amount) = pure () := by
  rw [HiddenCost.tick, simulateQ_spec_query]
  rfl

theorem fixedCostP_sequenceFin_pure {α : Type} {n : ℕ}
    (computation : Fin n → OracleComp (CostSpec H) α)
    (h : ∀ i, ∃ x, simulateQ (fixedCostP g c) (computation i) = pure x) :
    ∃ x, simulateQ (fixedCostP g c) (Concrete.sequenceFin computation) = pure x := by
  induction n with
  | zero => exact ⟨_, by simp only [Concrete.sequenceFin, simulateQ_pure]; rfl⟩
  | succ n ih =>
      obtain ⟨x0, h0⟩ := h 0
      obtain ⟨xs, hs⟩ := ih (fun index => computation index.succ) (fun i => h i.succ)
      refine ⟨Fin.cases x0 xs, ?_⟩
      simp only [Concrete.sequenceFin, simulateQ_bind, h0, pure_bind, hs, simulateQ_pure]

theorem fixedCostP_reveal (which : HiddenGraph.Coordinate) :
    simulateQ (fixedCostP g c)
        (HiddenCost.reveal (H := H) (D := HashInput) (R := HashOutput) which) =
      pure (c which) := by
  rw [HiddenCost.reveal, simulateQ_spec_query]
  rfl

theorem fixedCostP_fors_det (data : PublicData) (index : Index) (leaves : FTree → FLeaf) :
    ∃ x, simulateQ (fixedCostP g c)
        (Concrete.sequenceFin fun κ => treeCostSource (H := H) data index κ (leaves κ)) =
      pure x := by
  apply fixedCostP_sequenceFin_pure
  intro κ
  obtain ⟨x, hx⟩ := fixedCostP_sequenceFin_pure g c _ (fun k : Fin 2 =>
    ⟨_, fixedCostP_reveal (H := H) g c (.fors index κ (leaves κ) k)⟩)
  exact ⟨_, by rw [treeCostSource, simulateQ_bind, hx, pure_bind, simulateQ_pure]⟩

theorem fixedCostP_bind_det {α β : Type} (oa : OracleComp (CostSpec H) α)
    (next : α → OracleComp (CostSpec H) β)
    (h : ∃ x, simulateQ (fixedCostP g c) oa = pure x)
    (hnext : ∀ y, ∃ z, simulateQ (fixedCostP g c) (next y) = pure z) :
    ∃ w, simulateQ (fixedCostP g c) (oa >>= next) = pure w := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, hz⟩ := hnext x
  exact ⟨z, by rw [simulateQ_bind, hx, pure_bind, hz]⟩

theorem fixedCostP_sequenceDep_det : ∀ {n : Nat} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp (CostSpec H) (Option (α i))),
    (∀ i, ∃ x, simulateQ (fixedCostP g c) (computation i) = pure x) →
    ∃ x, simulateQ (fixedCostP g c) (Concrete.sequenceDep computation) = pure x
  | 0, _, _, _ => ⟨_, by simp only [Concrete.sequenceDep, simulateQ_pure]; rfl⟩
  | n + 1, α, computation, h => by
      obtain ⟨x0, h0⟩ := h (Fin.last _)
      simp only [Concrete.sequenceDep, simulateQ_bind, h0, pure_bind]
      rcases x0 with _ | head
      · exact ⟨_, simulateQ_pure _ _⟩
      · obtain ⟨xs, hs⟩ := fixedCostP_sequenceDep_det (α := fun i => α i.castSucc)
          (fun i => computation i.castSucc) (fun i => h i.castSucc)
        simp only [simulateQ_bind, hs, pure_bind]
        rcases xs with _ | tail <;> exact ⟨_, simulateQ_pure _ _⟩

variable {g c lift charge}

theorem Deterministic.layerCostSearch (hdet : Deterministic g c lift charge)
    (parameter : PublicParameter) (data : PublicData) (index : Index) (lay : Layer) :
    ∃ x, simulateQ (fixedCostP g c) (layerCostSearchWith lift charge parameter data index lay) =
      pure x := by
  simp only [layerCostSearchWith, simulateQ_bind, hdet.lift_eq, pure_bind]
  split
  · simp only [simulateQ_bind, hdet.charge_eq, pure_bind, simulateQ_pure]
    exact ⟨_, rfl⟩
  · exact ⟨_, simulateQ_pure _ _⟩

theorem Deterministic.finishCostSource (hdet : Deterministic g c lift charge)
    (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) :
    ∃ x, simulateQ (fixedCostP g c)
      (finishCostSourceWith lift charge parameter data message randomness) = pure x := by
  rw [finishCostSourceWith]
  simp only [simulateQ_bind, hdet.lift_eq, pure_bind, hdet.charge_eq]
  obtain ⟨xs, hs⟩ := fixedCostP_sequenceDep_det g c _
    (fun lay => hdet.layerCostSearch parameter data _ lay)
  rw [hs, pure_bind]
  rcases xs with _ | found
  · exact ⟨_, simulateQ_pure _ _⟩
  · refine fixedCostP_bind_det g c _ _ (fixedCostP_sequenceFin_pure g c _ (fun lay =>
      fixedCostP_sequenceFin_pure g c _ (fun chain => ⟨_, fixedCostP_reveal g c _⟩))) (fun _ => ?_)
    refine fixedCostP_bind_det g c _ _ (fixedCostP_fors_det g c data _ _) (fun _ => ?_)
    exact ⟨_, simulateQ_pure _ _⟩

theorem Deterministic.signCostSourceLoop (hdet : Deterministic g c lift charge)
    (parameter : PublicParameter) (data : PublicData) (message : Message) (step : Randomness) :
    ∀ (n : ℕ) (start : Randomness), ∃ x, simulateQ (fixedCostP g c)
      (signCostSourceLoopWith lift charge parameter data message step n start) = pure x := by
  intro n
  induction n with
  | zero => intro start; exact ⟨none, rfl⟩
  | succ n ih =>
      intro start
      simp only [signCostSourceLoopWith, simulateQ_bind, pure_bind, hdet.lift_eq]
      split
      · exact hdet.finishCostSource parameter data message _
      · exact ih (start + step)

theorem Deterministic.signCostDet (hdet : Deterministic g c lift charge)
    (parameter : PublicParameter) (data : PublicData) (rnd : Det.RTable) (message : Message) :
    ∃ x, simulateQ (fixedCostP g c) (Det.signCostDetWith lift charge parameter data rnd message) =
      pure x := by
  obtain ⟨x, hx⟩ := hdet.signCostSourceLoop parameter data message
    (walkStep (upperHash (rnd message))) digestAttemptLimit (truncateHash (rnd message))
  exact ⟨x, by rw [Det.signCostDetWith, simulateQ_bind, hdet.charge_eq, pure_bind, hx]⟩

end Deterministic

/-- A lift and a charge that cost a scale on a fixed answer function are deterministic on it. -/
theorem deterministic_of_costsAtScale {lift : ∀ {α : Type}, OracleComp HashSpec α →
      OracleComp (CostSpec H) α} {charge : ℕ → OracleComp (CostSpec H) Unit} {scale : ℕ}
    (h : CostsAtScale (QueryImpl.ofFn g) c lift charge scale) : Deterministic g c lift charge := by
  have hfst : ∀ {β : Type} (computation : OracleComp (CostSpec H) β),
      Prod.fst <$> (simulateQ (fixedCostSource (QueryImpl.ofFn g) c) computation).run =
        simulateQ (fixedCostP g c) computation := fun computation => by
    rw [show fixedCostSource (QueryImpl.ofFn g) c =
        (fixedCostBase (QueryImpl.ofFn g) c).withAddCost sourceCost from rfl,
      QueryImpl.fst_map_run_simulateQ_withAddCost, fixedCostBase_eq]
    rfl
  refine ⟨fun computation => ?_, fun amount => ?_⟩
  · rw [← hfst, h.lift_eq]
    rfl
  · rw [← hfst, h.charge_eq]
    rfl

/-- The counted signer's lift and ticks are deterministic on a fixed answer function. -/
theorem deterministic_counted :
    Deterministic g c (H := Empty) (fun oa => liftM oa) HiddenCost.tick :=
  deterministic_of_costsAtScale g c (costsAtScale_counted (QueryImpl.ofFn g) c)

noncomputable instance rtableSampleable : SampleableType Det.RTable :=
    SampleableType.ofFintype Det.RTable

noncomputable instance ltableSampleable : SampleableType Det.LTable :=
    SampleableType.ofFintype Det.LTable

/-! ### One message: a derived randomizer base read once is a fresh uniform start -/

section Signer

variable (lift : ∀ {α : Type}, OracleComp HashSpec α → OracleComp (CostSpec H) α)
  (charge : ℕ → OracleComp (CostSpec H) Unit)

/-- Average the planted base `R0` of one message, with its step fixed.

The deterministic signer charges its derivation and then scans from the base.

Its charge never raises the win value.

So it wins at most as often as the scan from a uniform start. -/
theorem row_le (hcharge : ChargeLowers g c charge) {α : Type} (E : α → Prop)
    (parameter : PublicParameter) (data : PublicData) (message : Message)
    (k : Option Signature → OracleComp (CostSpec H) α) (n b : ℕ) :
    ∑' r, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = r] *
        val g c E ((charge 1 >>= fun _ =>
          signCostSourceLoopWith lift charge parameter data message (data.step message) n r) >>=
            k) b ≤
      val g c E (((liftM ($ᵗ Randomness : ProbComp Randomness) :
          OracleComp (CostSpec H) Randomness) >>= fun start =>
        signCostSourceLoopWith lift charge parameter data message (data.step message) n start) >>=
          k) b := by
  calc
    _ ≤ ∑' r, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = r] *
          val g c E (signCostSourceLoopWith lift charge parameter data message (data.step message)
            n r >>= k) b := by
      refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
      rw [bind_assoc]
      exact hcharge E 1 _ b
    _ = _ := by rw [bind_assoc, val_liftProb_bind]

/-! ### The adversary's interaction as a cost program -/

open Internalize ForsPotential

/-- The final check of the game, from the signing log and the forgery. -/
noncomputable def finishBool (parameter : PublicParameter) (data : PublicData)
    (L : QueryLog SigningSpec) (forgery : Forgery) : OracleComp (CostSpec H) Bool := do
  let verified ← liftM (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message
    forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid L ∧ ¬SigningTranscript.Contains L forgery) && verified

/-- The rest of the game against a signer, from a computation of the adversary and a log prefix. -/
noncomputable def advWith (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (parameter : PublicParameter) (data : PublicData) (M : OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) : OracleComp (CostSpec H) Bool :=
  (simulateQ (costInteractionWith sign) M).run >>= fun r =>
    finishBool parameter data (L ++ r.2) r.1

variable (sign : Message → OracleComp (CostSpec H) (Option Signature)) (parameter : PublicParameter)
  (data : PublicData)

omit [HonestReads H HashInput] in
theorem costRestWith_eq (adversary : Adversary) :
    costRestWith sign parameter data adversary =
      advWith sign parameter data (adversary.main ⟨data.root, parameter⟩) [] := by
  unfold costRestWith advWith finishBool
  refine bind_congr fun r => ?_
  rcases r with ⟨forgery, log⟩
  simp only [List.nil_append]

omit [HonestReads H HashInput] in
theorem advWith_pure (forgery : Forgery) (L : QueryLog SigningSpec) :
    advWith sign parameter data (pure forgery) L = finishBool parameter data L forgery := by
  unfold advWith
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

omit [HonestReads H HashInput] in
theorem advWith_world (t : OracleWorld.Domain)
    (next : OracleWorld.Range t → OracleComp AdvSpec Forgery) (L : QueryLog SigningSpec) :
    advWith sign parameter data (liftM (AdvSpec.query (.inl t)) >>= next) L =
      ordinaryCostSource (H := H) t >>= fun v => advWith sign parameter data (next v) L := by
  unfold advWith
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$> ordinaryCostSource (H := H) t) >>=
    _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

omit [HonestReads H HashInput] in
theorem advWith_sign (message : Message) (next : Option Signature → OracleComp AdvSpec Forgery)
    (L : QueryLog SigningSpec) :
    advWith sign parameter data (liftM (AdvSpec.query (.inr message)) >>= next) L =
      sign message >>= fun r => advWith sign parameter data (next r) (L ++ [⟨message, r⟩]) := by
  unfold advWith
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp (CostSpec H))
      ⟨sign⟩ message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

omit [HonestReads H HashInput] in
/-- A program that never signs a message of `S` reads no randomizer base of a message of `S`. -/
theorem advWith_update :
    ∀ (M : OracleComp AdvSpec Forgery) (S : List Message) (L : QueryLog SigningSpec)
        (rnd : Det.RTable) (m : Message) (row : HashOutput), NoRepeat M S → m ∈ S →
      advWith (Det.signCostDetWith lift charge parameter data (Function.update rnd m row))
          parameter data M L =
        advWith (Det.signCostDetWith lift charge parameter data rnd) parameter data M L := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery => intro S L rnd m row _ _; rw [advWith_pure, advWith_pure]
  | query_bind t next ih =>
      intro S L rnd m row hnr hm
      rcases t with t | m'
      · rw [advWith_world, advWith_world]
        exact bind_congr fun v => ih v S L rnd m row (hnr v) hm
      · obtain ⟨hnot, hrest⟩ := hnr
        have hne : m' ≠ m := fun heq => hnot (heq ▸ hm)
        rw [advWith_sign, advWith_sign]
        have hsign : Det.signCostDetWith lift charge parameter data (Function.update rnd m row) m' =
            Det.signCostDetWith lift charge parameter data rnd m' := by
          unfold Det.signCostDetWith
          rw [Function.update_of_ne hne]
        rw [hsign]
        exact bind_congr fun r => ih r (S ++ [m']) _ rnd m row (hrest r) (List.mem_append_left _ hm)

attribute [local irreducible] digestAttemptLimit

/-- Averaging the derived base randomizers.

Take a program that never repeats a request, and uniform base randomizers.

Use the step halves of the public data, and a charge that never raises the win value.

Then the deterministic game wins within budget at most as often as with fresh randomizers. -/
theorem avg_advDet (hcharge : ChargeLowers g c charge) (E : Bool → Prop) :
    ∀ (M : OracleComp AdvSpec Forgery) (S : List Message) (L : QueryLog SigningSpec), NoRepeat M S →
        ∀ b,
      ∑' lows, Pr{let x ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[x = lows] *
          val g c E (advWith (Det.signCostDetWith lift charge parameter data
            (Det.joinTable lows data.steps)) parameter data M L) b ≤
        val g c E (advWith (signCostSourceWith lift charge parameter data) parameter data M L)
          b := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro S L _ b
      simp only [advWith_pure]
      exact tsum_prob_mul_le _ _
  | query_bind t next ih =>
      intro S L hnr b
      rcases t with t | m
      · simp only [advWith_world]
        exact val_bind_le_avg g c E _ _ _ _ (fun v _ b' => ih v S L (hnr v) b') b
      · obtain ⟨hnot, hrest⟩ := hnr
        simp only [advWith_sign]
        rw [tsum_uniform_update m]
        have hloc : ∀ (low : Randomness) (lows : Det.LTable),
            (Det.signCostDetWith lift charge parameter data
                (Det.joinTable (Function.update lows m low) data.steps) m >>= fun r =>
              advWith (Det.signCostDetWith lift charge parameter data
                (Det.joinTable (Function.update lows m low) data.steps)) parameter data (next r)
                  (L ++ [⟨m, r⟩])) =
            ((charge 1 >>= fun _ =>
                signCostSourceLoopWith lift charge parameter data m (data.step m)
                  digestAttemptLimit low) >>= fun r =>
              advWith (Det.signCostDetWith lift charge parameter data
                (Det.joinTable lows data.steps)) parameter data (next r) (L ++ [⟨m, r⟩])) := by
          intro low lows
          rw [Det.joinTable_update]
          unfold Det.signCostDetWith
          rw [Function.update_self, Det.truncateHash_joinHalves, Det.upperHash_joinHalves]
          exact bind_congr fun r => advWith_update lift charge parameter data (next r) (S ++ [m])
            _ _ m _ (hrest r) (List.mem_append_right _ (List.mem_singleton_self m))
        simp_rw [hloc]
        calc
          _ ≤ ∑' low, Pr{let x ← ($ᵗ Randomness : ProbComp Randomness)}[x = low] *
                val g c E ((charge 1 >>= fun _ =>
                    signCostSourceLoopWith lift charge parameter data m (data.step m)
                      digestAttemptLimit low) >>= fun r =>
                  advWith (signCostSourceWith lift charge parameter data) parameter data (next r)
                    (L ++ [⟨m, r⟩])) b := by
            refine tsum_le_tsum fun low => mul_le_mul' le_rfl ?_
            exact val_bind_le_avg g c E _ _ _ _ (fun r _ b' => ih r (S ++ [m]) _ (hrest r) b') b
          _ ≤ _ := by
            rw [signCostSourceWith]
            exact row_le g c lift charge hcharge E parameter data m _ digestAttemptLimit b

/-! ### Memoizing at the cost level -/

/-- Each memoized answer is the signer's answer on the fixed function, and it is in the memo log.

Both logs have the same entries, and the memo log is not longer. -/
def MemoInv (record : Memo.Record) (L L' : QueryLog SigningSpec) : Prop :=
  (∀ m σ, record m = some σ →
    simulateQ (fixedCostP g c) (sign m) = pure σ ∧
      (⟨m, σ⟩ : (_ : Message) × Option Signature) ∈ L') ∧
  (∀ e, e ∈ L ↔ e ∈ L') ∧ L'.length ≤ L.length

theorem finishBool_le (L L' : QueryLog SigningSpec)
    (forgery : Forgery) (hmem : ∀ e, e ∈ L ↔ e ∈ L') (hlen : L'.length ≤ L.length) (b : ℕ) :
    val g c (· = true) (finishBool (H := H) parameter data L forgery) b ≤
      val g c (· = true) (finishBool (H := H) parameter data L' forgery) b := by
  unfold finishBool
  refine val_bind_mono g c _ _ _ _ (fun v _ b' => ?_) b
  rw [val_pure, val_pure]
  by_cases h : (decide (SigningTranscript.Valid L ∧ ¬SigningTranscript.Contains L forgery) && v) =
      true
  · have h' : (decide (SigningTranscript.Valid L' ∧ ¬SigningTranscript.Contains L' forgery) && v) =
      true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨hvalid, hcontains⟩, hv⟩ := h
      refine ⟨⟨le_trans hlen hvalid, fun ⟨entry, hentry, heq⟩ => hcontains
          ⟨entry, (hmem entry).2 hentry, heq⟩⟩, hv⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    exact bot_le

open Memo in
/-- Against a signer that is deterministic on the fixed function, memoizing never lowers a win. -/
theorem memo_le (hdet : ∀ m, ∃ x, simulateQ (fixedCostP g c) (sign m) = pure x) :
    ∀ (M : OracleComp AdvSpec Forgery) (record : Record) (L L' : QueryLog SigningSpec),
      MemoInv g c sign record L L' → ∀ b,
        val g c (· = true) (advWith sign parameter data M L) b ≤
          val g c (· = true) (advWith sign parameter data
              (Prod.fst <$> (simulateQ memoImpl M).run record) L') b := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro record L L' hinv b
      simp only [simulateQ_pure, StateT.run_pure, map_pure, advWith_pure]
      exact finishBool_le g c parameter data L L' forgery hinv.2.1 hinv.2.2 b
  | query_bind t next ih =>
      intro record L L' hinv b
      rw [memo_run_query_bind]
      rcases t with t | m
      · rw [memoImpl_world, bind_map_left, map_bind, advWith_world, advWith_world]
        exact val_bind_mono g c _ _ _ _ (fun v _ b' => ih v record L L' hinv b') b
      · cases hm : record m with
        | some σ =>
            rw [memoImpl_sign_some m record σ hm, pure_bind, advWith_sign]
            obtain ⟨hσ, hmemσ⟩ := hinv.1 m σ hm
            refine val_bind_le_of g c _ _ _ _ b fun x hx b' hb' => ?_
            rw [hσ, support_pure, Set.mem_singleton_iff] at hx
            subst hx
            refine le_trans (val_mono g c _ _ _ _ hb')
                (ih x record _ L' ⟨hinv.1, fun e => ?_, ?_⟩ b)
            · rw [List.mem_append, List.mem_singleton, hinv.2.1 e]
              constructor
              · rintro (h | rfl)
                · exact h
                · exact hmemσ
              · exact Or.inl
            · rw [List.length_append]
              exact le_trans hinv.2.2 (Nat.le_add_right _ _)
        | none =>
            rw [memoImpl_sign_none m record hm, bind_map_left, map_bind, advWith_sign, advWith_sign]
            obtain ⟨x0, hx0⟩ := hdet m
            refine val_bind_mono g c _ _ _ _ (fun x hx b' => ?_) b
            rw [hx0, support_pure, Set.mem_singleton_iff] at hx
            subst hx
            refine ih x _ _ _ ⟨fun m' σ hm' => ?_, fun e => ?_, ?_⟩ b'
            · change Function.update record m (some x) m' = some σ at hm'
              by_cases heq : m' = m
              · subst heq
                rw [Function.update_self] at hm'
                cases hm'
                exact ⟨hx0, List.mem_append_right _ (List.mem_singleton_self _)⟩
              · rw [Function.update_of_ne heq] at hm'
                obtain ⟨h1, h2⟩ := hinv.1 m' σ hm'
                exact ⟨h1, List.mem_append_left _ h2⟩
            · rw [List.mem_append, List.mem_append, hinv.2.1 e]
            · rw [List.length_append, List.length_append]
              exact Nat.add_le_add_right hinv.2.2 _

/-! ### Game level -/

theorem memo_game_le (hdet : ∀ m, ∃ x, simulateQ (fixedCostP g c) (sign m) = pure x)
    (adversary : Adversary) (b : ℕ) :
    val g c (· = true) (costGameWith sign parameter data adversary) b ≤
      val g c (· = true) (costGameWith sign parameter data (Memo.memoAdv adversary)) b := by
  unfold costGameWith
  refine val_bind_mono g c _ _ _ _ (fun _ _ b' => ?_) b
  rw [costRestWith_eq, costRestWith_eq]
  change _ ≤ val g c (· = true) (advWith sign parameter data
    ((simulateQ Memo.memoImpl (adversary.main ⟨data.root, parameter⟩)).run' Memo.emptyRecord) []) b'
  rw [StateT.run'_eq]
  exact memo_le g c sign parameter data hdet _ Memo.emptyRecord [] []
    ⟨fun m σ h => by simp [Memo.emptyRecord] at h, fun e => Iff.rfl, le_rfl⟩ b'

theorem avg_game (hcharge : ChargeLowers g c charge) (adversary : Adversary)
    (hnr : adversary.NoRepeat) (b : ℕ) :
    ∑' lows, Pr{let x ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[x = lows] *
        val g c (· = true) (costGameWith (Det.signCostDetWith lift charge parameter data
          (Det.joinTable lows data.steps)) parameter data adversary) b ≤
      val g c (· = true)
        (costGameWith (signCostSourceWith lift charge parameter data) parameter data adversary)
        b := by
  unfold costGameWith
  refine val_bind_le_avg g c _ _ _ _ _ (fun _ _ b' => ?_) b
  simp only [costRestWith_eq]
  exact avg_advDet g c lift charge parameter data hcharge _ _ [] [] (hnr _) b'

/-- Deterministic randomizers, memoized and averaged.

Take uniform base randomizers and the step halves of the public data.

The signer's reads are deterministic on the fixed function, and its charge never raises the win.

Then any adversary's game wins within budget at most as often as its memoizing fresh version. -/
theorem win_avg_le (hdet : Deterministic g c lift charge) (hcharge : ChargeLowers g c charge)
    (adversary : Adversary) (hnr : (Memo.memoAdv adversary).NoRepeat) (b : ℕ) :
    Pr{let x ← (do
        let lows ← ($ᵗ Det.LTable : ProbComp Det.LTable)
        costRun g c (cap (costGameWith (Det.signCostDetWith lift charge parameter data
          (Det.joinTable lows data.steps)) parameter data adversary) b))}[Reduce.Win x] ≤
      Pr{let x ← costRun g c (cap (costGameWith (signCostSourceWith lift charge parameter data)
        parameter data (Memo.memoAdv adversary)) b)}[Reduce.Win x] := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' lows, Pr{let x ← ($ᵗ Det.LTable : ProbComp Det.LTable)}[x = lows] *
          val g c (· = true) (costGameWith (Det.signCostDetWith lift charge parameter data
            (Det.joinTable lows data.steps)) parameter data (Memo.memoAdv adversary)) b :=
      tsum_le_tsum fun lows => mul_le_mul' le_rfl
        (memo_game_le g c _ parameter data (hdet.signCostDet parameter data _) adversary b)
    _ ≤ _ := avg_game g c lift charge parameter data hcharge _ hnr b

end Signer

end SphincsSecurity.Security.DetValue
