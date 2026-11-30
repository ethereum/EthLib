module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.Interpreter

/-!
# The interpreted honest form

At a budget that a computation fits, its honest form's result, reveals and state have its law.

So bounds that read only these transfer to the honest form, which records no trace.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenDebt

open HiddenCost HiddenOutside

variable {D R A ι : Type} {H : Type}

/-! ### The coupling -/

variable [HonestReads H D] [SampleableType R] (tg : Targeting D R ι) (initial : Cache D R)
  (model : HiddenRows.Model D R A ι)

/-- The result, the reveals and the final state of an interpreted run. -/
def runProj {α : Type} (out : Run D ι α × DebtState D R ι) :
    (Option α × List ι) × DebtState D R ι :=
  ((out.1.1, out.1.2.1), out.2)

omit [SampleableType R] in
theorem map_runProj_prefix {α : Type} (reveals : List ι) (entries : List (Entry D))
    (touches : List (D × Bool)) (run : ProbComp (Run D ι α × DebtState D R ι)) :
    runProj <$> ((fun out : Run D ι α × DebtState D R ι =>
        ((out.1.1, reveals ++ out.1.2.1, entries ++ out.1.2.2.1, touches ++ out.1.2.2.2),
          out.2)) <$> run) =
      (fun p : (Option α × List ι) × DebtState D R ι => ((p.1.1, reveals ++ p.1.2), p.2)) <$>
        (runProj <$> run) := by
  simp only [Functor.map_map]
  rfl

/-- At a budget the computation fits, the honest form's result, reveals and state have the same law.

The honest form's budget does not matter, since none of its queries costs anything. -/
theorem interp_toHonest {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget, CostAtMost computation budget → ∀ honestBudget state,
      runProj <$> interp tg initial model (simulateQ toHonest computation) honestBudget state =
        runProj <$> interp tg initial model computation budget state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget _ honestBudget state
      rw [simulateQ_pure, interp_pure, interp_pure]
  | query_bind input next ih =>
      intro budget hcost honestBudget state
      rw [costAtMost_query_bind] at hcost
      rw [simulateQ_bind, simulateQ_spec_query, interp_query_bind, ite_eq_left hcost.1, map_bind]
      rcases input with (draw | bytes | coordinate) | (amount | honest)
      · change runProj <$> interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inl (.inl draw))) >>= _)
          honestBudget state = _
        rw [interp_free_query_bind tg initial model
          (.inl (.inl draw)) rfl, map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix, ih r.1 _ (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inr (.inr ⟨bytes⟩))) >>= _)
          honestBudget state = _
        rw [interp_free_query_bind tg initial model
          (.inr (.inr (HonestInput.mk bytes))) rfl, map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix, ih r.1 _ (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inl (.inr (.inr coordinate))))
            >>= _) honestBudget state = _
        rw [interp_free_query_bind tg initial model
          (.inl (.inr (.inr coordinate))) rfl, map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix, ih r.1 _ (hcost.2 r.1)]
        rfl
      · change runProj <$> interp tg initial model (pure () >>= _) honestBudget state = _
        rw [pure_bind]
        change _ = (pure ((), state) : ProbComp _) >>= _
        rw [pure_bind, map_runProj_prefix, ih () _ (hcost.2 ()) honestBudget state]
        exact (id_map _).symm
      · change runProj <$> interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query
            (.inr (.inr ⟨HonestReads.toInput honest⟩))) >>= _) honestBudget state = _
        rw [interp_free_query_bind tg initial model
          (.inr (.inr (HonestInput.mk (HonestReads.toInput honest)))) rfl, map_bind]
        refine bind_congr fun r => ?_
        rw [map_runProj_prefix, map_runProj_prefix, ih r.1 _ (hcost.2 r.1)]
        rfl

/-- The interpreted honest form records an empty trace and an empty touch list. -/
theorem interp_toHonest_trace_eq_nil {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ honestBudget state,
      ∀ out ∈ support (interp tg initial model (simulateQ toHonest computation) honestBudget state),
        out.1.2.2.1 = [] ∧ out.1.2.2.2 = [] := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro honestBudget state out hout
      rw [simulateQ_pure, interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact ⟨rfl, rfl⟩
  | query_bind input next ih =>
      intro honestBudget state out hout
      rw [simulateQ_bind, simulateQ_spec_query] at hout
      rcases input with (draw | bytes | coordinate) | (amount | honest)
      · change out ∈ support (interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inl (.inl draw))) >>= _)
          honestBudget state) at hout
        rw [interp_free_query_bind tg initial model
          (.inl (.inl draw)) rfl, support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inr (.inr ⟨bytes⟩))) >>= _)
          honestBudget state) at hout
        rw [interp_free_query_bind tg initial model
          (.inr (.inr (HonestInput.mk bytes))) rfl, support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inl (.inr (.inr coordinate))))
            >>= _) honestBudget state) at hout
        rw [interp_free_query_bind tg initial model
          (.inl (.inr (.inr coordinate))) rfl, support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho
      · change out ∈ support (interp tg initial model (pure () >>= _) honestBudget state) at hout
        rw [pure_bind] at hout
        exact ih () _ _ out hout
      · change out ∈ support (interp tg initial model
          (liftM ((SourceCostSpec D R ι (HonestInput D)).query
            (.inr (.inr ⟨HonestReads.toInput honest⟩))) >>= _) honestBudget state) at hout
        rw [interp_free_query_bind tg initial model
          (.inr (.inr (HonestInput.mk (HonestReads.toInput honest)))) rfl, support_bind] at hout
        obtain ⟨r, -, hout⟩ := Set.mem_iUnion₂.1 hout
        rw [support_map] at hout
        obtain ⟨o, ho, rfl⟩ := hout
        exact ih r.1 _ _ o ho

/-- A weighted sum over the honest form's run equals that sum over the run at a fitting budget.

The weight reads only the result, the reveals and the final state. -/
theorem tsum_interp_toHonest {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) (hbudget : CostAtMost computation budget)
    (G : (Option α × List ι) × DebtState D R ι → ℝ≥0∞) (honestBudget : ℕ)
    (state : DebtState D R ι) :
    ∑' out, Pr{let x ← (interp tg initial model (simulateQ toHonest computation) honestBudget
        state)}[x = out] * G (runProj out) =
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        G (runProj out) := by
  rw [← OracleComp.tsum_prEvent_map_mul _ runProj G, ← OracleComp.tsum_prEvent_map_mul _ runProj G,
    interp_toHonest tg initial model computation budget hbudget honestBudget state]

/-- Each outcome of the honest form's run agrees with an outcome of the run at a fitting budget.

They agree on the result, the reveals and the final state. -/
theorem mem_support_interp_toHonest {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ)
    (hbudget : CostAtMost computation budget) (honestBudget : ℕ) (state : DebtState D R ι)
    (out : Run D ι α × DebtState D R ι)
    (hout : out ∈ support (interp tg initial model (simulateQ toHonest computation) honestBudget
      state)) :
    ∃ out' ∈ support (interp tg initial model computation budget state),
      runProj out' = runProj out := by
  have h : runProj out ∈
      support (runProj <$> interp tg initial model computation budget state) := by
    rw [← interp_toHonest tg initial model computation budget hbudget honestBudget state,
      support_map]
    exact ⟨out, hout, rfl⟩
  rw [support_map] at h
  exact h

end SphincsSecurity.Security.HiddenDebt
