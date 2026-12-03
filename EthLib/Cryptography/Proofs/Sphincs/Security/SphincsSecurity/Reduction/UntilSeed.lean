module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.PreparedSample

/-!
# Identical until a marked input

This module runs the graph-view game on a fixed answer function and records its cost trace.

Answer functions that agree off the marked inputs give runs identical until a marked input.

Runs within a budget are runs of the capped program.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.Stop

variable [Params]

open Completeness HiddenCost GraphView

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Honest

variable {H : Type} [HonestReads H HashInput]

/-- Private draws are uniform, hash queries read a fixed function and reveals read a fixed table.

Ticks of honest work return at once, and the trace keeps their cost.

An honest read reads the fixed function at its raw input. -/
noncomputable def fixedCostP (f : HashInput → HashOutput) (table : HiddenGraph.Table) :
    QueryImpl (CostSpec H) ProbComp where
  toFun
    | .inl (.inl draw) => liftM (unifSpec.query draw)
    | .inl (.inr (.inl input)) => pure (f input)
    | .inl (.inr (.inr coordinate)) => pure (table coordinate)
    | .inr (.inl _) => pure ()
    | .inr (.inr honest) => pure (f (HonestReads.toInput honest))

noncomputable def costRun {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp (CostSpec H) α) : ProbComp (α × List (Entry HashInput)) :=
  simulateQ (fixedCostP f table) (trace computation)

theorem costRun_pure {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (value : α) :
    costRun f table (pure value : OracleComp (CostSpec H) α) = pure (value, []) := by
  simp [costRun, trace_pure]

theorem costRun_query_bind {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (input : (CostSpec H).Domain) (next : (CostSpec H).Range input → OracleComp (CostSpec H) α) :
    costRun f table (liftM ((CostSpec H).query input) >>= next) =
      fixedCostP f table input >>= fun answer =>
        (fun result => (result.1, recorded input ++ result.2)) <$>
          costRun f table (next answer) := by
  rw [costRun, trace_query_bind, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_map, costRun]

/-- The base handler underneath the cost writer. -/
noncomputable def fixedCostBase (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl (CostSpec H) ProbComp where
  toFun
    | .inl request => GraphView.fixedSource f table request
    | .inr (.inl _) => pure ()
    | .inr (.inr honest) => GraphView.fixedSource f table (.inr (.inl (HonestReads.toInput honest)))

omit [HonestReads H HashInput] in
/-- Writer cost is the cost of the recorded trace. -/
theorem run_withAddCost_trace {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (impl : QueryImpl (CostSpec H) m) (computation : OracleComp (CostSpec H) α) :
    (simulateQ (impl.withAddCost sourceCost) computation).run =
      (fun result => (result.1, Multiplicative.ofAdd (traceCost result.2))) <$>
        simulateQ impl (trace computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [trace_pure, traceCost]
  | query_bind input next ih =>
      rw [trace_query_bind, simulateQ_bind, simulateQ_bind, simulateQ_spec_query,
        simulateQ_spec_query, WriterT.run_bind, QueryImpl.withAddCost_apply]
      simp only [WriterT.run_bind, map_bind, simulateQ_map, ih]
      simp [map_eq_bind_pure_comp, bind_assoc, traceCost_append,
        recorded_cost, ← ofAdd_add]

theorem fixedCostBase_eq (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    fixedCostBase (H := H) f table = fixedCostP f table := by
  ext1 input
  rcases input with (draw | (bytes | coordinate)) | (amount | honest) <;> rfl

theorem evalDist_fixedCostSource {α : Type} (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table)
    (computation : OracleComp (CostSpec H) α) :
    (simulateQ (fixedCostSource f table) computation).run =
      (fun result => (result.1, Multiplicative.ofAdd (traceCost result.2))) <$>
        costRun f table computation := by
  rw [show fixedCostSource f table = (fixedCostBase f table).withAddCost sourceCost from rfl,
    run_withAddCost_trace, fixedCostBase_eq, costRun]

/-! ### Identical until a marked ordinary input -/

/-- Some ordinary input of the trace satisfies the marker. -/
def Hits (marked : HashInput → Prop) (entries : List (Entry HashInput)) : Prop :=
  ∃ input, Sum.inl input ∈ entries ∧ marked input

/-- The query is not an honest read of a marked input. -/
def HonestAvoids (marked : HashInput → Prop) : (CostSpec H).Domain → Prop
  | .inr (.inr honest) => ¬marked (HonestReads.toInput honest)
  | _ => True

omit [HonestReads H HashInput] in
/-- Without honest reads, every query avoids every marked input. -/
theorem honestAvoids_empty (marked : HashInput → Prop) (input : CostSpec.Domain) :
    HonestAvoids marked input := by
  rcases input with _ | (_ | honest)
  · trivial
  · trivial
  · exact honest.elim

omit [HonestReads H HashInput] in
theorem hits_append_recorded (marked : HashInput → Prop) (input : (CostSpec H).Domain)
    (entries : List (Entry HashInput))
    (hinput : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes) :
    Hits marked (recorded input ++ entries) ↔ Hits marked entries := by
  constructor
  · rintro ⟨bytes, hmem, hmarked⟩
    rw [List.mem_append] at hmem
    rcases hmem with hrec | htail
    · rcases input with (draw | (other | coordinate)) | (amount | honest) <;>
        simp [recorded] at hrec
      subst other
      exact absurd hmarked (hinput bytes rfl)
    · exact ⟨bytes, htail, hmarked⟩
  · rintro ⟨bytes, hmem, hmarked⟩
    exact ⟨bytes, List.mem_append_right _ hmem, hmarked⟩

/-- Let two answer functions agree off the marked inputs.

Let the computation read no marked input honestly.

An event under the first has at most its probability under the second plus the hit probability.

The hit probability is measured on the run with the second function. -/
theorem probEvent_costRun_le {α : Type} (f f₀ : HashInput → HashOutput) (table : HiddenGraph.Table)
    (marked : HashInput → Prop) (hagree : ∀ input, ¬marked input → f input = f₀ input)
    (computation : OracleComp (CostSpec H) α)
    (hhonest : computation.AllQueriesSatisfy (HonestAvoids marked))
    (event : α × List (Entry HashInput) → Prop) :
    Pr{let x ← costRun f table computation}[event x] ≤
      Pr{let x ← costRun f₀ table computation}[event x] +
        Pr{let result ← costRun f₀ table computation}[Hits marked result.2] := by
  induction computation using OracleComp.inductionOn generalizing event with
  | pure value => simp [costRun_pure]
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := (allQueriesSatisfy_query_bind_iff input next _).1 hhonest
      by_cases hmarked : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes
      · obtain ⟨bytes, rfl, hbytes⟩ := hmarked
        have hone : Pr{let result ← costRun f₀ table (liftM ((CostSpec H).query
            (.inl (.inr (.inl bytes)))) >>= next)}[Hits marked result.2] = 1 := by
          rw [OracleComp.prEvent_eq_one_iff]
          intro result hresult
          rw [costRun_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨answer, _, hmap⟩ := hresult
          rw [support_map] at hmap
          obtain ⟨tail, _, rfl⟩ := hmap
          exact ⟨bytes, by simp [recorded], hbytes⟩
        rw [hone]
        exact (prEvent_le_one _).trans (le_add_self)
      · have hsame : fixedCostP f table input = fixedCostP f₀ table input := by
          rcases input with (draw | (bytes | coordinate)) | (amount | honest)
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => hmarked ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
          · simp only [fixedCostP]
            rw [hagree _ hinput]
        have hnot : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => hmarked ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        rw [← tsum_add]
        refine tsum_le_tsum (fun answer => ?_)
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        have h := ih answer (hnext answer) (event ∘ fun result : α × List (Entry HashInput) =>
          (result.1, recorded input ++ result.2))
        simp only [hits_append_recorded marked input _ hnot]
        exact h

/-! ### Capping the original budget -/

omit [HonestReads H HashInput] in
theorem cap_pure' {α : Type} (value : α) (budget : Nat) :
    cap (pure value : OracleComp (CostSpec H) α) budget = pure (some value) := rfl

omit [HonestReads H HashInput] in
theorem cap_query_bind' {α : Type} (input : (CostSpec H).Domain)
    (next : (CostSpec H).Range input → OracleComp (CostSpec H) α) (budget : Nat) :
    cap (liftM ((CostSpec H).query input) >>= next) budget =
      if sourceCost input ≤ budget then
        liftM ((CostSpec H).query input) >>= fun value =>
          cap (next value) (budget - sourceCost input)
      else pure none := rfl

omit [HonestReads H HashInput] in
/-- The capped program makes only queries of the program. -/
theorem allQueriesSatisfy_cap {α : Type} {P : (CostSpec H).Domain → Prop}
    (computation : OracleComp (CostSpec H) α) (h : computation.AllQueriesSatisfy P)
    (budget : Nat) : (cap computation budget).AllQueriesSatisfy P := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := (allQueriesSatisfy_query_bind_iff input next P).1 h
      rw [cap_query_bind']
      split
      · exact (allQueriesSatisfy_query_bind_iff _ _ _).2
          ⟨hinput, fun value => ih value (hnext value) _⟩
      · exact allQueriesSatisfy_pure _ _

/-- Runs within the budget are runs of the capped program. -/
theorem probEvent_costRun_le_cap {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp (CostSpec H) α) (budget : Nat) (event : α → Prop) :
    Pr{let result ← costRun f table computation}[event result.1 ∧ traceCost result.2 ≤ budget] ≤
      Pr{let result ← costRun f table (cap computation budget)}[∃ value,
        result.1 = some value ∧ event value] := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value =>
      rw [cap_pure', costRun_pure, costRun_pure]
      simp [traceCost]
  | query_bind input next ih =>
      rw [cap_query_bind']
      split
      · rename_i hcost
        rw [costRun_query_bind, costRun_query_bind]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine tsum_le_tsum (fun answer => mul_le_mul' le_rfl ?_)
        refine le_trans (prEvent_mono_of_support _ _ _ ?_) (ih answer (budget - sourceCost input))
        intro result _ hresult
        refine ⟨hresult.1, ?_⟩
        have h : traceCost (recorded input ++ result.2) ≤ budget := hresult.2
        rw [traceCost_append, recorded_cost] at h
        omega
      · rename_i hcost
        rw [costRun_query_bind]
        simp only [OracleComp.prEvent_bind_eq_tsum, prEvent_map]
        refine le_trans (le_of_eq ?_) bot_le
        refine tsum_eq_zero_iff.2 (fun answer => ?_)
        rw [mul_eq_zero]
        right
        rw [OracleComp.prEvent_eq_zero_iff]
        intro result _ hresult
        have h : traceCost (recorded input ++ result.2) ≤ budget := hresult.2
        rw [traceCost_append, recorded_cost] at h
        omega

end Honest

end SphincsSecurity.Security.Stop
