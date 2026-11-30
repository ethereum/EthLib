module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.SeedFreeGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.Outside

/-!
# A fixed-function run agrees with the stopped run until a hidden guess

Take the cost run of a hidden-row oracle on a fixed function.

It agrees with the stopped execution until an ordinary query names a canonical input still hidden.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open HiddenCost Stop GraphView HiddenGraph

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

section Generic

variable {D R A ι : Type} [Fintype ι]

omit [Params] [Fintype ι] in
theorem stopped_map {α β : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (outside : D → R) (g : α → β) (computation : OracleComp (HiddenRows.SourceSpec D R ι) α)
    (known : HiddenReveal.Knowledge ι) :
    HiddenRows.stopped model table outside (g <$> computation) known =
      Option.map g <$> HiddenRows.stopped model table outside computation known := by
  induction computation using OracleComp.inductionOn generalizing known with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind]
      cases input with
      | inl draw =>
          rw [HiddenRows.stopped_private, HiddenRows.stopped_private, map_bind]
          exact congrArg (fun k => liftM (unifSpec.query draw) >>= k)
              (funext fun value => ih value known)
      | inr input => cases input with
        | inr coordinate =>
            rw [HiddenRows.stopped_reveal, HiddenRows.stopped_reveal]
            exact ih _ _
        | inl bytes =>
            rw [HiddenRows.stopped_hash, HiddenRows.stopped_hash]
            cases model.parse bytes with
            | none => exact ih _ known
            | some query =>
                dsimp only
                split_ifs
                · simp
                · exact ih _ _
                · exact ih _ _

omit [Params] in
theorem probEvent_stopOr_map {α β : Type} (g : α → β) (bad : β → Prop)
    (program : ProbComp (Option α)) :
    Pr{let x ← Option.map g <$> program}[(HiddenReveal.StopOr bad) x] =
      Pr{let x ← program}[(HiddenReveal.StopOr (bad ∘ g)) x] := by
  rw [prEvent_map]
  exact prEvent_congr _ _ _ fun result => by cases result <;> exact Iff.rfl

end Generic

variable {A : Type}

/-- The erased trace of a query then a continuation. -/
theorem erase_trace_query_bind {H : Type} [HonestReads H HashInput] {α : Type}
    (input : (CostSpec H).Domain) (next : (CostSpec H).Range input → OracleComp (CostSpec H) α) :
    erase (trace (liftM ((CostSpec H).query input) >>= next)) =
      eraseQuery input >>= fun value =>
        (fun result => (result.1, recorded input ++ result.2)) <$>
          erase (trace (next value)) := by
  rw [trace_query_bind, erase, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_map]
  rfl

/-- One hash query, answered in the fixed-function run and stopped in the hidden-row run.

If each continuation of the run is bounded by its stopped continuation, so is the whole step. -/
private theorem costRun_le_stopped_hash {α : Type}
    (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    (table : HiddenGraph.Table) (outside : HashInput → HashOutput)
    (known : HiddenReveal.Knowledge Coordinate) (hknown : HiddenRows.KnownAgrees table known)
    (bytes : HashInput) (entries : List (Entry HashInput))
    (run : HashOutput → ProbComp (α × List (Entry HashInput)))
    (rest : HashOutput → OracleComp (HiddenRows.SourceSpec HashInput HashOutput Coordinate)
      (α × List (Entry HashInput)))
    (event : α × List (Entry HashInput) → Prop)
    (ih : ∀ value known, HiddenRows.KnownAgrees table known →
      ∀ event : α × List (Entry HashInput) → Prop, Pr{let x ← run value}[event x] ≤
        Pr{let x ← HiddenRows.stopped model table outside (rest value) known}[
          (HiddenReveal.StopOr event) x]) :
    Pr{let x ← (pure (HiddenRows.answer model table outside bytes) >>= fun answer =>
        (fun result => (result.1, entries ++ result.2)) <$> run answer)}[event x] ≤
      Pr{let x ← HiddenRows.stopped model table outside
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput Coordinate).query
            (.inr (.inl bytes))) >>= fun value =>
              (fun result => (result.1, entries ++ result.2)) <$> rest value)
          known}[(HiddenReveal.StopOr event) x] := by
  rw [HiddenRows.stopped_hash, pure_bind]
  cases hp : model.parse bytes with
  | none =>
      dsimp only
      rw [stopped_map, probEvent_stopOr_map, prEvent_map]
      exact ih _ known hknown _
  | some query =>
      dsimp only
      split_ifs with hstop hcanonical
      · simp [HiddenReveal.StopOr]
      · rw [stopped_map, probEvent_stopOr_map, prEvent_map]
        exact ih _ _ (hknown.reveal _) _
      · rw [stopped_map, probEvent_stopOr_map, prEvent_map]
        exact ih _ known hknown _

/-- The two runs are identical until a hidden guess, for knowledge that agrees with the table.

The chance of an event in the fixed-function run is at most a chance in the stopped execution.

That is the chance that the execution stops or that the event holds. -/
theorem costRun_le_stopped {H : Type} [HonestReads H HashInput] {α : Type}
    (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    (table : HiddenGraph.Table) (outside : HashInput → HashOutput)
    (computation : OracleComp (CostSpec H) α) (known : HiddenReveal.Knowledge Coordinate)
    (hknown : HiddenRows.KnownAgrees table known) (event : α × List (Entry HashInput) → Prop) :
    Pr{let x ← costRun (HiddenRows.answer model table outside) table computation}[event x] ≤
      Pr{let x ← HiddenRows.stopped model table outside
           (erase (trace computation)) known}[(HiddenReveal.StopOr event) x] := by
  induction computation using OracleComp.inductionOn generalizing known event with
  | pure value =>
      rw [costRun_pure]
      change _ ≤ Pr{let x ← (pure (some (value, [])) : ProbComp _)}[(HiddenReveal.StopOr event) x]
      simp [HiddenReveal.StopOr]
  | query_bind input next ih =>
      rw [costRun_query_bind, erase_trace_query_bind]
      rcases input with (draw | (bytes | coordinate)) | (amount | honest)
      · change _ ≤ Pr{let x ← (HiddenRows.stopped model table outside
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput Coordinate).query (.inl draw)) >>= _)
              known)}[(HiddenReveal.StopOr event) x]
        rw [HiddenRows.stopped_private]
        simp only [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_le_tsum fun value => mul_le_mul' le_rfl ?_
        rw [stopped_map, probEvent_stopOr_map, prEvent_map]
        exact ih value known hknown _
      · exact costRun_le_stopped_hash model table outside known hknown bytes _ _ _ event ih
      · change _ ≤ Pr{let x ← (HiddenRows.stopped model table outside
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput Coordinate).query
              (.inr (.inr coordinate))) >>= _) known)}[(HiddenReveal.StopOr event) x]
        rw [HiddenRows.stopped_reveal]
        change Pr{let x ← pure (table coordinate) >>= _}[event x] ≤ _
        rw [pure_bind, stopped_map, probEvent_stopOr_map, prEvent_map]
        exact ih _ _ (hknown.reveal coordinate) _
      · change Pr{let x ← pure () >>= _}[event x] ≤
          Pr{let x ← HiddenRows.stopped model table outside
               (pure () >>= _) known}[(HiddenReveal.StopOr event) x]
        rw [pure_bind, pure_bind, stopped_map, probEvent_stopOr_map, prEvent_map]
        exact ih () known hknown _
      -- An honest read is answered and stopped as the hash query of its raw input.
      · exact costRun_le_stopped_hash model table outside known hknown (HonestReads.toInput honest)
          _ _ _ event ih

end SphincsSecurity.Security.HiddenBridge
