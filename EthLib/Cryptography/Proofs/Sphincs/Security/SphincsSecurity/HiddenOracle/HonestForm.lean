module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.Cost

/-!
# The honest form of a charged computation

The honest form asks each raw hash query as an honest read of the same input.

Its ticks vanish, its draws and reveals stay, and an honest read is read again by its input.

A query map that keeps draws and reveals leaves lifted coin computations and reveals unchanged.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.HiddenCost

variable {D R ι H H' : Type}

/-- A query map between cost interfaces that keeps private draws and reveals. -/
structure KeepsPrivate
    (φ : QueryImpl (SourceCostSpec D R ι H) (OracleComp (SourceCostSpec D R ι H'))) : Prop where
  /-- A private draw stays the same draw. -/
  draw : ∀ n, φ (.inl (.inl n)) = liftM ((SourceCostSpec D R ι H').query (.inl (.inl n)))
  /-- A reveal stays the same reveal. -/
  reveal : ∀ coordinate,
    φ (.inl (.inr (.inr coordinate))) = reveal (D := D) (R := R) (H := H') coordinate

section Keeps

variable {φ : QueryImpl (SourceCostSpec D R ι H) (OracleComp (SourceCostSpec D R ι H'))}

/-- A map that keeps draws keeps every lifted coin computation. -/
theorem KeepsPrivate.simulateQ_liftM (h : KeepsPrivate φ) {α : Type} (computation : ProbComp α) :
    simulateQ φ (liftM computation : OracleComp (SourceCostSpec D R ι H) α) =
      (liftM computation : OracleComp (SourceCostSpec D R ι H') α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, simulateQ_pure]
  | query_bind draw next ih =>
      simp only [liftM_bind, simulateQ_bind]
      have hq : simulateQ φ (liftM (liftM (unifSpec.query draw) : ProbComp _) :
          OracleComp (SourceCostSpec D R ι H) _) =
          (liftM (liftM (unifSpec.query draw) : ProbComp _) :
            OracleComp (SourceCostSpec D R ι H') _) := by
        change simulateQ φ (liftM ((SourceCostSpec D R ι H).query (.inl (.inl draw)))) = _
        rw [simulateQ_spec_query, h.draw]
        rfl
      rw [hq]
      exact bind_congr ih

/-- A map that keeps reveals keeps each reveal. -/
theorem KeepsPrivate.simulateQ_reveal (h : KeepsPrivate φ) (coordinate : ι) :
    simulateQ φ (HiddenCost.reveal (D := D) (R := R) (H := H) coordinate) =
      HiddenCost.reveal (D := D) (R := R) (H := H') coordinate := by
  rw [HiddenCost.reveal, simulateQ_spec_query, h.reveal]

end Keeps

/-! ### The honest form -/

/-- The honest form of a query: a raw query becomes an honest read, and a tick vanishes.

Draws and reveals stay, and an honest read becomes an honest read of its input. -/
def toHonest [HonestReads H D] :
    QueryImpl (SourceCostSpec D R ι H) (OracleComp (SourceCostSpec D R ι (HonestInput D))) where
  toFun
    | .inl (.inl draw) => liftM ((SourceCostSpec D R ι (HonestInput D)).query (.inl (.inl draw)))
    | .inl (.inr (.inl bytes)) => honestRead (D := D) (R := R) (ι := ι) ⟨bytes⟩
    | .inl (.inr (.inr coordinate)) => reveal (D := D) (R := R) (H := HonestInput D) coordinate
    | .inr (.inl _) => pure ()
    | .inr (.inr honest) =>
        honestRead (D := D) (R := R) (ι := ι) ⟨HonestReads.toInput honest⟩

variable [HonestReads H D]

theorem keepsPrivate_toHonest : KeepsPrivate (toHonest (D := D) (R := R) (ι := ι) (H := H)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The honest form of a raw hash computation reads each of its inputs honestly. -/
theorem simulateQ_toHonest_liftM {α : Type} (computation : OracleComp (D →ₒ R) α) :
    simulateQ (toHonest (ι := ι) (H := H))
        (liftM computation : OracleComp (SourceCostSpec D R ι H) α) =
      simulateQ ⟨fun bytes => honestRead (D := D) (R := R) (ι := ι) ⟨bytes⟩⟩ computation :=
  QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun bytes => by
    change simulateQ toHonest
      (liftM ((SourceCostSpec D R ι H).query (.inl (.inr (.inl bytes))))) = _
    rw [simulateQ_spec_query]
    rfl) computation

/-- The honest form of a tick does nothing. -/
theorem simulateQ_toHonest_tick (amount : ℕ) :
    simulateQ (toHonest (D := D) (R := R) (ι := ι) (H := H)) (tick amount) = pure () := by
  rw [tick, simulateQ_spec_query]
  rfl

/-- The honest form fits every budget, since none of its queries costs anything. -/
theorem costAtMost_toHonest {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) :
    CostAtMost (simulateQ (toHonest (D := D) (R := R) (ι := ι)) computation) budget := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact isQueryBound_pure _ _ _ _
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      rcases input with (draw | bytes | coordinate) | (amount | honest) <;>
        first | exact ih () | exact (costAtMost_query_bind _ _ _).2 ⟨Nat.zero_le _, ih⟩

end SphincsSecurity.Security.HiddenCost
