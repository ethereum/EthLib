module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.Rows

/-!
# The cost of a run with hidden rows

A source computation can also tick a cost, which stands for honest work done off the oracle.

A raw hash query costs one, a tick of `n` costs `n`, and private draws and reveals are free.

An honest read, a raw query of an honest party such as the signer, is free and unrecorded.

The trace records each raw query and each tick, so its cost is the cost of the run.
-/

@[expose] public section

open OracleComp OracleSpec
namespace SphincsSecurity.Security.HiddenCost

variable [Params]
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] Classical.propDecidable

/-- The raw input that an honest read stands for. -/
class HonestReads (H D : Type) where
  toInput : H → D

/-- No honest reads. -/
instance (D : Type) : HonestReads Empty D := ⟨Empty.elim⟩

/-- A raw input that an honest party reads.

The wrapper gives honest reads an input type of their own, apart from the raw input type. -/
structure HonestInput (D : Type) where
  /-- The raw input read. -/
  input : D

instance (D : Type) : HonestReads (HonestInput D) D := ⟨HonestInput.input⟩

/-- The hidden-row oracles, the ticks of honest work and the honest reads.

Honest reads take inputs of type `H`, which is empty by default.

The games pass the adversary's queries as raw queries.

A proof that uses honest reads must show that they are harmless. -/
abbrev SourceCostSpec (D R ι : Type) (H : Type := Empty) :=
  HiddenRows.SourceSpec D R ι + ((Nat →ₒ Unit) + (H →ₒ R))
abbrev Entry (D : Type) := D ⊕ Nat

def sourceCost {D R ι H : Type} : (SourceCostSpec D R ι H).Domain → Nat
  | .inl (.inr (.inl _)) => 1
  | .inr (.inl amount) => amount
  | _ => 0

def recorded {D R ι H : Type} : (SourceCostSpec D R ι H).Domain → List (Entry D)
  | .inl (.inr (.inl input)) => [.inl input]
  | .inr (.inl amount) => [.inr amount]
  | _ => []

omit [Params] in
/-- A source query has the same cost whatever the honest-read type. -/
theorem sourceCost_source {D R ι H H' : Type} (input : (HiddenRows.SourceSpec D R ι).Domain) :
    sourceCost (R := R) (H := H) (.inl input) = sourceCost (R := R) (H := H') (.inl input) := by
  rcases input with _ | _ | _ <;> rfl

def entryCost {D : Type} : Entry D → Nat
  | .inl _ => 1
  | .inr amount => amount

def traceCost {D : Type} (entries : List (Entry D)) : Nat := (entries.map entryCost).sum

omit [Params] in
theorem traceCost_append {D : Type} (left right : List (Entry D)) :
    traceCost (left ++ right) = traceCost left + traceCost right := by simp [traceCost]

omit [Params] in
theorem recorded_cost {D R ι H : Type} (input : (SourceCostSpec D R ι H).Domain) :
    traceCost (recorded input) = sourceCost input := by
  cases input with
  | inl input => cases input with
    | inl draw => rfl
    | inr input => cases input <;> rfl
  | inr input => cases input with
    | inl amount => simp [traceCost, recorded, entryCost, sourceCost]
    | inr honest => rfl

def tick {D R ι H : Type} (amount : Nat) : OracleComp (SourceCostSpec D R ι H) Unit :=
  liftM ((SourceCostSpec D R ι H).query (.inr (.inl amount)))

def reveal {D R ι H : Type} (coordinate : ι) : OracleComp (SourceCostSpec D R ι H) Digest :=
  liftM ((SourceCostSpec D R ι H).query (.inl (.inr (.inr coordinate))))

/-- An honest read: answered as the raw query that it stands for, at no cost. -/
def honestRead {D R ι H : Type} (honest : H) : OracleComp (SourceCostSpec D R ι H) R :=
  liftM ((SourceCostSpec D R ι H).query (.inr (.inr honest)))

/-- Ticks vanish, and an honest read becomes the raw query that it stands for. -/
def eraseQuery {D R ι H : Type} [HonestReads H D] :
    QueryImpl (SourceCostSpec D R ι H) (OracleComp (HiddenRows.SourceSpec D R ι)) where
  toFun
    | .inl input => liftM ((HiddenRows.SourceSpec D R ι).query input)
    | .inr (.inl _) => pure ()
    | .inr (.inr honest) =>
        liftM ((HiddenRows.SourceSpec D R ι).query (.inr (.inl (HonestReads.toInput honest))))

def erase {D R ι H α : Type} [HonestReads H D]
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (HiddenRows.SourceSpec D R ι) α := simulateQ eraseQuery computation

def trace {D R ι H α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (SourceCostSpec D R ι H) (α × List (Entry D)) :=
  OracleComp.construct (fun value => pure (value, []))
    (fun input _ next => do
      let value ← liftM ((SourceCostSpec D R ι H).query input)
      let result ← next value
      return (result.1, recorded input ++ result.2)) computation

omit [Params] in
theorem trace_pure {D R ι H α : Type} (value : α) :
    trace (pure value : OracleComp (SourceCostSpec D R ι H) α) = pure (value, []) := rfl

omit [Params] in
theorem trace_query_bind {D R ι H α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    trace (liftM ((SourceCostSpec D R ι H).query input) >>= next) =
      (liftM ((SourceCostSpec D R ι H).query input) >>= fun value =>
        (fun result => (result.1, recorded input ++ result.2)) <$> trace (next value)) := by
  change (liftM ((SourceCostSpec D R ι H).query input) >>= fun value =>
      trace (next value) >>= fun result => pure (result.1, recorded input ++ result.2)) = _
  simp only [bind_pure_comp]

/-- The run under a budget: it stops before an operation that costs more than the budget left. -/
def cap {D R ι H α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    Nat → OracleComp (SourceCostSpec D R ι H) (Option α) :=
  OracleComp.construct (fun value _ => pure (some value))
    (fun input _ next budget =>
      if sourceCost input ≤ budget then do
        let value ← liftM ((SourceCostSpec D R ι H).query input)
        next value (budget - sourceCost input)
      else pure none) computation

/-! ### Computations that fit a budget -/

section Fits

omit [Params]

variable {D R ι H : Type}

/-- No path of the computation costs more than the budget, so the budget cap never stops it. -/
def CostAtMost {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ) :
    Prop :=
  computation.IsQueryBound budget
    (fun input left => sourceCost (D := D) (R := R) (ι := ι) (H := H) input ≤ left)
    (fun input left => left - sourceCost (D := D) (R := R) (ι := ι) (H := H) input)

theorem costAtMost_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α)
    (budget : ℕ) :
    CostAtMost (liftM ((SourceCostSpec D R ι H).query input) >>= next) budget ↔
      sourceCost input ≤ budget ∧ ∀ r, CostAtMost (next r) (budget - sourceCost input) :=
  Iff.rfl

theorem CostAtMost.mono {α : Type} {computation : OracleComp (SourceCostSpec D R ι H) α}
    {budget budget' : ℕ} (h : CostAtMost computation budget) (hle : budget ≤ budget') :
    CostAtMost computation budget' :=
  PFunctor.FreeM.IsRollBound.mono_of_rel (· ≤ ·) (fun _ _ _ hb h => h.trans hb)
    (fun _ _ _ hb _ => Nat.sub_le_sub_right hb _) h hle

/-- With finite answer types, a computation has finitely many paths, so it fits some budget. -/
theorem exists_costAtMost [Fintype R] {α : Type}
    (computation : OracleComp (SourceCostSpec D R ι H) α) :
    ∃ budget, CostAtMost computation budget := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨0, isQueryBound_pure _ _ _ _⟩
  | query_bind input next ih =>
      choose bound hbound using ih
      refine ⟨sourceCost input + Finset.univ.sup bound, ?_⟩
      rw [costAtMost_query_bind]
      refine ⟨Nat.le_add_right _ _, fun r => CostAtMost.mono (hbound r) ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact Finset.le_sup (Finset.mem_univ r)

end Fits

end SphincsSecurity.Security.HiddenCost
