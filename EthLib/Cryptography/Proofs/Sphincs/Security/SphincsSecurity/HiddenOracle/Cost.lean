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
    QueryImpl (SourceCostSpec D R ι H) (OracleComp (HiddenRows.SourceSpec D R ι))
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

end SphincsSecurity.Security.HiddenCost
