module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.Cost
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Seed.Guess

/-!
# Recorded inputs of a seed-naming length

An input that names a seed has 44 or 80 bytes.

The seed marks of a trace count its recorded raw inputs of those lengths.

A step records at most as many seed marks as it costs.
-/

@[expose] public section

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

/-- The input has the length of an input that names a seed: 44 or 80 bytes. -/
def SeedInputLength (input : HashInput) : Prop := input.length = 44 ∨ input.length = 80

instance : DecidablePred SeedInputLength := fun input =>
  inferInstanceAs (Decidable (input.length = 44 ∨ input.length = 80))

/-- An input that names a seed has a seed-naming length. -/
theorem seedHit_length {input : HashInput} {seed : MasterSeed}
    (h : SeedGuess.SeedHit input seed) : SeedInputLength input := by
  rcases h with ⟨parameter, domain, rfl⟩ | ⟨domain, rfl⟩
  · exact Or.inr (keygenHashInput_length _ _ _)
  · exact Or.inl (keySeedInput_length _ _)

/-- The recorded raw inputs, in order. -/
def rawInputs (entries : List (HiddenCost.Entry HashInput)) : List HashInput :=
  entries.filterMap fun entry => match entry with
    | .inl input => some input
    | .inr _ => none

/-- The number of recorded raw inputs of a seed-naming length. -/
def seedMarks (entries : List (HiddenCost.Entry HashInput)) : ℕ :=
  ((rawInputs entries).filter fun input => decide (SeedInputLength input)).length

omit [Params] in
/-- The seed marks of two traces in a row add up. -/
theorem seedMarks_append (left right : List (HiddenCost.Entry HashInput)) :
    seedMarks (left ++ right) = seedMarks left + seedMarks right := by
  simp only [seedMarks, rawInputs, List.filterMap_append, List.filter_append, List.length_append]

omit [Params] in
/-- The seed marks are at most the recorded raw inputs. -/
theorem seedMarks_le (entries : List (HiddenCost.Entry HashInput)) :
    seedMarks entries ≤ (rawInputs entries).length :=
  List.length_filter_le _ _

omit [Params] in
/-- A step records at most as many seed marks as it costs. -/
theorem seedMarks_recorded_le {R ι H : Type}
    (input : (HiddenCost.SourceCostSpec HashInput R ι H).Domain) :
    seedMarks (HiddenCost.recorded input) ≤ HiddenCost.sourceCost input := by
  rcases input with (draw | bytes | coordinate) | (amount | honest)
  · exact Nat.zero_le _
  · simp only [HiddenCost.recorded, HiddenCost.sourceCost, seedMarks, rawInputs,
      List.filterMap_cons, List.filterMap_nil]
    exact List.length_filter_le _ _
  · exact Nat.zero_le _
  · simp [HiddenCost.recorded, seedMarks, rawInputs]
  · exact Nat.zero_le _

end SphincsSecurity.Security.HiddenBridge
