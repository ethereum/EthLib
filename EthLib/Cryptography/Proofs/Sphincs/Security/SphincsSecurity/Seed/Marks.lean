module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.HiddenOracle.Cost
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Seed.Guess

/-!
# Recorded inputs of a seed-naming length

An input that names a seed has 44 or 80 bytes.

The seed marks of a trace count its recorded raw inputs of those lengths.

A step records at most as many seed marks as it costs.

Fewer than `2^256` seed marks leave a seed that no recorded raw input names.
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

/-- Fewer than `2^256` inputs leave a seed that none of them names. -/
theorem exists_seed_avoiding (inputs : List HashInput) (hlength : inputs.length < 2 ^ 256) :
    ∃ seed : MasterSeed, ∀ input ∈ inputs, ¬SeedGuess.SeedHit input seed := by
  let named : Finset MasterSeed := (inputs.filterMap SeedGuess.parseSeed).toFinset
  have hcard : named.card < (Finset.univ : Finset MasterSeed).card := by
    rw [Finset.card_univ]
    calc named.card ≤ (inputs.filterMap SeedGuess.parseSeed).length := List.toFinset_card_le _
      _ ≤ inputs.length := List.length_filterMap_le _ _
      _ < 2 ^ 256 := hlength
      _ = Fintype.card MasterSeed := by simp
  obtain ⟨seed, -, hseed⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨seed, fun input hinput hhit => hseed ?_⟩
  have hparse := (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit
  simp only [named, List.mem_toFinset, List.mem_filterMap]
  exact ⟨input, hinput, hparse⟩

/-- Fewer than `2^256` seed marks leave a seed that no recorded raw input names. -/
theorem exists_seed_avoiding_entries (entries : List (HiddenCost.Entry HashInput))
    (hmarks : seedMarks entries < 2 ^ 256) :
    ∃ seed : MasterSeed, ∀ input, Sum.inl input ∈ entries → ¬SeedGuess.SeedHit input seed := by
  -- Only an input of a seed-naming length can name a seed.
  obtain ⟨seed, hseed⟩ := exists_seed_avoiding _ hmarks
  exact ⟨seed, fun input hinput hhit => hseed input (List.mem_filter.2
    ⟨List.mem_filterMap.mpr ⟨_, hinput, rfl⟩, decide_eq_true (seedHit_length hhit)⟩) hhit⟩

end SphincsSecurity.Security.HiddenBridge
