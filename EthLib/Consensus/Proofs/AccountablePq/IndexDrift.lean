module

public import EthLib.Consensus.Proofs.AccountablePq.QuorumIndices

/-!
# Drift counted by index

Two branches that split before PQ name one validator by one index of the registry at the split.

Its key can differ between the branches after the upgrade, so the drift is weighed by index.

The weight of an index is the effective balance of its validator, or zero past the registry.

The slashed flag is read at the index.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The validator at index `i` is slashed. -/
def SlashedIndex {fork : Fork} (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  ∃ v, s.validators.data[i.toNat]? = some v ∧ v.slashed = true

/-- The indices of the unslashed validators active at the current or at the previous epoch. -/
noncomputable def recentIndices {fork : Fork} (s : BeaconState preset fork) :
    Finset ValidatorIndex := by
  classical
  exact ((getActiveValidatorIndices s (getCurrentEpoch s)).toFinset ∪
    (getActiveValidatorIndices s (getPreviousEpoch s)).toFinset).filter (¬ SlashedIndex s ·)

/-- A recent index lies inside the registry. -/
theorem lt_size_of_mem_recentIndices {fork : Fork} {s : BeaconState preset fork}
    {i : ValidatorIndex} (member : i ∈ recentIndices s) : i.toNat < s.validators.data.size := by
  classical
  rcases Finset.mem_union.mp (Finset.mem_filter.mp member).1 with h | h <;>
    exact lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp h)

/-- The stake of the recent indices that are not active at the current epoch. -/
noncomputable def indexBoundaryStake (y : ForkedBeaconState preset) : Nat :=
  Models.stake (indexWeight y.state)
    (recentIndices y.state \ (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset)

open Classical in
/-- Loss, gain and boundary drift by index, measured against a reference set of indices.

Loss counts twice, gain once and boundary stake twice, as in the drift weighed by key. -/
noncomputable def indexDriftOn (reference : Finset ValidatorIndex)
    (x y : ForkedBeaconState preset) : Nat :=
  2 * (∑ i ∈ reference.filter (¬ SlashedIndex y.state ·),
    (indexWeight x.state i -
      Models.supported (recentIndices y.state) (indexWeight y.state) i)) +
    (∑ i ∈ recentIndices y.state, (indexWeight y.state i -
      Models.supported reference (indexWeight x.state) i)) + 2 * indexBoundaryStake y

/-- An unslashed active index is not slashed. -/
theorem not_slashedIndex_of_mem_unslashedIndices {fork : Fork} {s : BeaconState preset fork}
    {i : ValidatorIndex} (member : i ∈ unslashedIndices s) : ¬ SlashedIndex s i := by
  classical
  obtain ⟨-, v, found, fresh⟩ := Finset.mem_filter.mp member
  rintro ⟨u, found', slashed⟩
  rw [found, Option.some.injEq] at found'
  subst found'
  rw [fresh] at slashed
  cases slashed

/-- The unslashed active indices are recent. -/
theorem unslashedIndices_subset_recentIndices {fork : Fork} (s : BeaconState preset fork) :
    unslashedIndices s ⊆ recentIndices s := by
  classical
  intro i member
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp member).1, ?_⟩
  exact not_slashedIndex_of_mem_unslashedIndices member

/-- The indices counted for a link are recent at the state that counts them. -/
private theorem counted_subset_recentIndices {fork : Fork} {state : BeaconState preset fork}
    {votes : Set (ValidatorIndex × AttestationData)} (pending : PendingVoted config votes state)
    (later : GENESIS_EPOCH + 1 < getCurrentEpoch state) (current : Bool) (target : Checkpoint)
    (targetEpoch : target.epoch =
      if current then getCurrentEpoch state else getPreviousEpoch state)
    {indices : List ValidatorIndex} (counted : targetIndices config state target.epoch =
      .ok indices) :
    indices.toFinset ⊆ recentIndices state := by
  classical
  intro i member
  obtain ⟨active, v, found, fresh⟩ :=
    counted_indices_recent pending later current target targetEpoch counted i
      (List.mem_toFinset.mp member)
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · cases current
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr active)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr active)
  · rintro ⟨u, found', slashed⟩
    rw [getValidator_eq_ok_iff.mp found, Option.some.injEq] at found'
    subst found'
    rw [fresh] at slashed
    cases slashed

/-- The indices that a quorum counts are recent at the state of its test.

They are active at its current or its previous epoch, and their validators are not slashed.

The quorum is a quorum call of the run, or the test of one justification step at its last state.

The run starts at a genesis built from deposits, and the preset meets the parameters. -/
theorem ViewQuorum.indices_subset_recentIndices {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (parameters : Parameters preset)
    (genesis : Genesis config checks g) {view : TerminalView config a}
    (call : ViewQuorum run view) :
    call.indices.toFinset ⊆ recentIndices call.state.state := by
  cases call with
  | inl c =>
    exact counted_subset_recentIndices
      (cached_participation run parameters genesis c.toEpochCall).1
      c.later c.current c.target c.targetEpoch c.counted
  | inr c =>
    -- The step counts at the last state, whose pending votes are those of the whole run.
    exact counted_subset_recentIndices (inherited_participation run .nil parameters genesis).1
      c.later c.current c.target c.targetEpoch c.counted

/-- The recent indices outside the unslashed active ones weigh at most the boundary stake. -/
theorem stake_recentIndices_sdiff_le (y : ForkedBeaconState preset) :
    Models.stake (indexWeight y.state) (recentIndices y.state \ unslashedIndices y.state) ≤
      indexBoundaryStake y := by
  classical
  apply Models.stake_mono
  intro i member
  obtain ⟨recent, notUnslashed⟩ := Finset.mem_sdiff.mp member
  obtain ⟨-, fresh⟩ := Finset.mem_filter.mp recent
  refine Finset.mem_sdiff.mpr ⟨recent, fun active => notUnslashed ?_⟩
  -- An active index lies inside the registry, and its validator is not slashed.
  have small := lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp active)
  refine Finset.mem_filter.mpr ⟨active, _, Array.getElem?_eq_getElem small, ?_⟩
  cases flag : (y.state.validators.data[i.toNat]'small).slashed
  · rfl
  · exact absurd ⟨_, Array.getElem?_eq_getElem small, flag⟩ fresh

/-- Two votes of an index that the slashing rule matches from an epoch on are two it matches. -/
theorem SlashableAtFrom.slashableAt {g a b : ForkedBeaconState preset}
    {left : Run config checks g a} {right : Run config checks g b} {epoch : Nat}
    {i : ValidatorIndex} (slashable : SlashableAtFrom left right epoch i) :
    SlashableAt left right i :=
  have ⟨d₁, d₂, one, two, punished, _, _⟩ := slashable
  ⟨d₁, d₂, one, two, punished⟩

/-- An index of the registry of `x` is accountable on the two tails from `epoch` on.

The runs include two of its votes that the slashing rule matches, both targeting `epoch` or later.

The votes may come from the shared prefix or from either tail.

Otherwise a block of a tail carries a slashing that names it, with no restriction on its epoch.

An index past the registry of `x` is never accountable, since it can name two validators.

The index is attributable, but the pair need not be slashable in protocol.

A pair across PQ, or under keys that differ between the branches, is not.

The votes name one validator only if the checks of signatures and of key registrations are sound.
-/
def AccountableAtFrom {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (epoch : Nat)
    (i : ValidatorIndex) : Prop :=
  i.toNat < x.state.validators.data.size ∧
    (SlashableAtFrom (shared.append left) (shared.append right) epoch i ∨
      left.SlashingEvidenceAt i ∨ right.SlashingEvidenceAt i)

/-- An index accountable from an epoch is accountable. -/
theorem AccountableAtFrom.accountableAt {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {epoch : Nat} {i : ValidatorIndex}
    (accountable : AccountableAtFrom shared left right epoch i) :
    AccountableAt shared left right i :=
  ⟨accountable.1, accountable.2.imp_left SlashableAtFrom.slashableAt⟩

end EthLib.Consensus.DirectSafety
