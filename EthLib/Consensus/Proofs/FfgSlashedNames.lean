module

public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.LivenessVotes

/-!
# Proofs: the validators that the slashings of a run name

A key unslashed at the start of a run and slashed at its end is named by a slashing of the run.

The proposer slashings of a run name at most `MAX_PROPOSER_SLASHINGS` validators for each block.

So the stake that a run slashes is at most that many keys, plus the keys of its attester slashings.

Whether the validators of an attester slashing count as accountable is open, so their term stays.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The proposers that the proposer slashings of the block of a step name; a slot names none. -/
def Step.proposerNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block _ signed _ _ =>
    signed.message.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex)

/-- The indices that both attestations of an attester slashing of the block of a step hold. -/
def Step.attesterNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block _ signed _ _ => signed.message.body.attesterSlashings.data.toList.flatMap slashingIndices

/-- The proposers that the proposer slashings of the blocks of a run name. -/
def Run.proposerNamed {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Finset ValidatorIndex :=
  (run.stepList fun step => step.proposerNamed).toFinset

/-- The indices that the attester slashings of the blocks of a run name. -/
def Run.attesterNamed {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Finset ValidatorIndex :=
  (run.stepList fun step => step.attesterNamed).toFinset

/-- The proposer slashings of a run name at most `MAX_PROPOSER_SLASHINGS` keys for each block. -/
theorem Run.card_proposerNamed_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.proposerNamed.card ≤ run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat :=
  (List.toFinset_card_le _).trans <|
    Run.length_stepList_le (fun step => step.proposerNamed) _ (fun _ => rfl)
      (fun _ signed _ _ => by
        simpa [Step.proposerNamed] using
          signed.message.body.proposerSlashings.size_le_limit)
      run

/-- **A key unslashed at the start of a run and slashed at its end is named by a slashing.**

It is the proposer of a proposer slashing of a block of the run.

Otherwise both attestations of an attester slashing of such a block hold it. -/
theorem Run.slashedIn_subset {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    slashedIn y.state (unslashedSetAt x.state) ⊆ run.proposerNamed ∪ run.attesterNamed := by
  intro index member
  simp only [slashedIn, unslashedSetAt, Finset.mem_filter] at member
  obtain ⟨⟨-, clean⟩, marked⟩ := member
  rcases run.slashed_of_slashed (position := index.toNat) marked with
    start | ⟨_, _, step, contained, named⟩
  · exact absurd (start.symm.trans clean) (by simp)
  cases step with
  | slot _ => exact named.elim
  | block engine signed due ok =>
    rcases named with ⟨slashing, listed, same⟩ | ⟨slashing, listed, other, held, same⟩
    · refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      refine Run.mem_stepList_of_contains (fun step => step.proposerNamed) contained ?_
      simp only [Step.proposerNamed, List.mem_map]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same⟩
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
      refine Run.mem_stepList_of_contains (fun step => step.attesterNamed) contained ?_
      simp only [Step.attesterNamed, List.mem_flatMap]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same ▸ held⟩

/-- **The stake that a run slashes is at most its proposer slashing keys and its attester term.**

Each key weighs at most `most`.

The proposer slashings name at most `MAX_PROPOSER_SLASHINGS` keys for each block.

The term of the keys that the attester slashings name stays as it is. -/
theorem Run.stake_slashedIn_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- Each key weighs at most `most`.
    {weight : ValidatorIndex → ℕ} {most : ℕ} (bounded : ∀ index, weight index ≤ most) :
    -- The keys unslashed at `x` and slashed at `y` weigh at most the bound.
    stake weight (slashedIn y.state (unslashedSetAt x.state)) ≤
      run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat * most +
        stake weight run.attesterNamed := by
  have proposers : stake weight run.proposerNamed ≤ run.proposerNamed.card * most := by
    simpa [stake] using Finset.sum_le_card_nsmul _ _ _ fun index _ => bounded index
  calc stake weight (slashedIn y.state (unslashedSetAt x.state))
      ≤ stake weight (run.proposerNamed ∪ run.attesterNamed) := stake_mono run.slashedIn_subset
    _ ≤ stake weight run.proposerNamed + stake weight run.attesterNamed := stake_union_le _ _
    _ ≤ run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat * most +
        stake weight run.attesterNamed := by
      have := Nat.mul_le_mul_right most run.card_proposerNamed_le
      omega

end EthLib.Consensus
