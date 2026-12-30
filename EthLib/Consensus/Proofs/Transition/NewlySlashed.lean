module

public import EthLib.Consensus.Proofs.Transition.SpentSlashing
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedNames

/-!
# Proofs: the slashed flags that the proposer slashings of a block set

A block without attester slashings sets exactly the flags of its proposer slashings.

Each such proposer was unslashed before, so no index repeats, in one block or across blocks.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954 pauses attester slashings (§Blocks).

So during the pause this accounts for every new slashed flag.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The list gives exactly the newly slashed indices, once each, and no flag is cleared. -/
structure NewlySlashed {fork : Fork} (s t : BeaconState preset fork)
    (indices : List ValidatorIndex) : Prop where
  /-- Each index occurs at most once. -/
  nodup : indices.Nodup
  /-- Each earlier slashed flag stays set. -/
  kept : ∀ n, slashedFlagAt s n = some true → slashedFlagAt t n = some true
  /-- The listed positions are exactly the new flags, even when absent from the old registry. -/
  positions : ∀ n, n ∈ indices.map UInt64.toNat ↔
    slashedFlagAt t n = some true ∧ slashedFlagAt s n ≠ some true

namespace NewlySlashed

variable {fork : Fork} {s m t : BeaconState preset fork} {xs ys : List ValidatorIndex}

/-- An index occurs exactly when its flag became true. -/
theorem mem_iff (h : NewlySlashed s t xs) (i : ValidatorIndex) :
    i ∈ xs ↔ slashedFlagAt t i.toNat = some true ∧ slashedFlagAt s i.toNat ≠ some true := by
  rw [← h.positions, List.mem_map_of_injective (fun _ _ => UInt64.toNat_inj.mp)]

/-- A state gains no slashed flag over itself. -/
theorem refl (s : BeaconState preset fork) : NewlySlashed s s [] :=
  { nodup := .nil, kept := fun _ => id, positions := by simp }

/-- Lists of consecutive changes join, since a later list cannot repeat an earlier index. -/
theorem append (first : NewlySlashed s m xs) (last : NewlySlashed m t ys) :
    NewlySlashed s t (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨first.nodup, last.nodup, ?_⟩,
    fun n marked => last.kept n (first.kept n marked), ?_⟩
  · rintro i one _ two rfl
    exact ((last.mem_iff i).mp two).2 ((first.mem_iff i).mp one).1
  · intro n
    rw [List.map_append, List.mem_append, first.positions, last.positions]
    have before := first.kept n
    have after := last.kept n
    tauto

/-- Without attester slashings, the proposer slashings account for every new flag. -/
theorem of_stateTransition {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    (ok : stateTransition config checks engine s signed validate = .ok t)
    (empty : signed.message.body.attesterSlashings.data.isEmpty = true) :
    NewlySlashed s t signed.message.proposerSlashingIndices := by
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  -- Processing the intervening slots can add validators, but sets no slashed flag.
  have slots (n : Nat) : slashedFlagAt run.advanced n = some true ↔
      slashedFlagAt s n = some true := by
    simpa [Option.getD_eq_iff] using
      (congrArg (· = true) (slashedFlagAt_processSlots run.advancedOk n)).to_iff
  have block := run.block.processedOk
  obtain ⟨distinct, fresh⟩ := proposerSlashingIndices_nodup_fresh_of_processBlock block
  have kept := SlashedPersistence.of_frame (frame_processBlock block)
  refine ⟨distinct, fun n old => kept.slashedFlagAt_true ((slots n).mpr old), ?_⟩
  intro n
  rw [ne_eq, ← slots n]
  constructor
  · intro member
    obtain ⟨i, listed, rfl⟩ := List.mem_map.mp member
    refine ⟨?_, fresh i listed⟩
    obtain ⟨item, included, rfl⟩ := List.mem_map.mp listed
    have marked := proposerSlashing_slashed_of_run run.applied .nil included
    obtain ⟨v, read, flag⟩ := map_ok_iff.mp marked
    exact Option.map_eq_some_iff.mpr ⟨v, getValidator_eq_ok_iff.mp read, flag⟩
  · rintro ⟨marked, fresh⟩
    rcases (processBlock_slashed_of_slashed block marked).resolve_left fresh with
      ⟨item, listed, rfl⟩ | ⟨item, listed, -⟩
    · exact List.mem_map_of_mem (List.mem_map_of_mem listed)
    · simp [Array.isEmpty_iff.mp empty] at listed

end NewlySlashed

end EthLib.Consensus
