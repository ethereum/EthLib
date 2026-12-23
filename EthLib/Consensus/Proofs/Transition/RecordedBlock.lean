module

public import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# The block that set the slot of the latest header

Only a block step changes the slot of the latest block header.
-/

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A later header slot seen along a run comes from a block applied in that run. -/
public theorem Run.exists_block_of_header_slot {first middle last : ForkedBeaconState preset}
    -- A run from the first state to the last, and a slot.
    (run : Run config checks first last) {slot : Slot}
    -- The first header predates the slot.
    (before : first.state.latestBlockHeader.slot < slot)
    -- The run visits the state `middle`.
    (member : middle ∈ run.states)
    -- Its latest block header is at that slot.
    (recorded : middle.state.latestBlockHeader.slot = slot) :
    -- A signed block takes a state with no upgrade due to its checked result.
    ∃ (fork : Fork) (state after : BeaconState preset fork)
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (due : upgradeDue config { fork, state } = false)
      (ok : applySignedBlock config checks engine state signed true = .ok after),
      -- The run applies that block.
      run.Contains (Step.block engine signed due ok) ∧
        -- The block is at the slot of the header.
        signed.message.slot = slot := by
  induction run generalizing middle with
  | nil =>
    rw [Run.states, List.mem_singleton] at member
    subst middle
    exact absurd recorded (UInt64.ne_of_lt before)
  | @snoc prior last pre step ih =>
    rw [Run.states, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · obtain ⟨_, _, _, engine, signed, due, ok, applied, atSlot⟩ := ih earlier recorded
      exact ⟨_, _, _, engine, signed, due, ok, .earlier applied step, atSlot⟩
    cases step with
    | slot ok =>
      -- Even at a fork upgrade a slot step keeps the slot of the header.
      have kept := (headerSlot_of_advanceSlotAcross ok).1.symm.trans recorded
      have seen : prior ∈ pre.states := by
        cases pre <;> simp [Run.states]
      obtain ⟨_, _, _, engine, signed, due, applied, found, atSlot⟩ := ih seen kept
      exact ⟨_, _, _, engine, signed, due, applied, .earlier found (.slot ok), atSlot⟩
    | block engine signed due ok =>
      -- A block step writes the slot of its own block.
      exact ⟨_, _, _, engine, signed, due, ok, .last _ _,
        (applySignedBlock_latestBlockHeader_slot ok).2.symm.trans recorded⟩

end EthLib.Consensus
