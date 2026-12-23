module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.RecordedBlock
import EthLib.Base.Proofs.Fork

/-!
# An honest proposal in a run of the chain

A header slot identifies a block step, even if a later block has replaced the header.

The first sender and the proposer's unique choice identify the signed block at that step.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {first last : BeaconState preset fork}

/-- The run records the slot and agrees with the network on its proposer and block origin. -/
structure ProposedSlot
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (slot : Slot) (proposer : ValidatorIndex) : Prop where
  /-- The latest block header at the start predates the slot. -/
  before : first.latestBlockHeader.slot < slot
  /-- A state in the run has its latest block header at this slot. -/
  seen : ∃ middle ∈ run.states, middle.state.latestBlockHeader.slot = slot
  /-- The proposer sends at most one distinct block at this slot.

  This is the one-block clause of the honest proposal duty, for this proposer and slot. -/
  unique : ∀ n m (a b : SignedBeaconBlock preset fork),
    e.events n = .send proposer (.block a) → e.events m = .send proposer (.block b) →
    a.message.slot = slot → b.message.slot = slot → a = b
  /-- Any block processed at that slot names this proposer and was sent in the execution. -/
  processedSent : ∀ {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config { fork, state } = false}
    {ok : applySignedBlock config checks engine state signed true = .ok after},
    run.Contains (Step.block engine signed due ok) → signed.message.slot = slot →
      signed.message.proposerIndex = proposer ∧ ∃ k, .block signed ∈ (e.world k).sent

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

/-- A sent block that names an honest proposer was sent by that proposer. -/
theorem UnforgedProposals.exists_send_of_mem_sent (unforged : UnforgedProposals e)
    {k : ℕ} {signed : SignedBeaconBlock preset fork}
    -- The block was sent by event `k`.
    (sent : .block signed ∈ (e.world k).sent)
    -- It names an honest proposer.
    (honest : signed.message.proposerIndex ∈ J) :
    -- That proposer sends it at some event.
    ∃ j, e.events j = .send signed.message.proposerIndex (.block signed) := by
  -- Follow any relays back to the first send, which must be the proposer's own.
  induction k with
  | zero => simp [Execution.world_zero, World.initial] at sent
  | succ k ih =>
    rw [Execution.world_succ] at sent
    cases event : e.events k with
    | send sender message =>
      rw [event] at sent
      rcases Set.mem_insert_iff.mp sent with rfl | earlier
      · rcases unforged sender k signed event honest with own | earlier
        · exact ⟨k, own ▸ event⟩
        · exact ih earlier
      · exact ih earlier
    | _ => rw [event] at sent; exact ih sent

/-- A run that records an honest proposer's slot applies its unique proposal there. -/
theorem ProposalAt.applied_of_header_slot {proposer : ValidatorIndex} {slot : Slot}
    {time n : ℕ} {signed : SignedBeaconBlock preset fork}
    {run : Run config checks { fork, state := first } { fork, state := last }}
    -- The proposer sends this block at the start of the slot.
    (proposal : ProposalAt e proposer slot time n signed)
    -- The proposer is honest.
    (honest : proposer ∈ J)
    -- An honest proposer's block is first sent by that proposer.
    (unforged : UnforgedProposals e)
    -- The chain records the slot and agrees with the network there.
    (recorded : ProposedSlot e run slot proposer) :
    -- There is a state where no upgrade is due and the signed proposal applies.
    ∃ (state after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (due : upgradeDue config { fork, state } = false)
      (ok : applySignedBlock config checks engine state signed true = .ok after),
      -- This step occurs in the run.
      run.Contains (Step.block engine signed due ok) := by
  obtain ⟨_, member, atHeader⟩ := recorded.seen
  obtain ⟨actual, state, after, engine, block, due, ok, step, atSlot⟩ :=
    run.exists_block_of_header_slot recorded.before member atHeader
  -- The step is at the fork of both endpoints, since forks never go back.
  obtain ⟨pre, post, -⟩ := run.contains_split _ step
  have same : fork = actual := Fork.ctorIdx_injective
    (Nat.le_antisymm (fork_le_of_chainSteps pre.chainSteps) (fork_le_of_chainSteps post.chainSteps))
  subst actual
  obtain ⟨named, k, sent⟩ := recorded.processedSent step atSlot
  -- The proposer sent the block first.
  obtain ⟨j, sends⟩ := unforged.exists_send_of_mem_sent sent (named ▸ honest)
  rw [named] at sends
  -- The proposer sends only one block for the slot.
  have equal := recorded.unique j n block signed sends proposal.sends atSlot proposal.inSlot
  subst block
  exact ⟨state, after, engine, due, ok, step⟩

end EthLib.Consensus.Models.Network
