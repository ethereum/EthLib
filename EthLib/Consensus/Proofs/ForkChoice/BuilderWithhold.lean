module

public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.PaymentWeight

import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: builder withhold safety

A block withheld from up-to-date honest stores at its deadline gets no honest vote of its slot.

So along a run that holds it, only dishonest committee members of the slot weigh its payment.

[EIP-7732] states builder withhold safety under "Fork choice"; this is its half about the votes.

The duties of honest validators follow §2 of the fast confirmation paper, [arXiv 2405.00549v4][fcr].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption: each vote of an honest validator for a root at a slot in a run was sent.

A signature of an honest validator is not forged, and it signs only by sending a message.

The index that the run reads is the validator, and a store reachable from the anchor reads the vote.

Such a vote cast before the start of the execution breaks it. -/
def HonestVotesSent {x y : ForkedBeaconState preset} (e : Execution (honestForkChoice config checks
    sources anchorState anchorBlock assignment genesisTimeMs) J) (run : Run config checks x y)
    (slot : Slot) (root : Root) : Prop :=
  ∀ u w, ∀ step : Step config checks u w, run.Contains step →
    ∀ v ∈ J, ∀ data, (v, data) ∈ step.votes → data.slot = slot → data.beaconBlockRoot = root →
      ∃ n, ∃ m ∈ (e.world n).sent, (v, data) ∈ statements config checks anchorState anchorBlock m

/-- The payment of a withheld block grows along a run only by its dishonest committee members. -/
theorem Execution.slotPaymentWeight_le_of_withheld {x y : ForkedBeaconState preset}
    -- A run of states, with the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- The run holds the block at the slot: each state of a step that reads a root there reads it.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ read, getBlockRootAtSlot u.state slot = .ok read → read = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root) :
    -- Some voters, each weighed by a balance.
    ∃ (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat),
      -- Each voter is not honest.
      (∀ i ∈ voters, i ∉ J ∧
        -- It has a vote in a block of the run.
        ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
        ∃ data validator, (i, data) ∈ step.votes ∧
          -- The vote is of the slot, same-slot on the state before that block, for the block.
          data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true ∧
          data.beaconBlockRoot = root ∧
          -- It is a member of a committee of the slot, read on the state before that block.
          (∃ index committee, getBeaconCommittee config u.state slot index u.fork = .ok committee ∧
            i ∈ committee) ∧
          -- Its balance is its effective balance on that state.
          u.state.validators.data[i.toNat]? = some validator ∧
          balance i = validator.effectiveBalance.toNat) ∧
      -- The weight of the payment grows by at most the stake of the voters.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot + Models.stake balance voters := by
  -- The voters and balances of the run weigh the payment.
  obtain ⟨voters, balance, sources, below⟩ := run.slotPaymentWeight_le slot apart
  refine ⟨voters, balance, fun i member => ?_, below⟩
  obtain ⟨u, w, step, contains, data, validator, votes, atData, same, found, weighs⟩ :=
    sources i member
  have sameSlot := same
  -- A same-slot vote at a later slot names the root that its state reads at the slot.
  have named : data.beaconBlockRoot = root := by
    unfold isAttestationSameSlot at same
    rw [atData] at same
    simp only [nonzero, ↓reduceIte] at same
    cases read : getBlockRootAtSlot u.state slot with
    | error _ => simp [read, bind, Except.bind] at same
    | ok slotRoot =>
      cases previous : getBlockRootAtSlot u.state (slot - 1) with
      | error _ => simp [read, previous, bind, Except.bind] at same
      | ok _ =>
        simp only [read, previous, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Bool.and_eq_true, beq_iff_eq] at same
        rw [same.1, atSlot u w step contains slotRoot read]
  -- The vote comes from an attestation of the block, whose signers sit in committees of its slot.
  have seated : ∃ index committee,
      getBeaconCommittee config u.state slot index u.fork = .ok committee ∧ i ∈ committee := by
    cases step with
    | slot _ => simp [Step.votes] at votes
    | block _ signed _ _ =>
      obtain ⟨attestation, -, dataEq, indices, computed, mem⟩ := votes
      obtain ⟨index, committee, -, read, member⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
      have slotEq : attestation.data.slot = slot :=
        (show data = attestation.data from dataEq) ▸ atData
      exact ⟨index, committee, slotEq ▸ read, member⟩
  refine ⟨fun honest => ?_, u, w, step, contains, data, validator, votes, atData, sameSlot, named,
    seated, found, weighs⟩
  -- An honest voter signed the vote at the deadline of the slot, from the head of its store.
  obtain ⟨n, m, sent, signed⟩ := signedVotes u w step contains i honest data votes atData named
  obtain ⟨k, -, index, sits, deadline, -, upToDate, ⟨head, block, _, _, -, held, -, -, made⟩, -⟩ :=
    e.exists_maySign_of_signed sent signed honest
  -- That head is the block, which no up-to-date honest store holds at the deadline.
  have missing := withheld i honest index (atData ▸ sits) k (atData ▸ deadline) upToDate
  rw [← named, (getAttestationData_eq_ok_iff.mp made).2.2.2.1, held] at missing
  exact Option.some_ne_none block missing

end EthLib.Consensus.Models.Network
